import AaveV3EthereumVerify.Proofs.Pool.Roles
import AaveV3EthereumVerify.Proofs.Sym.Tidy

/-!
# The calls that the code sends (`AaveV3EthereumVerify.Proofs.Pool.Calls`)

Each call goes to one of the five libraries, to the own account in a `multicall`, to the provider or the ACL manager
with one of a few questions, or it is the `permit` of the asset.
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Base (U256 Address toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.AavePoolEthImpl
open AaveV3EthereumVerify.Proofs.Sym
open AaveV3EthereumVerify.Code.AavePoolEthImpl

variable {M : Msg} {e : Env} {k : Know} {c : Cfg} {S : Setting} {log0 : Array Log}

/-- The path has checked that the message has this selector. -/
def hasSelector (k : Know) (n : Nat) : Bool :=
  Nat.blt n (2 ^ 256) && ((k.facts.find (.bin .eq (.lit n) sel) == some true) &&
    (k.facts.find (.bin .lt size (.lit 4)) == some false))

theorem hasSelector_sound (known : Knows S M k e c) {n : Nat} (h : hasSelector k n = true) :
    HasSelector M.calldata n := by
  rw [hasSelector, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  refine ⟨Nat.le_of_not_lt fun short => ?_,
    (sel_iff (Nat.le_of_ble_eq_true h.1)).mp ((Facts.find_sound known.facts h.2.1).mpr rfl)⟩
  have : (W.bin .lt size (.lit 4)).eval M e ≠ 0 := (W.true_iff _).mp (by
    show (BitVec.ofNat 256 M.calldata.size).toNat < 4
    rw [ofNat_toNat (by omega)]
    exact short)
  exact nomatch (Facts.find_sound known.facts h.2.2).mp this

theorem same_pieces {a b : List Piece} (h : listSame Piece.same a b = true) : a = b :=
  eq_of_listSame Piece.eq_of_same h

/-! ## Libraries -/

/-- The words of the five libraries. -/
def LIBRARY_WORDS : List Nat :=
  [0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564, 0x52da0ce88202d1542543598d1e1e27f0d344726a,
    0x96d5686812e33ab509eccdb38c89d15607b2a413, 0xc27a4d7ac0623b129919786d88714ef16132beae,
    0xd70593841c57cbaa04957cc3eace95708e48853b]

theorem library_words : ∀ n ∈ LIBRARY_WORDS, toAddressMasked (BitVec.ofNat 256 n) ∈ LIBRARIES := by decide

/-! ## Questions -/

/-- The questions that the code asks the provider. -/
def QUESTIONS : List (List Piece) :=
  [[head 0xfca513a8], [head 0x707cd716], [head 0x631adfca],
    [head 0x21f8a721, .word (.lit 0x554d4252454c4c41000000000000000000000000000000000000000000000000)],
    [head 0x21f8a721, .word (.lit 0x4d4f434b5f535441424c455f4445425400000000000000000000000000000000)]]

theorem input_mockDebt : bytesOf M e [head 0x21f8a721, .word (.lit 0x4d4f434b5f535441424c455f4445425400000000000000000000000000000000)] =
    getAddressCall MOCK_STABLE_DEBT_KEY := by
  refine (bytesOf_call (by decide) [_]).trans ?_
  rw [show MOCK_STABLE_DEBT_KEY = BitVec.ofNat 256 0x4d4f434b5f535441424c455f4445425400000000000000000000000000000000 by decide]
  rfl

theorem input_flashBorrower : bytesOf M e [head 0xfa50f297, .word (low' caller B160)] = isFlashBorrowerCall M.caller := by
  refine (bytesOf_call (by decide) [_]).trans ?_
  show encodeCall _ [.word (M.caller.toU256 &&& BitVec.ofNat 256 B160)] = _
  rw [mask_address]
  rfl

theorem questions_known {input : List Piece} (h : input ∈ QUESTIONS) : bytesOf M e input ∈ PROVIDER_QUESTIONS := by
  simp only [QUESTIONS, List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [PROVIDER_QUESTIONS, List.mem_cons, List.not_mem_nil, or_false]
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact .inl input_priceOracle
  · exact .inr (.inl input_aclManager)
  · exact .inr (.inr (.inl input_configurator))
  · exact .inr (.inr (.inr (.inl input_umbrella)))
  · exact .inr (.inr (.inr (.inr input_mockDebt)))

/-! ## The permit -/

/-- The input of the `permit`: the owner is the caller, the spender is the own account, and all else is from the
calldata. -/
def PERMIT : List Piece :=
  [head 0xd505accf, .word (low B160 caller), .word (low B160 this), .word (cd 0x24), .word (cd 0x84),
    .word (low 0xff (cd 0xa4)), .word (cd 0xc4), .word (cd 0xe4)]

theorem low_byte (x : U256) : BitVec.ofNat 256 0xff &&& x = numWord (x.setWidth 8) := by
  apply BitVec.eq_of_toNat_eq
  show _ = ((x.setWidth 8).setWidth 256).toNat
  rw [BitVec.and_comm, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (b := 2 ^ 256) (by decide), show 0xff = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem input_permit : bytesOf M e PERMIT = permitCall M.caller M.currentTarget (calldataWord M.calldata 1)
    (calldataWord M.calldata 4) ((calldataWord M.calldata 5).setWidth 8) (calldataWord M.calldata 6)
    (calldataWord M.calldata 7) := by
  refine (bytesOf_call (by decide) [_, _, _, _, _, _, _]).trans ?_
  show encodeCall _ (words [BitVec.ofNat 256 B160 &&& M.caller.toU256, BitVec.ofNat 256 B160 &&& M.currentTarget.toU256,
    calldataWord M.calldata 1, calldataWord M.calldata 4, BitVec.ofNat 256 0xff &&& calldataWord M.calldata 5,
    calldataWord M.calldata 6, calldataWord M.calldata 7]) = _
  rw [BitVec.and_comm, mask_address, BitVec.and_comm, mask_address, low_byte]
  rfl

/-! ## I-9 -/

/-- The call is one of those that the code may send. -/
def allowed (k : Know) (kind : CallKind) (dest : W) (input : List Piece) : Bool :=
  match kind with
  | .delegatecall => LIBRARY_WORDS.any (fun n => dest.same (.lit n)) || (dest.like k.facts this && hasSelector k MULTICALL)
  | .staticcall =>
    (dest.same (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) && QUESTIONS.any (listSame Piece.same input)) ||
      match k.named [head 0x707cd716] with
      | some j => dest.same (low B160 (.rload j (.lit 0))) &&
        (listSame Piece.same input [head 0x7be53ca1, .word (low' caller B160)] ||
          listSame Piece.same input [head 0xfa50f297, .word (low' caller B160)])
      | none => false
  | .call => dest.same (low' (cd 4) B160) && ((k.facts.find (fits (cd 4) B160) == some true) &&
      ((hasSelector k 0x02c205f0 || hasSelector k 0xee3e210b) && listSame Piece.same input PERMIT))
  | _ => false

theorem low_rload (j : Nat) :
    toAddressMasked ((low B160 (.rload j (.lit 0))).eval M e) = addressIn M e j := by
  refine EthLib.Base.Address.toU256_injective (BitVec.eq_of_toNat_eq ?_)
  rw [EthLib.Base.toNat_toU256_toAddressMasked, EthLib.Base.toNat_toU256_toAddressMasked]
  show (BitVec.ofNat 256 B160 &&& _).toNat % _ = _
  rw [BitVec.and_comm, toNat_mask, Nat.mod_mod]

theorem allowed_sound (known : Knows S M k e c) {kind : CallKind} {dest : W} {input : List Piece} {oc : OutCall}
    (h : allowed k kind dest input = true)
    (sends : oc.Sends M kind (toAddressMasked (dest.eval M e)) (bytesOf M e input)) : AllowedCall M c.done oc := by
  unfold allowed at h
  split at h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨n, mem, same⟩ := List.any_eq_true.mp h
      rw [W.eq_of_same same] at sends
      exact .library _ (library_words n mem) _ sends
    · rw [Bool.and_eq_true] at h
      rw [W.like_sound known.facts h.1, show toAddressMasked (this.eval M e) = M.currentTarget from
        EthLib.Base.toAddressMasked_toU256 _] at sends
      exact .element (hasSelector_sound known h.2) _ sends
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · rw [Bool.and_eq_true] at h
      obtain ⟨q, mem, same⟩ := List.any_eq_true.mp h.2
      rw [W.eq_of_same h.1, to_provider] at sends
      rw [same_pieces same] at sends
      exact .provider _ (questions_known mem) sends
    · split at h
      · rename_i j hj
        rw [Bool.and_eq_true] at h
        rw [W.eq_of_same h.1, low_rload] at sends
        refine .aclManager _ (input_aclManager ▸ named_sound known hj) _ ?_ sends
        rcases Bool.or_eq_true_iff.mp h.2 with h | h
        · rw [same_pieces h]; exact .inl input_poolAdmin
        · rw [same_pieces h]; exact .inr input_flashBorrower
      · cases h
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨dst, clean, function, same⟩ := h
    have clean := fits_iff.mp ((Facts.find_sound known.facts clean).mpr rfl)
    rw [W.eq_of_same dst, same_pieces same, input_permit] at sends
    refine .permit ?_ _ ?_ _ _ _ _ _ sends
    · rcases function with h | h
      · exact ⟨_, List.mem_cons_self, hasSelector_sound known h⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hasSelector_sound known h⟩
    · refine BitVec.eq_of_toNat_eq ?_
      rw [EthLib.Base.toNat_toU256_toAddressMasked]
      show ((cd 4).eval M e).toNat = ((cd 4).eval M e &&& BitVec.ofNat 256 B160).toNat % _
      rw [toNat_mask, Nat.mod_mod, Nat.mod_eq_of_lt clean]
  · cases h

/-- The tests on the calls alone, when what they show holds of the last call at every moment. -/
theorem fits_calls {start : World} {φ : List OutCall → OutCall → Prop} {test : Know → CallKind → W → List Piece → Bool}
    (is : ∀ k kind dest input e c (oc : OutCall), test k kind dest input = true →
      Knows { slot := 0, start, inv := Lasts φ } M k e c →
      oc.Sends M kind (toAddressMasked (dest.eval M e)) (bytesOf M e input) →
      c.w.Is M.currentTarget oc.caller.state → φ c.done oc) :
    ({ call := test } : Plan).Fits { slot := 0, start, inv := Lasts φ } (calling (Lasts φ)) M log0 where
  slot := rfl
  sstore _ _ _ _ _ _ _ inv := ⟨fun _ _ _ _ => trivial, fun _ _ => inv⟩
  tstore _ _ _ _ _ _ _ inv := ⟨fun _ _ _ _ => trivial, fun _ _ => inv⟩
  call k kind dest input e c oc h known _ sends world _ :=
    have now := lasts_append (is k kind dest input e c oc h known sends world)
    ⟨now, fun _ _ => now⟩

theorem allowed_passes : (FUNCTIONS.all fun f => f.passes { call := allowed } (nothingHeld f.selector) none) = true := by
  decide +kernel

/-- The last call of a run is one that the code may send. -/
theorem allowed_of_path {entry : TransactionState} {entrySubstate : Substate} {earlier : List OutCall} {last : Frame}
    {runChild : MessageRunner F Nat M.gas} {oc : OutCall} (call : CallOf CODE M)
    (path : Path runChild (firstFrame M entry entrySubstate) (earlier ++ [oc]) last)
    (real : ∀ c ∈ earlier ++ [oc], RealCall anySize.L c) : AllowedCall M earlier oc := by
  have good := good_of_tests call nothingHeld (flag := none)
    (fits_calls (start := .of entry M.currentTarget) (φ := AllowedCall M) fun k kind dest input e c oc h known sends _ =>
      allowed_sound known h sends)
    rfl lasts_nil (fun _ _ => lasts_nil) (fun _ _ _ => trivial) (fun _ _ h => nomatch h)
    (fun f hf _ => List.all_eq_true.mp allowed_passes f hf) path real
  exact good.sent earlier oc rfl

theorem i9_outgoing_calls : AavePoolEthImpl.i9_outgoing_calls := by
  intro M state substate earlier c evm call ⟨entry, entrySubstate, entered, path⟩
  exact allowed_of_path call path (by real_calls)

end AaveV3EthereumVerify.Proofs.Pool
