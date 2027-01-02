import AaveV3EthereumVerify.Proofs.Pool.Serves

/-!
# F-4: `initialize` (`AaveV3EthereumVerify.Proofs.Pool.Initialising`)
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

variable {K : SFrame → Cfg → Prop} {static : Prop} {M : Msg} {state : TransactionState} {substate : Substate}
  {whole : Script} {e : Env} {c : Cfg} {F : Facts} {label : ByteArray} {w : World}

/-- All bytes but the lowest. -/
abbrev UPPER : U256 := BitVec.ofNat 256 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00

/-- A word whose lowest byte is 0 is its upper bytes. -/
theorem upper_of_zero {x : U256} (h : field x 0 1 = 0) : UPPER &&& x = x := by
  rw [field_low] at h
  calc UPPER &&& x = (UPPER &&& x) ||| (BitVec.ofNat 256 0xff &&& x) := by rw [h]; exact BitVec.or_zero.symm
    _ = (UPPER ||| BitVec.ofNat 256 0xff) &&& x := BitVec.and_or_distrib_right.symm
    _ = x := by rw [show UPPER ||| BitVec.ofNat 256 0xff = BitVec.allOnes 256 by decide, BitVec.allOnes_and]

/-- The three writes of an initialisation change the revision only: the flag ends as it was. -/
theorem initialised {x a b : U256} (hx : w.storage 1 = x) (zero : field x 0 1 = 0) (ha : a = 1 ||| (UPPER &&& x))
    (hb : b = UPPER &&& a) : ((w.store 1 a).store 0 (natWord REVISION)).store 1 b =
      w.store REVISION_SLOT (natWord REVISION) := by
  have kept : b = x := by
    rw [hb, ha, BitVec.and_or_distrib_left, ← BitVec.and_assoc, BitVec.and_self, upper_of_zero zero,
      show UPPER &&& (1 : U256) = 0 by decide]
    exact BitVec.zero_or
  unfold World.store
  congr 1
  funext s
  by_cases h1 : s = 1
  · subst h1
    show b = if (1 : U256) = REVISION_SLOT then _ else w.storage 1
    rw [ite_eq_right (by decide), kept, hx]
  · show (if s = 1 then b else if s = 0 then _ else if s = 1 then a else w.storage s) = _
    rw [ite_eq_right h1, ite_eq_right h1]
    rfl

/-- The provider that the caller names is the one in the code. -/
theorem is_provider_iff {x : W} {a : Address} (h : x.eval M e = a.toU256) :
    (W.bin .eq (low B160 x) (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e)).eval M e ≠ 0 ↔ a = PROVIDER := by
  rw [← W.true_iff]
  show BitVec.ofNat 256 B160 &&& x.eval M e = BitVec.ofNat 256 0x2f39d218133afab8f2b819b1066c7e434ad94e9e ↔ _
  rw [h, BitVec.and_comm, mask_address,
    show BitVec.ofNat 256 0x2f39d218133afab8f2b819b1066c7e434ad94e9e = PROVIDER.toU256 by decide]
  exact ⟨fun h => EthLib.Base.Address.toU256_injective h, fun h => by rw [h]⟩

theorem byte_zero {i : Nat} (h : e.w i = w.storage 1) :
    (low 0xff (.var i)).eval M e = w.initializingByte := by
  show BitVec.ofNat 256 0xff &&& e.w i = _
  rw [h, ← field_low]
  rfl

theorem does_initialising {i j : Nat} {right : Bool} (may : M.isStatic = true → static)
    (zero : c.w.initializingByte = 0) (logs : c.logs = #[])
    (is : (W.bin .eq (low B160 (cd 4)) (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e)).eval M e ≠ 0 ↔ right = true) :
    Does K static M state substate whole e (initialising i j) c
      (if right then .finish (c.w.store REVISION_SLOT (natWord REVISION)) #[] .empty
        else .revert (some INVALID_ADDRESSES_PROVIDER)) := by
  refine .read fun h => .sstore may <| .sstore may <| .branch (fun yes => ?_) fun no => ?_
  · rw [ite_eq_left (is.mp yes)]
    refine .read fun h' => .sstore may <| .finish ?_ logs rfl
    exact initialised (x := c.w.storage 1) rfl zero (congrArg (fun x => (1 : U256) ||| (UPPER &&& x)) h)
      (congrArg (UPPER &&& ·) h')
  · rw [ite_eq_right fun h => is.mpr h no]
    exact .reverts (error_bytes (by decide))

theorem already_text : bytesOf M e [head 0x8c379a0, .word (.lit 0x20), .word (.lit 0x2e),
    .word (.lit 0x436f6e747261637420696e7374616e63652068617320616c7265616479206265),
    .word (.lit 0x656e20696e697469616c697a6564000000000000000000000000000000000000)] = ALREADY_INITIALIZED := by
  refine (bytesOf_call (by decide) [_, _, _, _]).trans ?_
  show encodeCall 0x8c379a0 (words [BitVec.ofNat 256 0x20, BitVec.ofNat 256 0x2e,
    BitVec.ofNat 256 0x436f6e747261637420696e7374616e63652068617320616c7265616479206265,
    BitVec.ofNat 256 0x656e20696e697469616c697a6564000000000000000000000000000000000000]) = _
  decide +kernel

theorem initialize_serves {provider : Address} (A : Args M.calldata 0xc4d66de8 [provider.toU256])
    (code : HasCode w.base M.currentTarget) : initializeFn.Serves ⟨.initialize provider, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford id
  have a0 : (cd 4).eval M e = provider.toU256 := args_word A 0 rfl
  have f0 := fits_address a0
  have is := (is_provider_iff (M := M) (e := e) a0).trans (decide_eq_true_iff (p := provider = PROVIDER)).symm
  show Does _ static M state substate whole e initializeTree ⟨w, #[], []⟩
    (Spec.initialising w (decide (provider = PROVIDER)))
  generalize decide (provider = PROVIDER) = right at is ⊢
  unfold Spec.initialising
  dsimp only
  refine .no (args_long A small rfl) <| .yes f0 <| .read fun h0 => .branch (fun on => ?_) fun off => ?_
  · have on : w.Initializing := fun h => on ((byte_zero h0).trans h)
    rw [ite_eq_left on]
    refine .read fun h1 => .yes (fun h => on ((byte_zero h1).symm.trans h)) <| .branch (fun yes => ?_) fun no => ?_
    · rw [ite_eq_left (is.mp yes), ite_eq_left (is.mp yes)]
      split
      · exact .other (.finish rfl rfl rfl)
      · exact .other (.other (.finish rfl rfl rfl))
    · have no : ¬right = true := fun h => is.mpr h no
      rw [ite_eq_right no, ite_eq_right no]
      split
      · exact .reverts (error_bytes (by decide))
      · exact .one .refuses
  · have zero : w.initializingByte = 0 := (byte_zero h0).symm.trans off
    rw [ite_eq_right fun h : w.Initializing => h zero]
    refine .read fun hs => .yes ?_ <| .read fun h2 => .branch (fun lt => ?_) fun ge => ?_
    · show e.w 1 ≠ 0
      rw [show e.w 1 = codeSizeWord w.base (toAddressMasked (this.eval M e)) from hs, eval_this]
      exact codesize_iff.mpr code
    · have lt : (e.w 2).toNat < 12 := (W.true_iff _).mpr lt
      rw [show e.w 2 = w.storage 0 from h2] at lt
      have lt : ¬REVISION ≤ w.revision := Nat.not_le.mpr lt
      rw [ite_eq_right lt]
      exact .read fun h3 => .no ((byte_zero h3).trans zero) (does_initialising (c := ⟨w, #[], []⟩) may zero rfl is)
    · have ge : ¬(e.w 2).toNat < 12 := fun h => (W.true_iff (.bin .gt (.lit 0xc) (.var 2))).mp h ge
      rw [show e.w 2 = w.storage 0 from h2] at ge
      have ge : REVISION ≤ w.revision := Nat.le_of_not_lt ge
      rw [ite_eq_left ge]
      exact .reverts already_text

theorem serves_4 : Serves 4 := by
  rintro ⟨call, label⟩ M w _ hn wf
  cases call with
  | «initialize» _ => exact ⟨initializeFn, initialize_mem, rfl, initialize_serves wf.decodes wf.assumes.1⟩
  | view v => cases v <;> cases hn
  | _ => cases hn

theorem f4_initialize : AavePoolEthImpl.f4_initialize := implements_of_serves serves_4

theorem f4_initialize_complete : AavePoolEthImpl.f4_initialize_complete := completes_of_serves serves_4

end AaveV3EthereumVerify.Proofs.Pool
