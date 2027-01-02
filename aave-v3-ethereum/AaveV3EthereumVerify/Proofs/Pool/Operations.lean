import AaveV3EthereumVerify.Proofs.Pool.Serves

/-!
# F-19 and F-23: rescue of tokens, upkeep of a reserve (`AaveV3EthereumVerify.Proofs.Pool.Operations`)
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

/-! ## F-19 -/

/-- The word of an address that a reply holds, as the target of a call. -/
theorem to_reply {k : Nat} {a : Address} (h : (W.rload k (.lit 0)).eval M e = a.toU256) :
    toAddressMasked ((low B160 (.rload k (.lit 0))).eval M e) = a := by
  show toAddressMasked (BitVec.ofNat 256 B160 &&& (W.rload k (.lit 0)).eval M e) = a
  rw [h, BitVec.and_comm, mask_address]
  exact EthLib.Base.toAddressMasked_toU256 a

theorem rescueTokens_serves {token recipient : Address} {amount : U256}
    (A : Args M.calldata 0xcea9d26f [token.toU256, recipient.toU256, amount])
    (flag : (w.transient GUARD_SLOT).toNat ≤ 1) :
    rescueTokensFn.Serves ⟨.rescueTokens token recipient amount, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e _ small => ?_⟩
  have a0 : (cd 4).eval M e = token.toU256 := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = recipient.toU256 := args_word A 1 rfl
  have a2 : (cd 0x44).eval M e = amount := args_word A 2 rfl
  have f0 := fits_address a0
  have f1 := fits_address a1
  have hF := holds_cons f0 (holds_cons f1 holds_nil)
  show Does _ static M state substate whole e rescueTokensTree ⟨w, #[], []⟩
    (unentered w <| askProvider w GET_ACL_MANAGER fun acl =>
      ask w acl (isPoolAdminCall M.caller) Reply.asBool fun isAdmin =>
        if isAdmin then
          library w POOL_LOGIC 0x87b322b2 (words [token.toU256, recipient.toU256, amount])
            fun r => .finish r.world r.logs .empty
        else .revert (some CALLER_NOT_POOL_ADMIN))
  refine .no (args_long A small rfl) <| .yes f0 <| .yes f1 <| does_unentered flag <|
    does_askProvider small input_aclManager fun acl done ha =>
    does_askBool small (to_reply ha) input_poolAdmin fun admin done hb => .branch (fun yes => ?_) fun no => ?_
  · have : admin = true := by
      cases admin
      · exact absurd hb yes
      · rfl
    subst this
    refine does_library small (by decide) (sameInput_sound (want := [cd 4, cd 0x24, cd 0x44]) hF (by decide +kernel) <|
      vals_cons a0 <| vals_cons a1 <| vals_cons a2 vals_nil) fun r done ok reply => ?_
    exact .finish rfl (Array.empty_append) rfl
  · have : admin = false := by
      cases admin
      · rfl
      · rw [no] at hb
        exact absurd hb (by decide)
    subst this
    exact .reverts (error_bytes (by decide))

theorem serves_19 : Serves 19 := by
  rintro ⟨call, label⟩ M w _ hn wf
  cases call with
  | rescueTokens _ _ _ =>
    exact ⟨rescueTokensFn, member 19 rfl, rfl, rescueTokens_serves wf.decodes (flag_of wf (has_of_args wf.decodes))⟩
  | view v => cases v <;> cases hn
  | _ => cases hn

theorem f19_rescue_tokens : AavePoolEthImpl.f19_rescue_tokens := implements_of_serves serves_19

theorem f19_rescue_tokens_complete : AavePoolEthImpl.f19_rescue_tokens_complete := completes_of_serves serves_19

/-! ## F-23 -/

theorem syncIndexes_serves {asset : Address} (A : Args M.calldata 0xab2b51f6 [asset.toU256])
    (flag : (w.transient GUARD_SLOT).toNat ≤ 1) : syncIndexesStateFn.Serves ⟨.syncIndexesState asset, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford id
  have a0 : (cd 4).eval M e = asset.toU256 := args_word A 0 rfl
  have f0 := fits_address a0
  have hF := holds_cons f0 holds_nil
  show Does _ static M state substate whole e syncIndexesStateTree ⟨w, #[], []⟩
    (configuring M w fun w => library w POOL_LOGIC 0xd4934153 (words [reserveSlot asset]) (closing #[]))
  refine .no (args_long A small rfl) <| .yes f0 <| does_configuring small may flag fun done => ?_
  exact does_lastCall (c := ⟨w.enter, #[], done⟩) (want := [.hash2 (cd 4) (.lit 0x34)]) small may hF (by decide)
    (by decide +kernel) <| vals_cons (val_slot a0) vals_nil

theorem syncRates_serves {asset : Address} (A : Args M.calldata 0x98c7da4e [asset.toU256])
    (flag : (w.transient GUARD_SLOT).toNat ≤ 1) : syncRatesStateFn.Serves ⟨.syncRatesState asset, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford id
  have a0 : (cd 4).eval M e = asset.toU256 := args_word A 0 rfl
  have f0 := fits_address a0
  have hF := holds_cons f0 holds_nil
  show Does _ static M state substate whole e syncRatesStateTree ⟨w, #[], []⟩
    (configuring M w fun w =>
      library w POOL_LOGIC 0x41a8c05e (words [reserveSlot asset, asset.toU256, STRATEGY.toU256]) (closing #[]))
  refine .no (args_long A small rfl) <| .yes f0 <| does_configuring small may flag fun done => ?_
  exact does_lastCall (c := ⟨w.enter, #[], done⟩)
    (want := [.hash2 (cd 4) (.lit 0x34), cd 4, .lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb]) small may hF
    (by decide) (by decide +kernel) <| vals_cons (val_slot a0) <| vals_cons a0 <| vals_cons val_strategy vals_nil

/-- The slot of the first listed reserve is written into the code. -/
theorem first_slot : (W.lit 0x4cb2b152c1b54ce671907a93c300fd5aa72383a9d4ec19a81e3333632ae92e00).eval M e =
    reservesListSlot 0 := by
  show BitVec.ofNat 256 0x4cb2b152c1b54ce671907a93c300fd5aa72383a9d4ec19a81e3333632ae92e00 = _
  decide +kernel

/-- `0xffff & (x / d)`, the operands the other way round. -/
theorem val_field' {a : W} {d m b n : Nat} {x : U256} (h : a.eval M e = x) (hd : d = 2 ^ (8 * b) := by rfl)
    (hm : m = 2 ^ (8 * n) - 1 := by rfl) (hb : 8 * b < 256 := by decide) :
    (low m (.bin .div a (.lit d))).eval M e = field x b n := by
  rw [← val_field h hd hm hb]
  exact BitVec.and_comm _ _

/-- The check that a reserve is listed. -/
theorem does_listed {i j : Nat} {slot a : W} {yes₁ yes₂ no : Tree} {asset : Address} {good bad : Script}
    (hF : F.Hold M e) (hs : slot.like F (plus 3 (.hash2 a (.lit 0x34))) = true) (ha : a.eval M e = asset.toU256)
    (go₁ : Does K static M state substate whole e yes₁ c good)
    (go₂ : Does K static M state substate whole e yes₂ c good)
    (stop : Does K static M state substate whole e no c bad) :
    Does K static M state substate whole e
      (.read (.sload slot) i <|
        .branch (low 0xffff (.bin .div (.var i) (.lit 0x1000000000000000000000000000000000000000000))) yes₁ <|
        .read (.sload (.lit 0x4cb2b152c1b54ce671907a93c300fd5aa72383a9d4ec19a81e3333632ae92e00)) j <|
        .branch (.bin .eq (low' (.var j) B160) (low B160 a)) yes₂ no) c
      (if c.w.Listed asset then good else bad) := by
  refine .read fun h => ?_
  have h : (W.var i).eval M e = c.w.storage (reserveSlot asset + 3) :=
    h.trans (congrArg c.w.storage (slot_plus hF hs ha))
  have id : (low 0xffff (.bin .div (.var i) (.lit 0x1000000000000000000000000000000000000000000))).eval M e =
    c.w.reserveId asset := val_field' (b := 21) (n := 2) h
  refine .branch (fun some => ?_) fun none => .read fun h2 => ?_
  · rw [ite_eq_left (.inl fun h0 => some (id.trans h0))]
    exact go₁
  · have h2 : (W.var j).eval M e = c.w.storage (reservesListSlot 0) := h2.trans (congrArg c.w.storage first_slot)
    have first : (low' (.var j) B160).eval M e = c.w.listed 0 := val_low (n := 20) h2
    have iff : (W.bin .eq (low' (.var j) B160) (low B160 a)).eval M e ≠ 0 ↔ c.w.listed 0 = asset.toU256 := by
      rw [← W.true_iff]
      show (low' (.var j) B160).eval M e = BitVec.ofNat 256 B160 &&& a.eval M e ↔ _
      rw [first, ha, BitVec.and_comm, mask_address]
    refine .branch (fun same => ?_) fun other => ?_
    · rw [ite_eq_left (.inr (iff.mp same))]
      exact go₂
    · rw [ite_eq_right fun listed => listed.elim (fun h0 => h0 (id.symm.trans none)) fun h1 => iff.mpr h1 other]
      exact stop

theorem gracePeriod_serves {asset : Address} {expiry : BitVec 40}
    (A : Args M.calldata 0xb1a99e26 [asset.toU256, numWord expiry]) (flag : (w.transient GUARD_SLOT).toNat ≤ 1) :
    setLiquidationGracePeriodFn.Serves ⟨.setLiquidationGracePeriod asset expiry, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford (fun h => h)
  have a0 : (cd 4).eval M e = asset.toU256 := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = numWord expiry := args_word A 1 rfl
  have f0 := fits_address a0
  have f1 : (fits (cd 0x24) 0xffffffffff).eval M e ≠ 0 := fits_num a1
  have hF := holds_cons f0 (holds_cons f1 holds_nil)
  show Does _ static M state substate whole e setLiquidationGracePeriodTree ⟨w, #[], []⟩
    (configuring M w fun w =>
      if w.Listed asset then
        library w POOL_LOGIC 0x6ae43813 (words [RESERVES, asset.toU256, numWord expiry]) (closing #[])
      else .revert (some ASSET_NOT_LISTED))
  refine .no (args_long A small rfl) <| .yes f0 <| .yes f1 <| does_configuring small may flag fun done => ?_
  refine does_listed (c := ⟨w.enter, #[], done⟩) hF (by decide +kernel) a0 ?_ ?_ (.reverts (error_bytes (by decide)))
  all_goals
    exact does_lastCall (c := ⟨w.enter, #[], done⟩) (want := [.lit 0x34, cd 4, cd 0x24]) small may hF (by decide)
      (by decide +kernel) <| vals_cons rfl <| vals_cons a0 <| vals_cons a1 vals_nil

theorem serves_23 : Serves 23 := by
  rintro ⟨call, label⟩ M w _ hn wf
  cases call with
  | syncIndexesState _ =>
    exact ⟨syncIndexesStateFn, member 31 rfl, rfl, syncIndexes_serves wf.decodes (flag_of wf (has_of_args wf.decodes))⟩
  | syncRatesState _ =>
    exact ⟨syncRatesStateFn, member 32 rfl, rfl, syncRates_serves wf.decodes (flag_of wf (has_of_args wf.decodes))⟩
  | setLiquidationGracePeriod _ _ =>
    exact ⟨setLiquidationGracePeriodFn, member 33 rfl, rfl,
      gracePeriod_serves wf.decodes (flag_of wf (has_of_args wf.decodes))⟩
  | view v => cases v <;> cases hn
  | _ => cases hn

theorem f23_configurator_calls : AavePoolEthImpl.f23_configurator_calls := implements_of_serves serves_23

theorem f23_configurator_calls_complete : AavePoolEthImpl.f23_configurator_calls_complete :=
  completes_of_serves serves_23

end AaveV3EthereumVerify.Proofs.Pool
