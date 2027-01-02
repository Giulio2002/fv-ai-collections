import AaveV3EthereumVerify.Proofs.Corrected.Rules
import AaveV3EthereumVerify.Proofs.Pool.Writes

/-!
# Functions that return a word of a library (`AaveV3EthereumVerify.Proofs.Corrected.Operations`)

F-8, F-11, F-18, F-21 and F-26. If their library has no code, the run ends in a revert or out of gas, as
`Corrected/Rules.lean` says.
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

/-! ## F-8 -/

theorem withdraw_serves {asset recipient : Address} {amount : U256}
    (A : Args M.calldata 0x69328dec [asset.toU256, amount, recipient.toU256])
    (flag : (w.transient GUARD_SLOT).toNat ≤ 1) :
    withdrawFn.Serves ⟨.withdraw asset amount recipient, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford id
  have a0 : (cd 4).eval M e = asset.toU256 := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = amount := args_word A 1 rfl
  have a2 : (cd 0x44).eval M e = recipient.toU256 := args_word A 2 rfl
  have f0 := fits_address a0
  have f2 := fits_address a2
  have hF := holds_cons f0 (holds_cons f2 holds_nil)
  show Does _ static M state substate whole e withdrawTree ⟨w, #[], []⟩
    (guarded w fun w => askProvider w GET_PRICE_ORACLE fun oracle =>
      library w SUPPLY_LOGIC 0x186dea44
        (words [RESERVES, RESERVES_LIST, EMODE_CATEGORIES, userConfigSlot M.caller, M.caller.toU256,
          asset.toU256, STRATEGY.toU256, amount, recipient.toU256, oracle.toU256, w.eMode M.caller])
        (closingWith #[]))
  refine .no (args_long A small rfl) <| .yes f0 <| .yes f2 <| does_guarded may flag <|
    does_askProvider small input_priceOracle fun oracle done ho => .read fun h => ?_
  have h : e.w 3 = w.enter.storage (addrMappingSlot USERS_EMODE M.caller) :=
    h.trans (congrArg w.enter.storage (val_slot rfl))
  exact does_lastCallWith (c := ⟨w.enter, #[], done⟩)
    (want := [.lit 0x34, .lit 0x36, .lit 0x37, .hash2 caller (.lit 0x35), caller, cd 4,
      .lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb, cd 0x24, cd 0x44, .rload 0 (.lit 0), low' (.var 3) 0xff])
    small may (holds_cons (fits_address ho) hF) (by decide) (by decide) (by decide +kernel) <|
    vals_cons rfl <| vals_cons rfl <| vals_cons rfl <| vals_cons (val_slot rfl) <| vals_cons rfl <| vals_cons a0 <|
    vals_cons val_strategy <| vals_cons a1 <| vals_cons a2 <| vals_cons ho <| vals_cons (val_eMode h) vals_nil

theorem serves_8 : Serves 8 := by
  rintro ⟨call, label⟩ M w _ hn wf
  cases call with
  | withdraw _ _ _ =>
    exact ⟨withdrawFn, member 3 rfl, rfl, withdraw_serves wf.decodes (flag_of wf (has_of_args wf.decodes))⟩
  | view v => cases v <;> cases hn
  | _ => cases hn

theorem f8_withdraw : AavePoolEthImpl.f8_withdraw := implements_of_serves serves_8

theorem f8_withdraw_complete : AavePoolEthImpl.f8_withdraw_complete := completes_of_serves serves_8

/-! ## F-18 -/

theorem eliminateDeficit_serves {asset : Address} {amount : U256}
    (A : Args M.calldata 0xa1d2f3c4 [asset.toU256, amount]) (flag : (w.transient GUARD_SLOT).toNat ≤ 1) :
    eliminateReserveDeficitFn.Serves ⟨.eliminateReserveDeficit asset amount, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford id
  have a0 : (cd 4).eval M e = asset.toU256 := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = amount := args_word A 1 rfl
  have f0 := fits_address a0
  have hF := holds_cons f0 holds_nil
  show Does _ static M state substate whole e eliminateReserveDeficitTree ⟨w, #[], []⟩
    (guarded w fun w => askProvider w (getAddressCall UMBRELLA_KEY) fun umbrella =>
      if umbrella = M.caller then
        library w LIQUIDATION_LOGIC 0x7e9e608c
          (words [RESERVES, userConfigSlot M.caller, M.caller.toU256, asset.toU256, STRATEGY.toU256, amount])
          (closingWith #[])
      else .revert (some CALLER_NOT_UMBRELLA))
  refine .no (args_long A small rfl) <| .yes f0 <| does_guarded may flag <|
    does_askProvider small input_umbrella fun umbrella done ho => .branch (fun yes => ?_) fun no => ?_
  · rw [ite_eq_left ((is_caller_iff ho).mp yes)]
    exact does_lastCallWith (c := ⟨w.enter, #[], done⟩)
      (want := [.lit 0x34, .hash2 caller (.lit 0x35), caller, cd 4, .lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb,
        cd 0x24])
      small may hF (by decide) (by decide) (by decide +kernel) <|
      vals_cons rfl <| vals_cons (val_slot rfl) <| vals_cons rfl <| vals_cons a0 <| vals_cons val_strategy <|
      vals_cons a1 vals_nil
  · rw [ite_eq_right fun yes => (is_caller_iff ho).mpr yes no]
    exact .reverts (error_bytes (by decide))

theorem serves_18 : Serves 18 := by
  rintro ⟨call, label⟩ M w _ hn wf
  cases call with
  | eliminateReserveDeficit _ _ =>
    exact ⟨eliminateReserveDeficitFn, member 20 rfl, rfl,
      eliminateDeficit_serves wf.decodes (flag_of wf (has_of_args wf.decodes))⟩
  | view v => cases v <;> cases hn
  | _ => cases hn

theorem f18_eliminate_deficit : AavePoolEthImpl.f18_eliminate_deficit := implements_of_serves serves_18

theorem f18_eliminate_deficit_complete : AavePoolEthImpl.f18_eliminate_deficit_complete := completes_of_serves serves_18

/-! ## F-11 -/

/-- A mode above 2 may also be refused later. -/
theorem does_later {t : Tree} {mode : U256} {data : Option ByteArray} {script : Script}
    (h : Does K static M state substate whole e t c script) :
    Does K static M state substate whole e t c (checkingMode mode data script) := by
  unfold checkingMode
  split
  · exact h
  · exact .other h

/-- `executeRepay`, from the check of the mode on. `u` is the word of the user, and `b` that of `useATokens`. -/
theorem does_repaying {j k m j' n : Nat} {input : List Piece} {slot u b : W} {asset user : Address}
    {amount mode : U256} {useATokens : Bool} (small : Small M e) (may : M.isStatic = true → static) (hF : F.Hold M e)
    (a0 : (cd 4).eval M e = asset.toU256) (a1 : (cd 0x24).eval M e = amount) (a2 : (cd 0x44).eval M e = mode)
    (hu : u.eval M e = user.toU256) (hb : b.eval M e = boolWord useATokens)
    (hs : slot.like F (.hash2 u (.lit 0x38)) = true)
    (hi : sameInput ((fits (.rload k (.lit 0)) B160, true) :: F) 0x38ca4d8a [.lit 0x34, .lit 0x36, .lit 0x37,
      .hash2 u (.lit 0x35), cd 4, caller, .lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb, cd 0x24, cd 0x44, u, b,
      .rload k (.lit 0), low' (.var m) 0xff] input = true) :
    Does K static M state substate whole e
      (.branch (.bin .gt (cd 0x44) (.lit 2)) (.revert [head 0x4e487b71, .word (.lit 0x21)]) <|
        .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0xfca513a8] j k <|
        .branch (.var j) (refuse (.bin .slt (.rsize k) (.lit 0x20)) <| need (fits (.rload k (.lit 0)) B160) <|
          .read (.sload slot) m <|
          .call .delegatecall (.lit 0x52da0ce88202d1542543598d1e1e27f0d344726a) input j' n <|
          .branch (.var j') (refuse (.bin .slt (.rsize n) (.lit 0x20)) <| .tstore G (.lit 0) <|
            .stop [.word (.rload n (.lit 0))]) (passOn n)) <| passOn k) c
      (repaying M c.w c.logs asset amount mode user useATokens) := by
  refine does_checkingMode a2 (fun _ h => nomatch h) fun fine =>
    does_askProvider small input_priceOracle fun oracle done ho => .read fun h => ?_
  have h : e.w m = c.w.storage (addrMappingSlot USERS_EMODE user) :=
    h.trans (congrArg c.w.storage (slot_eq hF hs hu))
  rw [ite_eq_left fine]
  exact does_lastCallWith (c := ⟨c.w, c.logs, done⟩) small may (holds_cons (fits_address ho) hF) (by decide) (by decide)
    hi <| vals_cons rfl <| vals_cons rfl <| vals_cons rfl <| vals_cons (val_slot hu) <| vals_cons a0 <| vals_cons rfl <|
    vals_cons val_strategy <| vals_cons a1 <| vals_cons a2 <| vals_cons hu <| vals_cons hb <| vals_cons ho <|
    vals_cons (val_eMode h) vals_nil

theorem repay_serves {asset onBehalfOf : Address} {amount mode : U256}
    (A : Args M.calldata 0x573ade81 [asset.toU256, amount, mode, onBehalfOf.toU256])
    (flag : (w.transient GUARD_SLOT).toNat ≤ 1) :
    repayFn.Serves ⟨.repay asset amount mode onBehalfOf, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford id
  have a0 : (cd 4).eval M e = asset.toU256 := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = amount := args_word A 1 rfl
  have a2 : (cd 0x44).eval M e = mode := args_word A 2 rfl
  have a3 : (cd 0x64).eval M e = onBehalfOf.toU256 := args_word A 3 rfl
  have f0 := fits_address a0
  have f3 := fits_address a3
  have hF := holds_cons f0 (holds_cons f3 holds_nil)
  show Does _ static M state substate whole e repayTree ⟨w, #[], []⟩
    (guarded w fun w => repaying M w #[] asset amount mode onBehalfOf false)
  exact .no (args_long A small rfl) <| .yes f0 <| .yes f3 <| does_guarded may flag <|
    does_repaying (c := ⟨w.enter, #[], []⟩) (u := cd 0x64) (b := .lit 0) small may hF a0 a1 a2 a3 rfl
      (by decide +kernel) (by decide +kernel)

theorem repayWithATokens_serves {asset : Address} {amount mode : U256}
    (A : Args M.calldata 0x2dad97d4 [asset.toU256, amount, mode]) (flag : (w.transient GUARD_SLOT).toNat ≤ 1) :
    repayWithATokensFn.Serves ⟨.repayWithATokens asset amount mode, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford id
  have a0 : (cd 4).eval M e = asset.toU256 := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = amount := args_word A 1 rfl
  have a2 : (cd 0x44).eval M e = mode := args_word A 2 rfl
  have f0 := fits_address a0
  have hF := holds_cons f0 holds_nil
  show Does _ static M state substate whole e repayWithATokensTree ⟨w, #[], []⟩
    (guarded w fun w => repaying M w #[] asset amount mode M.caller true)
  exact .no (args_long A small rfl) <| .yes f0 <| does_guarded may flag <|
    does_repaying (c := ⟨w.enter, #[], []⟩) (u := caller) (b := .lit 1) small may hF a0 a1 a2 rfl rfl
      (by decide +kernel) (by decide +kernel)

theorem repayWithPermit_serves {asset onBehalfOf : Address} {amount mode deadline r s : U256} {v : BitVec 8}
    (A : Args M.calldata 0xee3e210b [asset.toU256, amount, mode, onBehalfOf.toU256, deadline, numWord v, r, s])
    (flag : (w.transient GUARD_SLOT).toNat ≤ 1) :
    repayWithPermitFn.Serves ⟨.repayWithPermit asset amount mode onBehalfOf deadline v r s, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford id
  have a0 : (cd 4).eval M e = asset.toU256 := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = amount := args_word A 1 rfl
  have a2 : (cd 0x44).eval M e = mode := args_word A 2 rfl
  have a3 : (cd 0x64).eval M e = onBehalfOf.toU256 := args_word A 3 rfl
  have a4 : (cd 0x84).eval M e = deadline := args_word A 4 rfl
  have a5 : (cd 0xa4).eval M e = numWord v := args_word A 5 rfl
  have a6 : (cd 0xc4).eval M e = r := args_word A 6 rfl
  have a7 : (cd 0xe4).eval M e = s := args_word A 7 rfl
  have f0 := fits_address a0
  have f3 := fits_address a3
  have f5 : (fits (cd 0xa4) 0xff).eval M e ≠ 0 := fits_num a5
  have hF := holds_cons f0 (holds_cons f3 (holds_cons f5 holds_nil))
  show Does _ static M state substate whole e repayWithPermitTree ⟨w, #[], []⟩
    (guarded w fun w => checkingMode mode none <| permitting M w asset amount deadline v r s fun w logs =>
      repaying M w logs asset amount mode onBehalfOf false)
  exact .no (args_long A small rfl) <| .yes f0 <| .yes f3 <| .yes f5 <| does_guarded may flag <| does_later <|
    does_permitting (c := ⟨w.enter, #[], []⟩) hF a0 a1 a4 a5 a6 a7 (by decide +kernel) rfl
      (fun r done => does_repaying (c := ⟨r.world, r.logs, done⟩) (u := cd 0x64) (b := .lit 0) small may hF a0 a1 a2 a3
        rfl (by decide +kernel) (by decide +kernel))
      fun r done => does_repaying (c := ⟨r.world, r.logs, done⟩) (u := cd 0x64) (b := .lit 0) small may hF a0 a1 a2 a3
        rfl (by decide +kernel) (by decide +kernel)

theorem serves_11 : Serves 11 := by
  rintro ⟨call, label⟩ M w _ hn wf
  cases call with
  | repay _ _ _ _ =>
    exact ⟨repayFn, member 5 rfl, rfl, repay_serves wf.decodes (flag_of wf (has_of_args wf.decodes))⟩
  | repayWithPermit _ _ _ _ _ _ _ _ =>
    exact ⟨repayWithPermitFn, member 6 rfl, rfl,
      repayWithPermit_serves wf.decodes (flag_of wf (has_of_args wf.decodes))⟩
  | repayWithATokens _ _ _ =>
    exact ⟨repayWithATokensFn, member 7 rfl, rfl,
      repayWithATokens_serves wf.decodes (flag_of wf (has_of_args wf.decodes))⟩
  | view v => cases v <;> cases hn
  | _ => cases hn

theorem f11_repay : AavePoolEthImpl.f11_repay := implements_of_serves serves_11

theorem f11_repay_complete : AavePoolEthImpl.f11_repay_complete := completes_of_serves serves_11

/-! ## F-26 -/

theorem accountData_serves {user : Address} (A : Args M.calldata 0xbf92857c [user.toU256]) :
    getUserAccountDataFn.Serves ⟨.view (.getUserAccountData user), label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have a0 : (cd 4).eval M e = user.toU256 := args_word A 0 rfl
  have f0 := fits_address a0
  have hF := holds_cons f0 holds_nil
  show Does _ static M state substate whole e getUserAccountDataTree ⟨w, #[], []⟩
    (askProvider w GET_PRICE_ORACLE fun oracle =>
      library w POOL_LOGIC 0x26ec273f
        (words [RESERVES, RESERVES_LIST, EMODE_CATEGORIES, w.userConfig user, user.toU256, oracle.toU256,
          w.eMode user])
        fun r => match r.asWords 6 with
          | some values => .finish r.world r.logs (encodeArgs (words values))
          | none => .revert none)
  refine .no (args_long A small rfl) <| .yes f0 <| .read fun h0 =>
    does_askProvider small input_priceOracle fun oracle done ho => .read fun h => ?_
  have h0 : (W.var 0).eval M e = w.userConfig user :=
    h0.trans (congrArg w.storage (slot_eq (b := cd 4) hF (by decide +kernel) a0))
  have h : e.w 3 = w.storage (addrMappingSlot USERS_EMODE user) :=
    h.trans (congrArg w.storage (slot_eq (b := cd 4) hF (by decide +kernel) a0))
  refine does_libraryAfter (c := ⟨w, #[], done⟩) small (by decide) (by decide)
    (sameInput_sound (want := [.lit 0x34, .lit 0x36, .lit 0x37, .var 0, cd 4, .rload 0 (.lit 0), low' (.var 3) 0xff])
      (holds_cons (fits_address ho) hF) (by decide +kernel) <| vals_cons rfl <| vals_cons rfl <| vals_cons rfl <|
      vals_cons h0 <| vals_cons a0 <| vals_cons ho <| vals_cons (val_eMode h) vals_nil)
    (fun r done ok reply => .branch (fun short => ?_) fun long => ?_)
    fun _ reply => .yes (short_of_empty small reply (by decide) (by decide)) .refuses
  · have short := (short_iff_reply small (by decide)).mp short
    have none : r.asWords 6 = none := ite_eq_right fun h => by
      rw [reply] at short
      have := h.2
      omega
    rw [none]
    exact .refuses
  · have long := (not_congr (short_iff_reply small (by decide))).mp (fun h => h long)
    have some : r.asWords 6 = some ((List.range 6).map fun i => loadWord r.output (32 * i) 32) := ite_eq_left
      ⟨ok, by rw [reply] at long; omega⟩
    rw [some]
    refine .finish rfl Array.empty_append (answer_bytes (ws := [.rload 1 (.lit 0), .rload 1 (.lit 0x20),
      .rload 1 (.lit 0x40), .rload 1 (.lit 0x60), .rload 1 (.lit 0x80), .rload 1 (.lit 0xa0)]) ?_)
    rw [← reply]
    rfl

theorem serves_26 : Serves 26 := by
  rintro ⟨call, label⟩ M w _ hn wf
  cases call with
  | view v =>
    cases v with
    | getUserAccountData _ => exact ⟨getUserAccountDataFn, member 35 rfl, rfl, accountData_serves wf.decodes⟩
    | _ => cases hn
  | _ => cases hn

theorem f26_account_data : AavePoolEthImpl.f26_account_data := implements_of_serves serves_26

theorem f26_account_data_complete : AavePoolEthImpl.f26_account_data_complete := completes_of_serves serves_26

/-! ## F-21 -/

/-- A word that passes the test for a `bool` is 0 or 1. -/
theorem isBool_iff {a : W} : (isBool a).eval M e ≠ 0 ↔ a.eval M e = 0 ∨ a.eval M e = 1 := by
  rw [← W.true_iff]
  show a.eval M e = isZero (isZero (a.eval M e)) ↔ _
  generalize a.eval M e = x
  by_cases h0 : x = 0
  · subst h0; decide
  · have : isZero (isZero x) = 1 := by
      have : isZero x = 0 := Classical.not_not.mp fun h => h0 ((isZero_ne_zero _).mp h)
      rw [this]
      rfl
    rw [this]
    exact ⟨.inr, fun h => h.resolve_left h0⟩

/-- The end of `initReserve`: the counter goes up when the library says that the reserve is new. -/
theorem does_counting {i j k : Nat} {r : Reply} {done : List OutCall} {logs : Array Log} (small : Small M e)
    (may : M.isStatic = true → static) (ok : r.ok = true) (reply : e.b k = r.output) :
    Does K static M state substate whole e
      (refuse (.bin .slt (.rsize k) (.lit 0x20)) <| need (isBool (.rload k (.lit 0))) <|
        .branch (.rload k (.lit 0)) (
          .read (.sload (.lit 0x3b)) i <|
          .branch (plus 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0001 (counter i)) (
            .read (.sload (.lit 0x3b)) j <|
            .sstore (.lit 0x3b) (.bin .or (.bin .mul (low 0xffff (plus 1 (counter i))) (.bin .exp (.lit 0x100) (.lit 8)))
              (.bin .and (.un .not (.bin .mul (.lit 0xffff) (.bin .exp (.lit 0x100) (.lit 8)))) (.var j))) <|
            .tstore G (.lit 0) <| .stop []) <|
          .revert [head 0x4e487b71, .word (.lit 0x11)]) <|
        .tstore G (.lit 0) <| .stop []) ⟨r.world, logs, done⟩
      (match r.asBool with
        | some true =>
          if r.world.reservesCount.toNat + 1 < 2 ^ 16 then
            .finish (r.world.storeField COUNT_SLOT 8 2 (natWord (r.world.reservesCount.toNat + 1))).leave logs .empty
          else .revert none
        | some false => .finish r.world.leave logs .empty
        | none => .revert none) := by
  have word : (W.rload k (.lit 0)).eval M e = loadWord r.output 0 32 := by
    show loadWord (e.b k) (BitVec.ofNat 256 0).toNat 32 = _
    rw [reply]
    rfl
  refine .branch (fun short => ?_) fun long => ?_
  · have short := (short_iff_reply small (by decide)).mp short
    have none : r.asBool = none := by
      unfold Reply.asBool Reply.asWord
      rw [ite_eq_right (fun h => by rw [reply] at short; omega)]
      rfl
    rw [none]
    exact .refuses
  have long := (not_congr (short_iff_reply small (by decide))).mp (fun h => h long)
  have is : r.asBool = (if loadWord r.output 0 32 = 1 then some true else if loadWord r.output 0 32 = 0 then some false
      else none) := by
    unfold Reply.asBool Reply.asWord
    rw [ite_eq_left ⟨ok, by rw [reply] at long; omega⟩]
    rfl
  rw [← word] at is
  refine .branch (fun fine => ?_) fun wrong => ?_
  · rcases isBool_iff.mp fine with zero | one
    · rw [is, zero]
      refine .no zero <| .tstore may ?_
      rw [guard_slot]
      exact .finish rfl rfl rfl
    · rw [is, one]
      refine .yes (by rw [one]; decide) <| .read fun read => ?_
      have count := eval_counter (M := M) (w := r.world) read
      have little := count_small r.world
      have room : (plus 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0001 (counter i)).eval M e ≠ 0 ↔
          r.world.reservesCount.toNat + 1 < 2 ^ 16 := by
        show BitVec.ofNat 256 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0001 +
          (counter i).eval M e ≠ 0 ↔ _
        rw [count]
        constructor
        · intro h
          refine Nat.lt_of_le_of_ne little fun full => h (BitVec.eq_of_toNat_eq ?_)
          rw [BitVec.toNat_add, ofNat_toNat (by decide), show r.world.reservesCount.toNat = 0xffff by omega]
          rfl
        · intro h zero
          have := congrArg BitVec.toNat zero
          rw [BitVec.toNat_add, ofNat_toNat (by decide)] at this
          have zero : (0 : U256).toNat = 0 := rfl
          omega
      refine .branch (fun yes => .read fun read' => .sstore may <| .tstore may ?_) fun no => ?_
      · have next : (plus 1 (counter i)).eval M e = natWord (r.world.reservesCount.toNat + 1) := by
          show BitVec.ofNat 256 1 + (counter i).eval M e = _
          rw [count]
          refine BitVec.eq_of_toNat_eq ?_
          unfold natWord
          rw [BitVec.toNat_add, ofNat_toNat (by decide), ofNat_toNat (by omega)]
          omega
        have value : (W.bin .or (.bin .mul (low 0xffff (plus 1 (counter i))) (.bin .exp (.lit 0x100) (.lit 8)))
            (.bin .and (.un .not (.bin .mul (.lit 0xffff) (.bin .exp (.lit 0x100) (.lit 8)))) (.var j))).eval M e =
            setField (r.world.storage COUNT_SLOT) 8 2 (natWord (r.world.reservesCount.toNat + 1)) := by
          rw [setField_count, ← next, ← exp_word (M := M) (e := e), show r.world.storage COUNT_SLOT = _ from read'.symm]
          rfl
        have fits := room.mp yes
        rw [guard_slot, value]
        show Does K static M state substate whole e _ _ (if _ then _ else _)
        rw [ite_eq_left fits]
        exact .finish rfl rfl rfl
      · show Does K static M state substate whole e _ _ (if _ then _ else _)
        rw [ite_eq_right fun fits => room.mpr fits no]
        exact .refuses
  · have none : r.asBool = none := by
      rw [is, ite_eq_right fun h => isBool_iff.mpr (.inr h) wrong, ite_eq_right fun h => isBool_iff.mpr (.inl h) wrong]
    rw [none]
    exact .refuses

theorem initReserve_serves {asset aToken debt : Address}
    (A : Args M.calldata 0x932f12c8 [asset.toU256, aToken.toU256, debt.toU256])
    (flag : (w.transient GUARD_SLOT).toNat ≤ 1) :
    initReserveFn.Serves ⟨.initReserve asset aToken debt, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford id
  have a0 : (cd 4).eval M e = asset.toU256 := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = aToken.toU256 := args_word A 1 rfl
  have a2 : (cd 0x44).eval M e = debt.toU256 := args_word A 2 rfl
  have f0 := fits_address a0
  have f1 := fits_address a1
  have f2 := fits_address a2
  have hF := holds_cons f0 (holds_cons f1 (holds_cons f2 holds_nil))
  show Does _ static M state substate whole e initReserveTree ⟨w, #[], []⟩
    (configuring M w fun w => library w POOL_LOGIC 0x69fc1bdf
      (words [RESERVES, RESERVES_LIST, asset.toU256, aToken.toU256, debt.toU256, w.reservesCount, natWord MAX_RESERVES])
      fun r => match r.asBool with
        | some true =>
          if r.world.reservesCount.toNat + 1 < 2 ^ 16 then
            .finish (r.world.storeField COUNT_SLOT 8 2 (natWord (r.world.reservesCount.toNat + 1))).leave r.logs .empty
          else .revert none
        | some false => .finish r.world.leave r.logs .empty
        | none => .revert none)
  refine .no (args_long A small rfl) <| .yes f0 <| .yes f1 <| .yes f2 <| does_configuring small may flag fun done =>
    .read fun h => ?_
  have h : (W.var 3).eval M e = w.enter.storage COUNT_SLOT := h.trans (congrArg w.enter.storage
    (show BitVec.ofNat 256 0x3b = COUNT_SLOT by decide))
  have count : (low' (.bin .div (.var 3) (.bin .exp (.lit 0x100) (.lit 8))) 0xffff).eval M e = w.enter.reservesCount := by
    show EthLib.Execution.Evm.div (e.w 3) ((W.bin .exp (.lit 0x100) (.lit 8)).eval M e) &&& BitVec.ofNat 256 0xffff = _
    rw [exp_word]
    exact val_field (b := 8) (n := 2) h
  refine does_libraryAfter (c := ⟨w.enter, #[], done⟩) small (by decide) (by decide)
    (sameInput_sound (want := [.lit 0x34, .lit 0x36, cd 4, cd 0x24, cd 0x44,
      low' (.bin .div (.var 3) (.bin .exp (.lit 0x100) (.lit 8))) 0xffff, .lit 0x80]) hF (by decide +kernel) <|
      vals_cons rfl <| vals_cons rfl <| vals_cons a0 <| vals_cons a1 <| vals_cons a2 <| vals_cons count <|
      vals_cons rfl vals_nil)
    (fun r done ok reply => ?_) fun _ reply => .yes (short_of_empty small reply (by decide) (by decide)) .refuses
  rw [Array.empty_append]
  exact does_counting small may ok reply

theorem serves_21 : Serves 21 := by
  rintro ⟨call, label⟩ M w _ hn wf
  cases call with
  | initReserve _ _ _ =>
    exact ⟨initReserveFn, member 23 rfl, rfl, initReserve_serves wf.decodes (flag_of wf (has_of_args wf.decodes))⟩
  | view v => cases v <;> cases hn
  | _ => cases hn

theorem f21_init_reserve : AavePoolEthImpl.f21_init_reserve := implements_of_serves serves_21

theorem f21_init_reserve_complete : AavePoolEthImpl.f21_init_reserve_complete := completes_of_serves serves_21

end AaveV3EthereumVerify.Proofs.Pool
