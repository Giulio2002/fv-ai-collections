import Weth9Verify.Proofs.Exec.Message
import EthLib.Execution.Proofs.State.Supply
import EthLib.Execution.Proofs.Evm.Call.LoggedMoves

/-!
# The functional requirements F-1 to F-7 (`Weth9Verify.Proofs.Exec.Functions`)

Proofs of locked obligations of `Weth9Verify.Spec.Weth9`. Each is a short argument about `act`,
because `Weth9Verify.Proofs.Exec.Outcome` proved that the pinned bytes follow it.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (Address U256 toAddressMasked)
open EthLib.Execution.Blocks (Log)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open Weth9Verify.Evm
open Weth9Verify.Code.Weth9
open Weth9Verify.Spec.Weth9

/-! ## Common parts -/

/-- **Common rule**: a failed call changes nothing. This holds for any code. -/
theorem common_failure_changes_nothing_holds : common_failure_changes_nothing := by
  rintro msg before sub ended - - ⟨within, ends⟩ failed
  have some : ended.error.isSome = true := by
    cases h : ended.error with
    | none => exact absurd h failed
    | some e => rfl
  exact ⟨processMessage_reads_of_error ends some, fun sender => (incorporateChild_of_error some).1⟩

/-- A call whose sender holds its value enters WETH9. -/
theorem entered_of_funded {msg : Msg} {before : TransactionState} (sub : Substate)
    (funded : msg.value.toNat ≤ before.balanceOf msg.caller) (supply : before.supply < 2 ^ 256) :
    ∃ entry entrySub, Entered TARGET_FORK msg before sub entry entrySub := by
  by_cases moves : msg.shouldTransferValue = true ∧ msg.value ≠ 0
  · have start : startState TARGET_FORK msg before = before := rfl
    have rich : ¬(before.getAccount msg.caller).balance < msg.value := by
      rw [BitVec.lt_def]
      exact Nat.not_lt.mpr funded
    have moved : ∃ moved, before.moveEther TARGET_FORK msg.caller msg.currentTarget msg.value =
        .ok moved := by
      by_cases self : msg.caller = msg.currentTarget
      · rw [← self]
        exact TransactionState.moveEther_self_isOk_iff.mpr rich
      · refine (TransactionState.moveEther_isOk_iff self).mpr ⟨rich, ?_⟩
        have total := TransactionState.balanceOf_add_balanceOf_le_supply before self
        have : (before.getAccount msg.currentTarget).balance.toNat =
          before.balanceOf msg.currentTarget := rfl
        omega
    obtain ⟨moved, eq⟩ := moved
    exact ⟨moved, _, .inr ⟨moves, by rw [start]; exact eq, rfl⟩⟩
  · exact ⟨_, _, .inl ⟨moves, rfl, rfl⟩⟩

/-- The gas that the longest path through the code needs. -/
theorem affordable : 82278 ≤ AFFORDABLE_GAS := by decide

/-- A successful run of an outcome without a payment is the committed effect of the specification. -/
theorem commits {msg : Msg} {before entry : TransactionState} {sub entrySub : Substate}
    {ended : Frame} {effect : Store → Store} {emitted : Log} {output : ByteArray} {w : Bool}
    {gas : Nat} (entered : Entered TARGET_FORK msg before sub entry entrySub)
    (arrived : Arrives before sub entry entrySub)
    (comes : Comes w (effect (storeOf before)) [emitted] (startFrame msg entry entrySub gas) ended)
    (out : ended.output = output) : Commits effect emitted output msg before sub ended := by
  refine ⟨entry, entrySub, entered, comes.state, ?_, ?_, out⟩
  · rw [comes.sub.logs]
    show entrySub.logs ++ #[emitted] = _
    rw [arrived.logs]; rfl
  · rw [comes.sub.accountsToDelete]
    exact arrived.accountsToDelete

/-- The first half of `Rejects`: a call whose outcome is a revert never succeeds. -/
theorem fails_of_revert {msg : Msg} (calls : CallsWeth msg) {before : TransactionState}
    {sub : Substate} {ended : Frame} (deployed : Deployed before)
    (ends : Ends msg before sub ended)
    (reverts : ∀ wei, act msg (storeOf before) wei (decode msg.calldata) = .revert) :
    ended.error ≠ none := by
  intro ok
  obtain ⟨entry, entrySub, -, -, run, h⟩ := success_of_ends calls deployed ends ok
  rw [reverts] at h
  exact h.success run ok

/-- The second half of `Rejects`: with enough gas, the call reverts and changes nothing. -/
theorem reverts_of_revert {msg : Msg} (calls : CallsWeth msg) {before : TransactionState}
    (sub : Substate) (deployed : Deployed before) (runnable : Runnable 82278 msg before)
    (reverts : ∀ wei, act msg (storeOf before) wei (decode msg.calldata) = .revert) :
    ∃ ended, Ends msg before sub ended ∧ Reverts before ended := by
  obtain ⟨entry, entrySub, entered⟩ := entered_of_funded sub runnable.funded runnable.supply
  have arrived := arrives deployed entered
  have h := follows calls entry entrySub (GasMeter.start msg.gas msg.reservoir)
  rw [arrived.store, reverts] at h
  obtain ⟨last, run, error, -⟩ := h.enough (runChild := processRunner TARGET_FORK msg.gas)
    runnable.enough (fun _ => account_of_deployed arrived.deployed) (Nat.le_refl _)
  have ends := (ends_iff calls.2).mpr ⟨entry, entrySub, last, entered, run, rfl⟩
  have error' : (rollbackOnError before last).error = some .revert := by
    rcases rollbackOnError_cases before last with ⟨-, eq⟩ | ⟨-, eq⟩ <;> rw [eq] <;> exact error
  obtain ⟨within, eq⟩ := ends
  exact ⟨_, ⟨within, eq⟩, processMessage_reads_of_error eq (by rw [error']; rfl), error'⟩

theorem rejects {bad : Msg → TransactionState → Prop}
    (reverts : ∀ msg before, CallsWeth msg → bad msg before →
      ∀ wei, act msg (storeOf before) wei (decode msg.calldata) = .revert) : Rejects bad :=
  ⟨fun msg before _ _ calls deployed isBad ends =>
      fails_of_revert calls deployed ends (reverts msg before calls isBad),
    82278, affordable, fun msg before sub calls deployed isBad runnable =>
      reverts_of_revert calls sub deployed runnable (reverts msg before calls isBad)⟩

/-- `Succeeds`, for calls whose outcome is a halt without an error. -/
theorem succeeds {good : Msg → TransactionState → Prop}
    (halts : ∀ msg before, CallsWeth msg → good msg before → ∀ wei, ∃ w store logs output,
      act msg (storeOf before) wei (decode msg.calldata) = .done w store logs output) :
    Succeeds good := by
  refine ⟨82278, affordable, fun msg before sub calls deployed isGood runnable => ?_⟩
  obtain ⟨entry, entrySub, entered⟩ := entered_of_funded sub runnable.funded runnable.supply
  have arrived := arrives deployed entered
  have h := follows calls entry entrySub (GasMeter.start msg.gas msg.reservoir)
  obtain ⟨w, store, logs, output, eq⟩ := halts msg before calls isGood (weiOf entry)
  rw [arrived.store, eq] at h
  obtain ⟨last, run, error, -⟩ := h.enough (runChild := processRunner TARGET_FORK msg.gas)
    runnable.enough (fun _ => account_of_deployed arrived.deployed) (Nat.le_refl _)
  refine ⟨last, (ends_iff calls.2).mpr ⟨entry, entrySub, last, entered, run, ?_⟩, error⟩
  exact (rollbackOnError_of_error_eq_none error).symm

/-! ## The value -/

/-- **Common rule**: every function except `deposit` and the fallback rejects ether. -/
theorem common_rejects_value_holds : common_rejects_value := by
  refine rejects fun msg before _ bad wei => ?_
  obtain ⟨notDeposit, value⟩ := bad
  cases action : decode msg.calldata with
  | deposit => exact absurd action notDeposit
  | _ => exact ite_eq_left value

/-! ## F-1 and F-2: deposits -/

theorem deposits {msg : Msg} (calls : CallsWeth msg) {before : TransactionState}
    {sub : Substate} {ended : Frame} (deployed : Deployed before)
    (asks : decode msg.calldata = .deposit) (ends : Ends msg before sub ended)
    (ok : ended.error = none) : Deposits msg before sub ended := by
  obtain ⟨entry, entrySub, entered, arrived, run, h⟩ := success_of_ends calls deployed ends ok
  rw [asks] at h
  simp only [act] at h
  split at h
  · exact (h.success run ok).elim
  · obtain ⟨comes, -, out⟩ := h.success run ok
    exact commits (effect := credit msg.caller msg.value) entered arrived comes out

theorem f1_deposit_effect_holds : f1_deposit_effect :=
  fun _ _ _ _ calls deployed asks ends ok =>
    deposits calls deployed ((decode_eq_deposit_iff _).mpr (.inl asks)) ends ok

theorem f2_fallback_effect_holds : f2_fallback_effect :=
  fun _ _ _ _ calls deployed asks ends ok =>
    deposits calls deployed ((decode_eq_deposit_iff _).mpr (.inr asks)) ends ok

theorem f1_deposit_succeeds_holds : f1_deposit_succeeds := by
  refine succeeds fun msg before _ good wei => ?_
  rw [(decode_eq_deposit_iff _).mpr (.inl good.1)]
  exact ⟨_, _, _, _, ite_eq_right (by rw [good.2]; exact Bool.false_ne_true)⟩

theorem f2_fallback_succeeds_holds : f2_fallback_succeeds := by
  refine succeeds fun msg before _ good wei => ?_
  rw [(decode_eq_deposit_iff _).mpr (.inr good.1)]
  exact ⟨_, _, _, _, ite_eq_right (by rw [good.2]; exact Bool.false_ne_true)⟩

/-! ## F-4: approvals -/

theorem f4_approve_effect_holds : f4_approve_effect := by
  intro guy wad msg before sub ended calls deployed asks ends ok
  obtain ⟨entry, entrySub, entered, arrived, run, h⟩ := success_of_ends calls deployed ends ok
  rw [asks] at h
  simp only [act] at h
  split at h
  · exact (h.success run ok).elim
  split at h
  · exact (h.success run ok).elim
  · obtain ⟨comes, -, out⟩ := h.success run ok
    exact commits (effect := setAllowance msg.caller guy wad) entered arrived comes out

theorem f4_approve_succeeds_holds : f4_approve_succeeds := by
  refine succeeds fun msg before _ good wei => ?_
  obtain ⟨⟨guy, wad, asks⟩, value, dynamic⟩ := good
  rw [asks]
  refine ⟨_, _, _, _, (ite_eq_right (fun h => h value)).trans
    (ite_eq_right (by rw [dynamic]; exact Bool.false_ne_true))⟩

/-! ## F-5: `transferFrom` -/

theorem set_same (store : Store) (slot value : U256) : store.set slot value slot = value :=
  ite_eq_left rfl

theorem set_other (store : Store) {slot other : U256} (value : U256) (h : other ≠ slot) :
    store.set slot value other = store other :=
  ite_eq_right h

/-- A debit and a credit of the same account cancel. -/
theorem credit_debit_same (who : Address) (wad : U256) (store : Store) :
    credit who wad (debit who wad store) (balanceSlot who) = store (balanceSlot who) := by
  unfold credit debit
  rw [set_same, set_same, BitVec.sub_add_cancel]

theorem f5_transferFrom_effect_holds : f5_transferFrom_effect := by
  intro src dst wad msg before sub ended calls deployed asks ends ok
  obtain ⟨entry, entrySub, entered, arrived, run, h⟩ := success_of_ends calls deployed ends ok
  rw [asks] at h
  simp only [act] at h
  split at h
  · exact (h.success run ok).elim
  split at h
  · exact (h.success run ok).elim
  split at h
  · exact (h.success run ok).elim
  split at h
  · exact (h.success run ok).elim
  obtain ⟨comes, -, out⟩ := h.success run ok
  refine ⟨commits (effect := transferEffect msg.caller src dst wad) entered arrived comes out, ?_⟩
  rintro rfl apart
  show storeOf ended.state (balanceSlot src) = storeOf before (balanceSlot src)
  rw [SetsStorage.store comes.state]
  unfold transferEffect
  rw [credit_debit_same]
  unfold spendAllowance
  split
  · exact set_other _ _ apart
  · rfl

theorem f5_transferFrom_rejects_holds : f5_transferFrom_rejects := by
  refine rejects fun msg before _ bad wei => ?_
  obtain ⟨src, dst, wad, asks, blocked⟩ := bad
  rw [asks]
  simp only [act]
  split
  · rfl
  split
  · rfl
  · rename_i covered
    exact ite_eq_left (blocked.resolve_left covered)

theorem f5_transferFrom_succeeds_holds : f5_transferFrom_succeeds := by
  refine succeeds fun msg before _ good wei => ?_
  obtain ⟨⟨src, dst, wad, asks, free⟩, value, dynamic⟩ := good
  rw [asks]
  refine ⟨_, _, _, _, (ite_eq_right (fun h => h value)).trans
    ((ite_eq_right (fun h => free (.inl h))).trans
      ((ite_eq_right (fun h => free (.inr h))).trans
        (ite_eq_right (by rw [dynamic]; exact Bool.false_ne_true))))⟩

/-! ## F-6: `transfer` -/

theorem f6_transfer_effect_holds : f6_transfer_effect := by
  intro dst wad msg before sub ended calls deployed asks ends ok
  obtain ⟨entry, entrySub, entered, arrived, run, h⟩ := success_of_ends calls deployed ends ok
  rw [asks] at h
  simp only [act] at h
  split at h
  · exact (h.success run ok).elim
  split at h
  · exact (h.success run ok).elim
  split at h
  · exact (h.success run ok).elim
  obtain ⟨comes, -, out⟩ := h.success run ok
  refine ⟨commits (effect := fun store => credit dst wad (debit msg.caller wad store)) entered
    arrived comes out, ?_⟩
  rintro rfl
  show storeOf ended.state (balanceSlot msg.caller) = storeOf before (balanceSlot msg.caller)
  rw [SetsStorage.store comes.state]
  exact credit_debit_same ..

theorem f6_transfer_rejects_holds : f6_transfer_rejects := by
  refine rejects fun msg before _ bad wei => ?_
  obtain ⟨dst, wad, asks, low⟩ := bad
  rw [asks]
  simp only [act]
  split
  · rfl
  · exact ite_eq_left low

theorem f6_transfer_succeeds_holds : f6_transfer_succeeds := by
  refine succeeds fun msg before _ good wei => ?_
  obtain ⟨⟨dst, wad, asks, covered⟩, value, dynamic⟩ := good
  rw [asks]
  refine ⟨_, _, _, _, (ite_eq_right (fun h => h value)).trans
    ((ite_eq_right (BitVec.not_lt.mpr covered)).trans
      (ite_eq_right (by rw [dynamic]; exact Bool.false_ne_true)))⟩

/-! ## F-3: a withdrawal without cover -/

theorem f3_withdraw_rejects_holds : f3_withdraw_rejects := by
  refine rejects fun msg before _ bad wei => ?_
  obtain ⟨wad, asks, low⟩ := bad
  rw [asks]
  simp only [act]
  split
  · rfl
  · exact ite_eq_left low

end Weth9Verify.Proofs.Exec
