import Weth9Verify.Proofs.Exec.Invariants

/-!
# Direct calls to WETH9 (`Weth9Verify.Proofs.Exec.Direct`)

I-2 and I-4 by function: what a single call does, when the run is a call to WETH9 itself.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (Address U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State
open Weth9Verify.Evm
open Weth9Verify.Code.Weth9
open Weth9Verify.Spec.Weth9
open Weth9Verify.Spec.System

/-! ## The depth of the frames of a run -/

/-- The depth at the start of a run. -/
def startDepth : Start → Nat
  | .frame evm | .body evm => evm.message.depth
  | .call msg _ _ _ | .create msg _ _ _ => msg.depth

theorem startDepth_child (caller : Frame) (message : Msg) :
    startDepth (BurnStart.child caller message) = message.depth := by
  unfold BurnStart.child
  split <;> rfl

/-- A run only goes through frames at the depth of its start, or deeper. -/
theorem depth_of_hits {start : Start} {evm : Frame} (hits : Hits start evm) :
    startDepth start ≤ evm.message.depth := by
  induction hits with
  | here => exact Nat.le_refl _
  | next _ h _ ih =>
    exact Nat.le_trans (Nat.le_of_eq (congrArg (·.depth) (stepRules_messageCode.step h).1.symm)) ih
  | childRun _ h _ ih =>
    rw [startDepth_child, depth_of_step_eq_child h] at ih
    exact Nat.le_of_succ_le ih
  | childTail _ h _ resumed _ ih =>
    exact Nat.le_trans (Nat.le_of_eq (congrArg (·.depth) (resumed_state h resumed).1.symm)) ih
  | body _ _ ih | call _ _ ih | create _ _ ih => exact ih

/-! ## The first frame -/

section

variable {users : List Address} {run : Launch} {ended : Frame}

theorem start_of_calls (calls : CallsWeth run.msg) : run.start =
    .call run.msg run.before run.sub (GasMeter.start run.msg.gas run.msg.reservoir) := by
  unfold Launch.start
  rw [calls.2.target]

theorem ends_of_calls (calls : CallsWeth run.msg) (ends : run.EndsIn ended) :
    Ends run.msg run.before run.sub ended := by
  unfold Launch.EndsIn at ends
  rwa [calls.2.target] at ends

/-- A direct call goes through its first frame, so it involves only `users`. -/
theorem involves_of_calls (admissible : Admissible users run) (calls : CallsWeth run.msg)
    {entry : TransactionState} {entrySub : Substate}
    (entered : Entered TARGET_FORK run.msg run.before run.sub entry entrySub) :
    Involves users run.msg := by
  refine admissible.2.2.2.2.users (startFrame run.msg entry entrySub
    (GasMeter.start run.msg.gas run.msg.reservoir)) ?_ calls.2.currentTarget
  unfold Launch.Visits
  rw [start_of_calls calls]
  exact .call entered (.body (noPrecompile calls.2) (.here _))

/-- What a direct call that succeeds does, if it is not a withdrawal. -/
theorem direct_success (admissible : Admissible users run) (calls : CallsWeth run.msg)
    (ends : run.EndsIn ended) (ok : ended.error = none)
    (other : ∀ wad, decode run.msg.calldata ≠ .withdraw wad) :
    Involves users run.msg ∧
      Allowed run.msg (storeOf run.before) (decode run.msg.calldata) ∧
      storeOf ended.state = effect run.msg (storeOf run.before) (decode run.msg.calldata) ∧
      etherHeld ended.state = etherHeld run.before + run.msg.value.toNat := by
  obtain ⟨entry, entrySub, entered, arrived, ran, -⟩ :=
    success_of_ends calls admissible.1 (ends_of_calls calls ends) ok
  obtain ⟨allowed, state⟩ := call_success calls other ran ok
  have ether := ((ready_of_admissible admissible).entered entered).2.2
  unfold arriving at ether
  rw [ite_eq_left calls.2.currentTarget] at ether
  rw [arrived.store] at allowed state
  exact ⟨involves_of_calls admissible calls entered, allowed, SetsStorage.store state,
    (etherHeld_same state).trans ether⟩

/-! ## I-4 -/

/-- **I-4**, by function. -/
theorem i4_allowance_by_function_holds : i4_allowance_by_function := by
  intro users run ended owner spender admissible calls ends ok ho hs other
  obtain ⟨⟨caller, others⟩, allowed, store, -⟩ := direct_success admissible calls ends ok other
  have apart := admissible.2.2.2.1
  show storeOf ended.state (allowanceSlot owner spender) = _
  rw [store]
  revert others allowed other
  cases action : decode run.msg.calldata with
  | withdraw wad => exact fun other _ _ => (other wad rfl).elim
  | deposit =>
    intro _ _ _
    exact credit_allowance apart ho hs caller
  | transfer dst wad =>
    intro _ others _
    exact (credit_allowance apart ho hs (others dst (by simp [affected]))).trans
      (debit_allowance apart ho hs caller)
  | approve guy wad =>
    intro _ others _
    have hg := others guy (by simp [affected])
    simp only [effect, setAllowance, allowanceAfter]
    split
    · rename_i same
      rw [same.1, same.2]
      exact Store.set_same _ _ _
    · rename_i differ
      refine Store.set_other _ _ fun same => differ ?_
      obtain ⟨h₁, h₂⟩ := SlotsApart.allowance_inj apart ho hs caller hg same
      exact ⟨h₁.symm, h₂.symm⟩
  | transferFrom src dst wad =>
    intro _ others _
    have hsrc := others src (by simp [affected])
    have hd := others dst (by simp [affected])
    simp only [effect, transferEffect, credit_allowance apart ho hs hd,
      debit_allowance apart ho hs hsrc, allowanceAfter]
    unfold spendAllowance
    by_cases same : src = owner ∧ run.msg.caller = spender
    · obtain ⟨rfl, rfl⟩ := same
      by_cases finite : src ≠ run.msg.caller ∧
          storeOf run.before (allowanceSlot src run.msg.caller) ≠ UNLIMITED
      · rw [ite_eq_left finite, ite_eq_left ⟨rfl, rfl, Ne.symm finite.1, finite.2⟩]
        exact Store.set_same _ _ _
      · rw [ite_eq_right finite, ite_eq_right fun h => finite ⟨Ne.symm h.2.2.1, h.2.2.2⟩]
        rfl
    · refine Eq.trans ?_ (ite_eq_right fun h => same ⟨h.1, h.2.1⟩).symm
      split
      · refine Store.set_other _ _ fun eq => same ?_
        obtain ⟨h₁, h₂⟩ := SlotsApart.allowance_inj apart ho hs hsrc caller eq
        exact ⟨h₁.symm, h₂.symm⟩
      · rfl
  | _ => exact fun _ _ _ => rfl

/-! ## I-2 -/

/-- A withdrawal in which nobody else calls WETH9, and no SELFDESTRUCT has it as its beneficiary. -/
theorem withdraw_flow {wad : U256} (admissible : Admissible users run) (calls : CallsWeth run.msg)
    (ends : run.EndsIn ended) (ok : ended.error = none)
    (action : decode run.msg.calldata = .withdraw wad)
    (alone : ∀ evm, run.EntersWeth evm → evm.message = run.msg)
    (calm : ∀ evm, run.Visits evm → ¬ForcesEther evm) :
    totalBalance users ended.state + wad.toNat = totalBalance users run.before ∧
      etherHeld ended.state + wad.toNat = etherHeld run.before := by
  have apart := admissible.2.2.2.1
  obtain ⟨log, cert⟩ := ran_of_endsIn ends
  have fine := fine_of_admissible admissible
  unfold Launch.EntersWeth Launch.Visits at alone
  unfold Launch.Visits at calm
  rw [start_of_calls calls] at cert fine alone calm
  cases cert with
  | @call _ _ entry _ entrySub _ last log entered cert block =>
    have error : last.error = none := by
      rcases rollbackOnError_cases run.before last with ⟨some, eq⟩ | ⟨none, eq⟩
      · rw [eq] at ok
        rw [show last.error = none from ok] at some
        cases some
      · simpa using none
    rw [rollbackOnError_of_error_eq_none error]
    have involves := involves_of_calls admissible calls entered
    cases cert with
    | skipPrecompile _ _ selected => cases (noPrecompile calls.2).symm.trans selected
    | precompile selected => cases (noPrecompile calls.2).symm.trans selected
    | bodyFrame selected cert =>
      have ran := run_of_cert cert _ rfl (Nat.le_refl _)
      obtain ⟨value, covered, sender, receiver, paymentGas, paid,
        ⟨mid, resume, fits, within, path, running, sent, out⟩, -, -, state, succeeded, state', -⟩ :=
        withdraw_success calls action ran error
      obtain ⟨rfl, rfl⟩ := entered_of_noValue value entered
      -- The frames of the payment are frames of the run.
      have visits : ∀ evm, Hits (BurnStart.child sender (payment run.msg wad paymentGas receiver))
          evm → Hits (.call run.msg run.before run.sub
            (GasMeter.start run.msg.gas run.msg.reservoir)) evm := fun evm hits =>
        .call entered (.body selected
          ((hits_of_reaches path running).trans (.childRun running sent hits)))
      -- They are all deeper than the withdrawal, so none of them starts a call to WETH9.
      have none : ∀ evm, ¬(Hits (BurnStart.child sender (payment run.msg wad paymentGas receiver))
          evm ∧ IsStart evm) := by
        rintro evm ⟨hits, start⟩
        have deeper := depth_of_hits hits
        rw [startDepth_child, alone evm ⟨visits evm hits, start⟩] at deeper
        exact Nat.not_succ_le_self _ deeper
      have solvent := admissible.2.1
      unfold Solvent at solvent
      have debited : total users (debit run.msg.caller wad (storeOf run.before)) + wad.toNat =
          total users (storeOf run.before) := total_debit apart involves.1 covered
      have target : (payment run.msg wad paymentGas receiver).target ≠ Option.none := by
        simp [payment]
      have out := ran_of_certRunner out
      have reached : ReachesAll (Fine users (fun evm => Hits (BurnStart.child sender
          (payment run.msg wad paymentGas receiver)) evm ∧ IsStart evm) False)
          (BurnStart.child sender (payment run.msg wad paymentGas receiver)) := fun evm hits =>
        have known := fine evm (visits evm hits)
        { users := known.users
          code := known.code
          calls := fun start => ⟨hits, start⟩
          forces := calm evm (visits evm hits) }
      have flows := (every_message apart (payment run.msg wad paymentGas receiver)).1
        sender.state sender.substate.child
        (GasMeter.start (payment run.msg wad paymentGas receiver).gas
          (payment run.msg wad paymentGas receiver).reservoir) paid wad.toNat
        (by rw [BurnStart.child_eq_call target] at out; exact out)
        (payment_ready calls.2.precompiles admissible.2.2.1.sender (deployed_same state admissible.1)
          (by
            rw [totalBalance_eq] at solvent ⊢
            rw [etherHeld_same state, SetsStorage.store state]
            show total users (debit run.msg.caller wad (storeOf run.before)) + wad.toNat ≤ _
            omega))
        (by rw [BurnStart.child_eq_call target] at reached; exact reached)
      obtain ⟨-, flows⟩ := flows
      have flows := flows (.inr succeeded)
      have same := flows.ledger.untouched none
      have ether := flows.balanced id
      rw [same, etherHeld_same state] at ether
      rw [totalBalance_eq, totalBalance_eq, SetsStorage.store state', same,
        SetsStorage.store state, etherHeld_same state']
      exact ⟨debited, by omega⟩

/-- **I-2**, by function. -/
theorem i2_flow_by_function_holds : i2_flow_by_function := by
  intro users run ended admissible calls ends ok
  have small := etherHeld_lt ended.state
  have solvent := admissible.2.1
  unfold Solvent at solvent
  rw [totalBalance_eq] at solvent
  have moves : (∀ wad, decode run.msg.calldata ≠ .withdraw wad) →
      Allowed run.msg (storeOf run.before) (decode run.msg.calldata) ∧
      (totalBalance users ended.state : Int) = totalBalance users run.before +
        flow run.msg (decode run.msg.calldata) ∧
      etherHeld ended.state = etherHeld run.before + run.msg.value.toNat := by
    intro other
    obtain ⟨involves, allowed, store, ether⟩ := direct_success admissible calls ends ok other
    refine ⟨allowed, ?_, ether⟩
    rw [totalBalance_eq, totalBalance_eq, store]
    exact total_effect admissible.2.2.2.1 involves allowed (by omega)
  refine ⟨fun action => ?_, fun wad action alone calm =>
    withdraw_flow admissible calls ends ok action alone calm, fun noDeposit noWithdraw => ?_⟩
  · obtain ⟨-, sum, ether⟩ := moves (by rw [action]; nofun)
    rw [action] at sum
    simp only [flow] at sum
    exact ⟨by omega, ether⟩
  · obtain ⟨allowed, sum, ether⟩ := moves noWithdraw
    have value := allowed.value noDeposit
    have zero : flow run.msg (decode run.msg.calldata) = 0 := by
      cases action : decode run.msg.calldata with
      | deposit => exact (noDeposit action).elim
      | withdraw wad => exact (noWithdraw wad action).elim
      | _ => rfl
    rw [zero] at sum
    rw [value] at ether
    exact ⟨by omega, ether⟩

end

end Weth9Verify.Proofs.Exec
