import Weth9Verify.Proofs.Exec.Witness

/-!
# The premise about the callee can hold (`Weth9Verify.Proofs.Exec.Callee`)

`i5_solvent_with_any_callee` assumes `KeepsSolvency`: whoever is paid by a withdrawal keeps WETH9 solvent.
In every admissible run that starts with a call to WETH9, the real callee does. And one concrete withdrawal
meets all premises of that theorem at once.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (Address U256)
open EthLib.Execution.Evm EthLib.Execution.Evm.Logic EthLib.Execution.State
open Weth9Verify.Evm Weth9Verify.Spec.Weth9 Weth9Verify.Spec.System

/-- In an admissible run that starts with a call to WETH9, the callee of the payment meets `KeepsSolvency`.
`certRunner` gives each message the end that EthLib's EVM gives it. -/
theorem real_callees_keep_solvency {users : List Address} {run : Launch} (admissible : Admissible users run)
    (calls : CallsWeth run.msg) {entry : TransactionState} {entrySub : Substate}
    (entered : Entered TARGET_FORK run.msg run.before run.sub entry entrySub) {meter : Nat}
    (gas : GasMeter.start run.msg.gas run.msg.reservoir = meter) (sender : Frame) (sent : Msg) (paid : Frame)
    (out : CallsOut (certRunner meter) (startFrame run.msg entry entrySub meter) sender sent paid) :
    KeepsSolvency users sender sent paid := by
  subst gas
  obtain ⟨evm, resume, fits, within, path, running, sends, ran⟩ := out
  intro succeeded room
  obtain ⟨wad, paymentGas, receiver, -, -, -, -, -, rfl, state⟩ :=
    i5_debits_before_paying_holds _ _ _ _ _ _ _ _ _ _ calls path running sends
  have deployed := ((ready_of_admissible admissible).entered entered).1
  have ran := ran_of_certRunner ran
  have reached : ReachesAll (Fine users run.EntersWeth (Forced run))
      (BurnStart.child sender (payment run.msg wad paymentGas receiver)) := by
    intro r hr
    have fine := fine_of_admissible admissible
    rw [start_of_calls calls] at fine
    exact fine r (.call entered (.body (noPrecompile calls.2)
      ((hits_of_reaches path running).trans (.childRun running sends hr))))
  rw [BurnStart.child_eq_call (by simp [payment])] at ran reached
  obtain ⟨-, flows⟩ := (every_message admissible.2.2.2.1 (payment run.msg wad paymentGas receiver)).1
    _ _ _ _ _ ran (payment_ready calls.2.precompiles admissible.2.2.1.sender
      (deployed_same state deployed) room) reached
  exact (flows (.inr succeeded)).solvent (by exact_mod_cast room)

/-- All premises of `i5_solvent_with_any_callee` hold at once, in a withdrawal that pays more than zero wei
and whose callee succeeds. -/
theorem i5_premises_have_a_witness_holds : ∃ (users : List Address) (bound : Nat)
    (runChild : MessageRunner TARGET_FORK Nat bound) (msg : Msg) (entry : TransactionState)
    (sub : Substate) (gas : Nat) (ended : Frame),
    SlotsApart users ∧ CallsWeth msg ∧ Involves users msg ∧
      totalBalance users entry + msg.value.toNat ≤ etherHeld entry ∧
      (∀ sender sent paid, CallsOut runChild (startFrame msg entry sub gas) sender sent paid →
        KeepsSolvency users sender sent paid) ∧
      RunsWith runChild (startFrame msg entry sub gas) ended ∧ ended.error = none ∧
      ∃ sender sent paid, CallsOut runChild (startFrame msg entry sub gas) sender sent paid ∧
        paid.error = none ∧ 0 < sent.value := by
  obtain ⟨users, run, wad, ended, admissible, -, -, -, -, -, redeems, -, some, -, ends, -, ok⟩ :=
    NonVacuousWitnesses_holds.1
  have calls := redeems.call
  obtain ⟨log, burns⟩ := ran_of_endsIn ends
  rw [start_of_calls calls] at burns
  cases burns with
  | @call _ _ entry _ entrySub _ last _ entered burns block =>
    have ok : last.error = none := by
      rcases rollbackOnError_cases run.before last with ⟨-, eq⟩ | ⟨none, -⟩
      · rw [eq] at ok; exact ok
      · simpa using none
    have loop : ∃ log, RunBurns TARGET_FORK Nat (.frame (startFrame run.msg entry entrySub
        (GasMeter.start run.msg.gas run.msg.reservoir))) last log := by
      cases burns with
      | bodyFrame _ burns => exact ⟨_, burns⟩
      | skipPrecompile _ _ selected _ | precompile selected _ _ =>
        exact absurd (selected.symm.trans (noPrecompile calls.2)) (by simp)
    have loop := run_of_cert loop.choose_spec _ rfl (Nat.le_refl _)
    obtain ⟨-, -, sender, receiver, gas, paid, out, -, -, -, succeeded, -⟩ :=
      withdraw_success calls redeems.action loop ok
    have ready := ready_of_admissible admissible
    obtain ⟨-, store, ether⟩ := ready.entered entered
    have solvent := ready.solvent
    refine ⟨users, _, certRunner _, run.msg, entry, entrySub, _, last, admissible.2.2.2.1, calls,
      involves_of_calls admissible calls entered, ?_,
      fun _ _ _ => real_callees_keep_solvency admissible calls entered rfl _ _ _, ⟨_, loop⟩, ok,
      sender, _, paid, out, succeeded, some⟩
    rw [totalBalance_eq] at solvent ⊢
    unfold arriving at ether
    rw [ite_eq_left calls.2.currentTarget] at ether
    rw [store]
    omega

end Weth9Verify.Proofs.Exec
