import EthLib.Execution.Proofs.Evm.Call.Codes
import Weth9Verify.Proofs.Exec.Redeem
import Weth9Verify.Proofs.Exec.Visits

/-!
# The invariants of a run (`Weth9Verify.Proofs.Exec.Invariants`)

I-1, I-2, I-6 and T-6 for every admissible run. All follow from `every_message` and `every_visit`.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (Address U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State
open EthLib.Execution.Transactions (HasCodes)
open Weth9Verify.Evm
open Weth9Verify.Code.Weth9
open Weth9Verify.Spec.Weth9
open Weth9Verify.Spec.System

/-! ## From a launch to the inductions -/

section

variable {users : List Address} {run : Launch}

/-- In the run, a frame is about to run a SELFDESTRUCT with WETH9 as its beneficiary. It may still
fail or be rolled back (INACCURACY-14). -/
def Forced (run : Launch) : Prop := ∃ evm, run.Visits evm ∧ ForcesEther evm

theorem ready_of_admissible (admissible : Admissible users run) :
    Ready users run.msg run.before 0 := by
  obtain ⟨deployed, solvent, outside, -, -⟩ := admissible
  exact
    { deployed := deployed
      precompiles := outside.precompiles
      ordinary := fun here => ⟨outside.ordinary here, outside.sender⟩
      sender := .inl ⟨rfl, fun _ => outside.sender⟩
      solvent := solvent }

theorem fine_of_admissible (admissible : Admissible users run) :
    ReachesAll (Fine users run.EntersWeth (Forced run)) run.start := fun evm hits =>
  { users := admissible.2.2.2.2.users evm hits
    code := admissible.2.2.2.2.code evm hits
    calls := fun start => ⟨hits, start⟩
    forces := fun forces => ⟨evm, hits, forces⟩ }

/-- The end of a run has a certificate. -/
theorem ran_of_endsIn {ended : Frame} (ends : run.EndsIn ended) : Ran run.start ended := by
  unfold Launch.EndsIn at ends
  unfold Ran Launch.start
  cases target : run.msg.target with
  | some _ =>
    rw [target] at ends
    obtain ⟨within, ends⟩ := ends
    exact (processMessage_runBurns run.msg.gas).1 _ _ _ _ _ rfl _ ends
  | none =>
    rw [target] at ends
    obtain ⟨within, ends⟩ := ends
    exact (processMessage_runBurns run.msg.gas).2 _ _ _ _ _ rfl _ ends

/-- What an admissible run does to WETH9. -/
structure RunFlows (users : List Address) (run : Launch) (after : TransactionState) : Prop where
  /-- It keeps the code. -/
  deployed : Deployed after
  /-- It changes the ether and the ledger only as it may. -/
  flows : Flow users run.EntersWeth (Forced run) 0 run.before after

theorem run_flows {ended : Frame} (admissible : Admissible users run) (ends : run.EndsIn ended) :
    RunFlows users run ended.state := by
  have ran := ran_of_endsIn ends
  have ready := ready_of_admissible admissible
  have fine := fine_of_admissible admissible
  obtain ⟨calls, creations⟩ := every_message (E := run.EntersWeth) (X := Forced run)
    admissible.2.2.2.1 run.msg
  unfold Launch.start at ran fine
  cases target : run.msg.target with
  | some _ =>
    rw [target] at ran fine
    obtain ⟨deployed, flows⟩ := calls _ _ _ _ 0 ran ready fine
    exact ⟨deployed, flows (.inl rfl)⟩
  | none =>
    rw [target] at ran fine
    obtain ⟨deployed, flows⟩ :=
      creations _ _ _ _ target (admissible.2.2.1.creation target) ran ready fine
    exact ⟨deployed, flows⟩

theorem run_visits {evm : Frame} (admissible : Admissible users run) (visits : run.Visits evm) :
    Checked users evm := by
  have ready := ready_of_admissible admissible
  have fine := fine_of_admissible admissible
  obtain ⟨calls, creations⟩ := every_visit (E := run.EntersWeth) (X := Forced run)
    admissible.2.2.2.1 run.msg
  unfold Launch.Visits at visits
  unfold Launch.start at visits fine
  cases target : run.msg.target with
  | some _ =>
    rw [target] at visits fine
    exact calls _ _ _ _ 0 visits ready fine
  | none =>
    rw [target] at visits fine
    exact creations _ _ _ _ target visits ready fine

end

/-! ## I-1 to I-4 -/

/-- **I-1**, the step. -/
theorem i1_solvency_preserved_holds : i1_solvency_preserved := by
  intro users run ended admissible ends
  have h := run_flows admissible ends
  refine ⟨h.deployed, h.flows.solvent ?_⟩
  have := admissible.2.1
  unfold Solvent at this
  omega

/-- **I-1**, during a run. -/
theorem i1_solvency_during_run_holds : i1_solvency_during_run := fun _ _ _ admissible =>
  ⟨fun visits => (run_visits admissible visits).elsewhere,
    fun enters => (run_visits admissible enters.1).start enters.2⟩

/-- **I-2**, for any run. -/
theorem i2_exact_flow_holds : i2_exact_flow := by
  intro users run ended admissible ends
  have h := (run_flows admissible ends).flows
  have rises := h.rises
  have balanced := h.balanced
  simp only [totalBalance_eq]
  refine ⟨by omega, fun calm => ?_⟩
  have := balanced fun ⟨evm, visits, forces⟩ => calm evm visits forces
  omega

/-- **I-3** and **I-4**, no storage collision. -/
theorem i3_storage_confined_holds : i3_storage_confined :=
  fun _ _ _ admissible ends => (run_flows admissible ends).flows.ledger.confined

/-! ## I-6 -/

/-- **I-6**. No addition to a balance wraps. -/
theorem i6_no_overflow_holds : i6_no_overflow := by
  intro users run evm admissible enters
  have apart := admissible.2.2.2.1
  obtain ⟨caller, others⟩ := admissible.2.2.2.2.users evm enters.1 enters.2.1
  have solvent := (run_visits admissible enters.1).start enters.2
  rw [totalBalance_eq] at solvent
  have small := etherHeld_lt evm.state
  refine ⟨fun _ => ?_, fun src dst wad action free => ?_, fun dst wad action covered => ?_⟩
  · have := balance_le_total caller (storeOf evm.state)
    omega
  · have hs := others src (by simp [action, affected])
    have hd := others dst (by simp [action, affected])
    have covered : wad ≤ spendAllowance evm.message.caller src wad (storeOf evm.state)
        (balanceSlot src) := by
      rw [spend_balance apart hs caller hs]
      exact BitVec.not_lt.mp fun low => free (.inl low)
    have := room_after_debit apart hs hd covered
    rw [total_spend apart hs caller] at this
    omega
  · have hd := others dst (by simp [action, affected])
    have := room_after_debit apart caller hd covered
    omega

/-! ## I-7 -/

theorem hasCodes_of_endsIn {run : Launch} {ended : Frame} (ends : run.EndsIn ended)
    (codes : HasCodes run.before) : HasCodes ended.state := by
  unfold Launch.EndsIn at ends
  split at ends <;> obtain ⟨_, ends⟩ := ends
  · exact hasCodes_processMessage ends codes
  · exact hasCodes_processCreateMessage ends codes

end Weth9Verify.Proofs.Exec
