import EthLib.Execution.Proofs.Evm.Call.BurnRun
import EthLib.Execution.Proofs.Evm.Logic.Callee
import EthLib.Execution.Proofs.Evm.Logic.Precompile
import AaveV3EthereumVerify.Spec.Run

/-!
# A certificate of a run is the run of the interpreter (`AaveV3EthereumVerify.Proofs.Both.Certificate`)

`RunReaches` speaks about the nested calls of a run by certificates (`RunBurns`), and the statements about one call by
the interpreter itself. EthLib shows that a run has a certificate. Here is the other direction.
-/

namespace AaveV3EthereumVerify.Proofs.Both

open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open AaveV3EthereumVerify.Spec

/-- The loop of the interpreter takes the frame `evm` to `ended`, whatever the bound on the gas. -/
def FrameRan (evm ended : Frame) : Prop :=
  ∀ bound within, runFrame (step Spec.F) (step_decreases Spec.F) bound (processRunner Spec.F bound) evm within = .ok ended

/-- The interpreter ends the run from `start` as `ended`. -/
def Ran : BurnStart Spec.F Nat → Frame → Prop
  | .frame evm, ended => FrameRan evm ended
  | .body evm, ended =>
    match precompileAddress Spec.F evm.message with
    | none => FrameRan evm ended
    | some address => precompileEnd Spec.F address evm = ended
  | .call message state substate meter, ended =>
    ∀ held, ∃ within, processMessage Spec.F message state substate meter held = .ok ⟨ended, within⟩
  | .create message state substate meter, ended =>
    ∀ held, ∃ within, processCreateMessage Spec.F message state substate meter held = .ok ⟨ended, within⟩

/-- The runner of the messages gives what a message ends as. -/
theorem runner_of_ran {caller child : Frame} {message : Msg} (h : Ran (.child caller message) child) {bound : Nat}
    (lt : message.gas < bound) :
    ∃ within, processRunner Spec.F bound caller message lt = .ok ⟨child, within⟩ := by
  unfold BurnStart.child at h
  unfold processRunner
  split at h <;> rename_i target <;> simp only [target] <;> exact h _

/-- A certificate of a run is the run of the interpreter. -/
theorem ran_of_burns {start : BurnStart Spec.F Nat} {ended : Frame} {log : BurnLog}
    (h : RunBurns Spec.F Nat start ended log) : Ran start ended := by
  induction h with
  | stopped evm stopped => exact fun _ _ => runFrame_of_running_eq_false stopped
  | halt running failed notAborts => exact fun _ _ => runFrame_of_step_eq_error running failed notAborts
  | next running stepped _ ih =>
    intro bound within
    rw [runFrame_of_step_eq_next running stepped]
    exact ih _ _
  | child running sent _ resumed _ ihRun ihTail =>
    intro bound within
    have lt := Nat.lt_of_lt_of_le (step_decreases Spec.F running sent).1 within
    obtain ⟨used, ran⟩ := runner_of_ran ihRun lt
    rw [runFrame_of_step_eq_child running sent lt ran resumed]
    exact ihTail _ _
  | failedResume running sent _ resumed notAborts ihRun =>
    intro bound within
    have lt := Nat.lt_of_lt_of_le (step_decreases Spec.F running sent).1 within
    obtain ⟨used, ran⟩ := runner_of_ran ihRun lt
    exact runFrame_of_step_eq_child_error running sent lt ran resumed notAborts
  | bodyFrame selected _ ih =>
    show match precompileAddress Spec.F _ with | none => _ | some _ => _
    rw [selected]
    exact ih
  | skipPrecompile evm address selected skipped =>
    show match precompileAddress Spec.F evm.message with | none => _ | some _ => _
    rw [selected]
    show precompileEnd Spec.F address evm = _
    unfold precompileEnd
    rcases skipped with h | h
    · rw [h]; rfl
    · rw [h]; split <;> rfl
  | precompile selected enabled ran =>
    show match precompileAddress Spec.F _ with | none => _ | some _ => _
    rw [selected]
    show precompileEnd Spec.F _ _ = _
    unfold precompileEnd
    rw [enabled, ran]; rfl
  | @call message state entry substate entrySubstate meter ended log entered _ _ ih =>
    intro held
    have key : (processMessage Spec.F message state substate meter held).map Subtype.val = .ok (rollbackOnError state ended) := by
      cases selected : precompileAddress Spec.F message with
      | some address =>
        rw [processMessage_map_val_precompile entered selected]
        simp only [Ran, startFrame, selected] at ih
        rw [← ih]; rfl
      | none =>
        simp only [Ran, startFrame, selected] at ih
        rcases entered with ⟨still, rfl, rfl⟩ | ⟨transfers, moved, rfl⟩
        · exact processMessage_map_val still selected (ih _ held)
        · exact processMessage_map_val_value transfers moved selected (ih _ held)
    cases h : processMessage Spec.F message state substate meter held with
    | error e => rw [h] at key; cases key
    | ok last =>
      rw [h] at key
      obtain ⟨last, within⟩ := last
      cases key
      exact ⟨within, rfl⟩
  | createRollback preparation _ deposit _ _ ih | createKeep preparation _ deposit _ ih =>
    intro held
    obtain ⟨within, ran⟩ := ih held
    rw [processCreateMessage_unfold, preparation]
    simp only [bind, Except.bind, ran]
    split
    · rename_i h; rw [deposit] at h; cases h
    · rename_i h; rw [deposit] at h; cases h
      exact ⟨Nat.le_trans (gasHeld_depositCode_le deposit) within, rfl⟩

end AaveV3EthereumVerify.Proofs.Both
