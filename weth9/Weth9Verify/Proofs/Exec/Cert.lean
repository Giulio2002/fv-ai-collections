import EthLib.Execution.Proofs.Evm.Call.BurnRun
import EthLib.Execution.Proofs.Evm.Logic.Message
import Weth9Verify.Spec.System

/-!
# From certificates of runs to runs (`Weth9Verify.Proofs.Exec.Cert`)

EthLib describes the run of a message by a certificate (`RunBurns`), and the frames in it by
`RunReaches`. The theorems about the code of WETH9 are about the loop `runFrame` with any runner of
messages. `certRunner` joins the two: it gives each message the end that its certificate names.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open Weth9Verify.Evm
open Weth9Verify.Spec.Weth9
open Weth9Verify.Spec.System

/-- The start of a run. -/
abbrev Start := BurnStart TARGET_FORK Nat

/-- The run from `start` ends in `ended`. -/
def Ran (start : Start) (ended : Frame) : Prop := ∃ log, RunBurns TARGET_FORK Nat start ended log

/-- The run from `start` goes through `evm`. -/
abbrev Hits (start : Start) (evm : Frame) : Prop := RunReaches TARGET_FORK Nat start evm

theorem Ran.unique {start : Start} {a b : Frame} (ha : Ran start a) (hb : Ran start b) : a = b :=
  hb.choose_spec.ended_eq ha.choose_spec

/-- The gas at the start of a run. -/
def startGas : Start → Nat
  | .frame evm | .body evm => evm.gas
  | .call _ _ _ meter | .create _ _ _ meter => meter

theorem startGas_child (caller : Frame) (message : Msg) :
    startGas (BurnStart.child caller message) = message.gas := by
  unfold BurnStart.child
  split <;> rfl

/-- No run ends with more gas than it had. -/
theorem cert_gas {start : Start} {ended : Frame} {log : BurnLog}
    (h : RunBurns TARGET_FORK Nat start ended log) : ended.gas ≤ startGas start := by
  induction h with
  | stopped => exact Nat.le_refl _
  | halt | failedResume =>
    exact Nat.le_trans (Nat.le_of_eq (gasHeld_exceptionalHalt (Meter := Nat) _ _)) (Nat.zero_le _)
  | next running h _ ih =>
    exact Nat.le_trans ih (gasHeld_le_of_measure_lt (step_decreases TARGET_FORK running h))
  | @child evm caller child after ended message resume _ _ running h _ resumed _ used ih =>
    rw [startGas_child] at used
    exact Nat.le_trans ih (gasHeld_le_of_measure_lt
      ((step_decreases TARGET_FORK running h).2 child after used resumed))
  | bodyFrame _ _ ih => exact ih
  | skipPrecompile => exact Nat.le_refl _
  | precompile _ _ h => exact gasHeld_runPrecompile_le (Meter := Nat) h
  | call _ _ _ ih => exact Nat.le_trans (gasHeld_rollbackOnError_le (Meter := Nat)) ih
  | createRollback _ _ h _ _ ih => exact Nat.le_trans (gasHeld_depositCode_le (Meter := Nat) h) ih
  | createKeep _ _ h _ ih => exact Nat.le_trans (gasHeld_depositCode_le (Meter := Nat) h) ih

/-! ## The runner -/

open Classical in
/-- The runner that ends each message as its certificate says. Without a certificate it fails. -/
noncomputable def certRunner (bound : Nat) : MessageRunner TARGET_FORK Nat bound :=
  fun caller message _ =>
    if h : ∃ child, Ran (BurnStart.child caller message) child ∧
        GasMeter.gasHeld child.gas ≤ message.gas then
      .ok ⟨h.choose, h.choose_spec.2⟩
    else .error .outOfGas

variable {bound : Nat}

/-- The runner gives the end that a certificate names. -/
theorem certRunner_eq {caller child : Frame} {message : Msg}
    (ran : Ran (BurnStart.child caller message) child) (lt : message.gas < bound) :
    ∃ used, certRunner bound caller message lt = .ok ⟨child, used⟩ := by
  obtain ⟨log, cert⟩ := ran
  have used : GasMeter.gasHeld child.gas ≤ message.gas := by
    have := cert_gas cert
    rwa [startGas_child] at this
  have ex : ∃ child, Ran (BurnStart.child caller message) child ∧
      GasMeter.gasHeld child.gas ≤ message.gas := ⟨child, ⟨log, cert⟩, used⟩
  refine ⟨used, ?_⟩
  unfold certRunner
  rw [dite_eq_left ex]
  have same : ex.choose = child := Ran.unique ex.choose_spec.1 ⟨log, cert⟩
  exact congrArg Except.ok (Subtype.ext same)

/-- Each end that the runner gives has a certificate. -/
theorem ran_of_certRunner {caller child : Frame} {message : Msg} {lt : message.gas < bound} {used}
    (ran : certRunner bound caller message lt = .ok ⟨child, used⟩) :
    Ran (BurnStart.child caller message) child := by
  unfold certRunner at ran
  split at ran
  · rename_i h
    cases ran
    exact h.choose_spec.1
  · cases ran

/-- The run of a frame that a certificate describes, as the loop with this runner. -/
theorem run_of_cert {start : Start} {ended : Frame} {log : BurnLog}
    (h : RunBurns TARGET_FORK Nat start ended log) : ∀ evm, start = .frame evm →
    ∀ within : GasMeter.gasHeld evm.gas ≤ bound,
      runFrame (step TARGET_FORK) (step_decreases TARGET_FORK) bound (certRunner bound) evm within =
        .ok ended := by
  induction h with
  | stopped evm stopped =>
    intro e he within
    cases he
    exact runFrame_of_running_eq_false stopped
  | halt running h halts =>
    intro e he within
    cases he
    exact runFrame_of_step_eq_error running h halts
  | next running h _ ih =>
    intro e he within
    cases he
    rw [runFrame_of_step_eq_next running h]
    exact ih _ rfl _
  | child running h run resumed _ _ ih =>
    intro e he within
    cases he
    have lt := Nat.lt_of_lt_of_le (step_decreases TARGET_FORK running h).1 within
    obtain ⟨used, ran⟩ := certRunner_eq ⟨_, run⟩ lt
    rw [runFrame_of_step_eq_child running h lt ran resumed]
    exact ih _ rfl _
  | failedResume running h run failed halts =>
    intro e he within
    cases he
    have lt := Nat.lt_of_lt_of_le (step_decreases TARGET_FORK running h).1 within
    obtain ⟨used, ran⟩ := certRunner_eq ⟨_, run⟩ lt
    exact runFrame_of_step_eq_child_error running h lt ran failed halts
  | _ => intro _ he; cases he

/-- A frame in the run of `evm` is reached by the loop, or in the run of a message that the loop
sends. -/
theorem split_hits {start : Start} {reached : Frame} (h : Hits start reached) :
    ∀ evm, start = .frame evm → GasMeter.gasHeld evm.gas ≤ bound →
      Reaches (StepBy TARGET_FORK bound (certRunner bound)) evm reached ∨
      ∃ mid sender sent resume,
        Reaches (StepBy TARGET_FORK bound (certRunner bound)) evm mid ∧ mid.running = true ∧
        step TARGET_FORK mid = .ok (.child sender sent resume) ∧
        Hits (BurnStart.child sender sent) reached := by
  induction h with
  | here evm => intro e he _; cases he; exact .inl (.refl _)
  | next running h _ ih =>
    intro e he within
    cases he
    have first := StepBy.step (bound := bound) (runChild := certRunner bound) (.next running h)
    rcases ih _ rfl (Nat.le_trans (gasHeld_le_of_measure_lt (step_decreases TARGET_FORK running h))
      within) with path | ⟨mid, sender, sent, resume, path, rest⟩
    · exact .inl (.step first path)
    · exact .inr ⟨mid, sender, sent, resume, .step first path, rest⟩
  | childRun running h run _ =>
    intro e he _
    cases he
    exact .inr ⟨_, _, _, _, .refl _, running, h, run⟩
  | @childTail evm caller child after _ _ _ _ running h run resumed _ ih =>
    intro e he within
    cases he
    have lt := Nat.lt_of_lt_of_le (step_decreases TARGET_FORK running h).1 within
    obtain ⟨used, ran⟩ := certRunner_eq ⟨_, run⟩ lt
    have first := StepBy.child (bound := bound) (runChild := certRunner bound) running h lt ran
      resumed
    rcases ih _ rfl (Nat.le_trans (gasHeld_le_of_measure_lt
      ((step_decreases TARGET_FORK running h).2 child after used resumed)) within) with
      path | ⟨mid, sender, sent, resume, path, rest⟩
    · exact .inl (.step first path)
    · exact .inr ⟨mid, sender, sent, resume, .step first path, rest⟩
  | _ => intro _ he; cases he

/-- A running frame that the loop reaches is a frame of the run. -/
theorem hits_of_reaches {evm mid : Frame}
    (path : Reaches (StepBy TARGET_FORK bound (certRunner bound)) evm mid)
    (running : mid.running = true) : Hits (.frame evm) mid := by
  induction path with
  | refl => exact .here _
  | step first rest ih =>
    have halted : ∀ {evm e stop}, Reaches (StepBy TARGET_FORK bound (certRunner bound))
        (exceptionalHalt evm e) stop → stop.running = true → False := by
      intro evm e stop rest running
      rw [rest.eq_of_stopped (fun s => s.running) rfl] at running
      cases running
    cases first with
    | step first =>
      cases first with
      | next running' h => exact .next running' h (ih running)
      | halt => exact (halted rest running).elim
    | child running' h lt ran resumed =>
      obtain ⟨log, cert⟩ := ran_of_certRunner ran
      exact .childTail running' h cert resumed (ih running)
    | childHalt => exact (halted rest running).elim

end Weth9Verify.Proofs.Exec
