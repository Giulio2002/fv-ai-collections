import EthLib.Execution.Proofs.Evm.Call.Halts
import Weth9Verify.Proofs.Exec.Runs

/-!
# Only a halt gives an output (`Weth9Verify.Proofs.Exec.Output`)

A frame that still runs has the output it started with, for any code. EthLib proves the same for the
error of a frame (`resultKept_step`), and these proofs follow that one.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (Address U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State
open Weth9Verify.Evm
open Weth9Verify.Spec.Weth9

/-- The second frame has the output of the first, or it has stopped. -/
def OutKept (a b : Frame) : Prop := b.output = a.output ∨ b.running = false

/-- The frame after a step, or after the message that it sends, keeps the output unless it stops. -/
def ResultKept (evm : Frame) : StepResult TARGET_FORK Nat → Prop
  | .next after => OutKept evm after
  | .child _ _ resume => ∀ child after, resume child = .ok after → OutKept evm after

theorem ResultKept.of_output {a b : Frame} {r : StepResult TARGET_FORK Nat}
    (same : b.output = a.output) (h : ResultKept b r) : ResultKept a r := by
  cases r with
  | next after => exact h.imp_left (·.trans same)
  | child _ _ resume => exact fun child after ran => (h child after ran).imp_left (·.trans same)

theorem output_popTopics {evm : Frame} {n : Nat} {r : List EthLib.Base.Hash32 × Frame}
    (h : popTopics evm n = .ok r) : r.2.output = evm.output := by
  induction n generalizing evm r with
  | zero => cases h; rfl
  | succ k ih =>
    simp only [popTopics, popWord, bind_assoc, pure_bind] at h
    obtain ⟨_, _, h⟩ := EthLib.Base.bind_ok_iff.mp h
    obtain ⟨_, h1, h⟩ := EthLib.Base.bind_ok_iff.mp h
    cases h
    have := ih h1
    exact this

set_option hygiene false in
/-- Unfold an instruction into its parts, split it, and relate each frame that it gives. -/
local macro "kept_tac" : tactic => `(tactic| (
  simp only [binaryOp, unaryOp, ternaryOp, expStep, keccak256Step, popStep, pushN, dupN, swapN,
    dupnStep, swapnStep, exchangeStep, popWord, pushWord, chargeGas, chargeStateGas,
    refillStateGas, chargeGasAndMemory, readNumber, readFrame, advance, recordAccountRead,
    recordStorageRead, stopStep, jumpStep, jumpiStep, jumpdestStep, mloadStep, mstoreStep,
    mstore8Step, mcopyStep, calldataloadStep, copyToMemory, returndatacopyStep, haltWithOutput,
    returnStep, revertStep, blockhashStep, blobhashStep, balanceStep, extcodesizeStep,
    extcodecopyStep, extcodehashStep, accessAddress, accessStorageKey,
    TransactionState.getAccountCode, sloadStep, sstoreStep, tloadStep, tstoreStep, logStep,
    selfdestructStep, finishSelfdestruct, checkGas, bind_assoc, pure_bind] at h
  repeat' (first
    | (obtain ⟨_, _, h⟩ := EthLib.Base.bind_ok_iff.mp h)
    | (rcases keepReads_eq_ok_halt h with h | ⟨_, hrest, _, rfl⟩)
    | split at h)
  all_goals first
    | (cases h; done)
    | (cases h; exact .inl rfl)
    | (cases h; exact .inr rfl)
    | exact .inr rfl))

set_option hygiene false in
/-- Pick the instruction of an opcode from a table, for each opcode. -/
local macro "pick_tac " table:ident : tactic => `(tactic| (
  cases op <;> simp only [$table:ident, reduceCtorEq] at hf
  all_goals (try split at hf) <;> cases hf))

section

variable {op : Op} {f : Frame → Except EvmError Frame} {evm after : Frame}

theorem kept_stackOnly (hf : stackOnlyStep TARGET_FORK op = some f) (h : f evm = .ok after) :
    OutKept evm after := by
  pick_tac stackOnlyStep
  all_goals kept_tac

theorem kept_controlFlow (hf : controlFlowStep op = some f) (h : f evm = .ok after) :
    OutKept evm after := by
  pick_tac controlFlowStep
  all_goals kept_tac

theorem kept_memoryData (hf : memoryDataStep op = some f) (h : f evm = .ok after) :
    OutKept evm after := by
  pick_tac memoryDataStep
  all_goals kept_tac

theorem kept_returnOp (hf : returnOpStep TARGET_FORK op = some f) (h : f evm = .ok after) :
    OutKept evm after := by
  pick_tac returnOpStep
  all_goals kept_tac

theorem kept_environment (hf : environmentStep TARGET_FORK op = some f) (h : f evm = .ok after) :
    OutKept evm after := by
  pick_tac environmentStep
  all_goals kept_tac

theorem kept_account (hf : accountStep TARGET_FORK op = some f) (h : f evm = .ok after) :
    OutKept evm after := by
  pick_tac accountStep
  all_goals kept_tac

theorem kept_storage (hf : storageStep op = some f) (h : f evm = .ok after) :
    OutKept evm after := by
  pick_tac storageStep
  all_goals kept_tac

theorem kept_transient (hf : transientStorageStep TARGET_FORK op = some f)
    (h : f evm = .ok after) : OutKept evm after := by
  pick_tac transientStorageStep
  all_goals kept_tac

theorem kept_log (hf : logOpStep op = some f) (h : f evm = .ok after) : OutKept evm after := by
  pick_tac logOpStep
  simp only [logStep, popWord, chargeGasAndMemory, chargeGas, advance, bind_assoc, pure_bind] at h
  obtain ⟨_, -, h⟩ := EthLib.Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := EthLib.Base.bind_ok_iff.mp h
  obtain ⟨_, hp, h⟩ := EthLib.Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := EthLib.Base.bind_ok_iff.mp h
  split at h
  · cases h
  · cases h
    have := output_popTopics hp
    exact .inl this

theorem kept_selfdestruct (hf : selfdestructOpStep TARGET_FORK op = some f)
    (h : f evm = .ok after) : OutKept evm after := by
  pick_tac selfdestructOpStep
  kept_tac

theorem kept_instruction (hf : instruction TARGET_FORK op = some f) (h : f evm = .ok after) :
    OutKept evm after := by
  apply instruction_cases hf <;> intro hf
  · exact kept_stackOnly hf h
  · exact kept_controlFlow hf h
  · exact kept_memoryData hf h
  · exact kept_returnOp hf h
  · exact kept_environment hf h
  · exact kept_account hf h
  · exact kept_storage hf h
  · exact kept_transient hf h
  · exact kept_log hf h
  · exact kept_selfdestruct hf h

end

/-! ## Calls and creations -/

set_option hygiene false in
/-- Unfold the end of a call or a creation, split it, and relate each result and resume. -/
local macro "kept_msg_tac" : tactic => `(tactic| (
  simp only [pushWord, chargeGas, chargeStateGas, refillStateGas, advance, recordAccountRead,
    accessAddress, genericCall, skipCall, bind_assoc, pure_bind, map_bind, map_pure] at h
  repeat' (first
    | (obtain ⟨_, _, h⟩ := EthLib.Base.bind_ok_iff.mp h)
    | (obtain ⟨_, _, h⟩ := EthLib.Base.map_ok_iff.mp h)
    | (rcases keepReads_eq_ok_halt h with h | ⟨_, hrest, _, rfl⟩)
    | split at h)
  all_goals first
    | (cases h; done)
    | (cases h; exact .inl rfl)
    | exact .inr rfl
    | (cases h; intro child after h
       simp only [resumeCall, resumeCreate, incorporateChild, pushWord, refillStateGas, advance,
         bind_assoc, pure_bind] at h
       repeat' (first | (obtain ⟨_, _, h⟩ := EthLib.Base.bind_ok_iff.mp h) | split at h)
       all_goals first | (cases h; done) | (cases h; exact .inl rfl))))

theorem output_popWord {evm after : Frame} {x : U256} (h : popWord evm = .ok (x, after)) :
    after.output = evm.output := by
  obtain ⟨_, -, h⟩ := EthLib.Base.bind_ok_iff.mp h
  cases h
  rfl

theorem output_accessDelegation {evm : Frame} {address : Address} {known : Nat}
    {r : Callee × Frame} (h : accessDelegation evm address known = .ok r) :
    r.2.output = evm.output := by
  obtain ⟨_, _⟩ := r
  rcases accessDelegation_steps h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rfl
  · unfold recordAccountRead accessAddress
    split <;> rfl

theorem output_payCall {kind : CallKind} {call : CallOperands} {m x n : Nat} {evm : Frame}
    {r : Nat × Frame} (h : payCall kind call m x n evm = .ok r) : r.2.output = evm.output := by
  simp only [payCall_eq, chargeGas, chargeStateGas, bind_assoc, pure_bind] at h
  repeat' obtain ⟨_, _, h⟩ := EthLib.Base.bind_ok_iff.mp h
  cases h
  rfl

theorem kept_finishCall {kind : CallKind} {call : CallOperands} {callee : Callee} {s n e : Nat}
    {evm : Frame} {result : StepResult TARGET_FORK Nat}
    (h : finishCall kind call callee s n e evm = .ok result) : ResultKept evm result := by
  simp only [finishCall, finishCallUsing] at h
  kept_msg_tac

theorem kept_callStep {kind : CallKind} {evm : Frame} {result : StepResult TARGET_FORK Nat}
    (h : callStep kind evm = .ok result) : ResultKept evm result := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := EthLib.Base.bind_ok_iff.mp h
  have same1 : e1.output = evm.output := by rw [popCallOperands_eq_ok h1]
  dsimp only at h
  split at h
  · obtain ⟨_, h, -⟩ := EthLib.Base.bind_ok_iff.mp h
    cases h
  have same2 : (accessAddress e1 call.address).2.output = e1.output := by
    unfold accessAddress
    split <;> rfl
  obtain ⟨_, -, h⟩ := EthLib.Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok_halt h with h | ⟨_, -, -, rfl⟩
  · obtain ⟨p3, h3, h⟩ := EthLib.Base.bind_ok_iff.mp h
    rcases keepReads_eq_ok_halt h with h | ⟨_, -, -, rfl⟩
    · obtain ⟨p4, h4, h⟩ := EthLib.Base.bind_ok_iff.mp h
      exact (kept_finishCall h).of_output ((output_payCall h4).trans
        ((output_accessDelegation h3).trans (same2.trans same1)))
    · exact .inr rfl
  · exact .inr rfl

theorem kept_launchCreate {evm : Frame} {value : U256} {initCode : ByteArray}
    {scheme : CreateScheme} {result : StepResult TARGET_FORK Nat}
    (h : launchCreate evm value initCode scheme = .ok result) : ResultKept evm result := by
  simp only [launchCreate, launchCreateUsing] at h
  kept_msg_tac

theorem kept_createStep {kind : CreateKind} {evm : Frame} {result : StepResult TARGET_FORK Nat}
    (h : createStep kind evm = .ok result) : ResultKept evm result := by
  obtain ⟨_, _, _, _, e1, e2, e3, e4, paid, _, h1, h2, h3, h4, h5, h⟩ := createStepUsing_steps h
  have same4 : e4.output = e3.output := by
    unfold CreateKind.popScheme at h4
    cases kind
    · cases h4
      rfl
    · obtain ⟨⟨_, _⟩, h4', h4⟩ := EthLib.Base.bind_ok_iff.mp h4
      cases h4
      exact output_popWord h4'
  have same5 : paid.output = e4.output := by
    obtain ⟨_, -, rfl⟩ := chargeGasAndMemory_eq_ok_iff.mp h5
    rfl
  exact (kept_launchCreate (genericCreateUsing_eq_ok h).2.2).of_output (same5.trans (same4.trans
    ((output_popWord h3).trans ((output_popWord h2).trans (output_popWord h1)))))

theorem step_kept {evm : Frame} {result : StepResult TARGET_FORK Nat}
    (h : step TARGET_FORK evm = .ok result) : ResultKept evm result := by
  rcases step_eq_ok_iff.mp h with ⟨-, rfl⟩ | ⟨_, _, _, ⟨_, _, hrun, hr, rfl⟩ | ⟨_, -, hrun, h⟩⟩
  · exact .inr rfl
  · exact kept_instruction hrun hr
  · rcases messageInstruction_eq_some hrun with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact kept_callStep h
    · exact kept_createStep h

/-! ## Runs -/

section

variable {bound : Nat} {start reached : Frame}

/-- The frames of a run have the output of its start as long as they run. -/
theorem output_of_reaches {runChild : MessageRunner TARGET_FORK Nat bound}
    (path : Reaches (StepBy TARGET_FORK bound runChild) start reached) :
    reached.output = start.output ∨ reached.running = false := by
  refine path.invariant (R := fun evm => evm.output = start.output ∨ evm.running = false)
    (fun {a b} h same => ?_) (.inl rfl)
  have goes : a.running = true → a.output = start.output := fun running =>
    same.resolve_right fun stopped => by rw [running] at stopped; cases stopped
  cases h with
  | step h =>
    cases h with
    | next running h => exact (step_kept h : OutKept _ _).imp_left (·.trans (goes running))
    | halt => exact .inr rfl
  | child running h lt ran resumed =>
    exact (step_kept h _ _ resumed).imp_left (·.trans (goes running))
  | childHalt => exact .inr rfl

/-- A frame that the loop reaches and that has stopped is the end of the run. -/
theorem ran_of_reaches (path : Reaches (StepBy TARGET_FORK bound (certRunner bound)) start reached)
    (stopped : reached.running = false) : Ran (.frame start) reached := by
  have halted : ∀ {evm e stop}, Reaches (StepBy TARGET_FORK bound (certRunner bound))
      (exceptionalHalt evm e) stop → stop = exceptionalHalt evm e := fun rest =>
    rest.eq_of_stopped (fun s => s.running) rfl
  induction path with
  | refl => exact ⟨_, .stopped _ stopped⟩
  | step first rest ih =>
    cases first with
    | step first =>
      cases first with
      | next running h =>
        obtain ⟨_, cert⟩ := ih stopped
        exact ⟨_, .next running h cert⟩
      | halt running h halts =>
        obtain rfl := halted rest
        exact ⟨_, .halt running h halts⟩
    | child running h lt ran resumed =>
      obtain ⟨_, cert⟩ := ih stopped
      obtain ⟨_, child⟩ := ran_of_certRunner ran
      exact ⟨_, .child running h child resumed cert⟩
    | childHalt running h lt ran failed halts =>
      obtain rfl := halted rest
      obtain ⟨_, child⟩ := ran_of_certRunner ran
      exact ⟨_, .failedResume running h child failed halts⟩

/-- In a run that ends without an output, no frame of the loop has an output. -/
theorem blank_of_reaches {ended : Frame} (ran : Ran (.frame start) ended)
    (empty : start.output = .empty) (last : ended.output = .empty)
    (path : Reaches (StepBy TARGET_FORK bound (certRunner bound)) start reached) :
    reached.output = .empty := by
  rcases output_of_reaches path with same | stopped
  · exact same.trans empty
  · rw [Ran.unique (ran_of_reaches path stopped) ran]
    exact last

end

end Weth9Verify.Proofs.Exec
