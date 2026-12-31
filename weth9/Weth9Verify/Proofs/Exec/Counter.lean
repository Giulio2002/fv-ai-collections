import EthLib.Execution.Proofs.Evm.Logic.MeterFrame
import Weth9Verify.Proofs.Exec.Cert

/-!
# A call starts once (`Weth9Verify.Proofs.Exec.Counter`)

The specs recognise the start of a call to WETH9 by its frame, which is `startFrame`. In the same
call, no later frame looks like that: each step raises the program counter or jumps to a `JUMPDEST`,
and the first byte of WETH9 is none.

EthLib proves most of `step_goesOn` inside `step_atOpcode`, but keeps the parts private.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (Address U256 bind_ok_iff byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open Weth9Verify.Evm
open Weth9Verify.Code.Weth9
open Weth9Verify.Spec.Weth9

/-- After a step, the frame goes on at a higher program counter or at a jump destination. -/
def GoesOn (s : Frame) : StepResult TARGET_FORK Nat → Prop
  | .next after => after.running = true →
      s.pc < after.pc ∨ isValidJumpDest s.validJumpDestinations after.pc = true
  | .child _ _ resume => ∀ child after, resume child = .ok after → s.pc < after.pc

theorem pc_pushWord {evm after : Frame} {x : U256} (h : pushWord evm x = .ok after) :
    after.pc = evm.pc := by
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  cases h
  rfl

theorem pc_popWord {evm after : Frame} {x : U256} (h : popWord evm = .ok (x, after)) :
    after.pc = evm.pc := by
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  cases h
  rfl

theorem callStep_goesOn {kind : CallKind} {evm : Frame} {result : StepResult TARGET_FORK Nat}
    (h : callStep kind evm = .ok result) : GoesOn evm result := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  have p1 : e1.pc = evm.pc := by rw [popCallOperands_eq_ok h1]
  dsimp only at h
  split at h
  · cases h
  rcases hacc : accessAddress e1 call.address with ⟨access, e2⟩
  have p2 : e2.pc = e1.pc := by
    unfold accessAddress at hacc
    split at hacc <;> cases hacc <;> rfl
  rw [hacc] at h
  dsimp only at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  rcases keepReads_eq_ok_halt h with h | ⟨e, -, -, rfl⟩
  · obtain ⟨⟨callee, e3⟩, h3, h⟩ := bind_ok_iff.mp h
    have p3 : e3.pc = e2.pc := by
      rcases accessDelegation_steps h3 with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · rfl
      · simp only [recordAccountRead, accessAddress]
        split <;> rfl
    rcases keepReads_eq_ok_halt h with h | ⟨e, -, -, rfl⟩
    · obtain ⟨⟨subCall, e4⟩, h4, h⟩ := bind_ok_iff.mp h
      have p4 : e4.pc = e3.pc := by
        rcases payCall_steps h4 with ⟨-, e5, e6, h5, h6, h7, -⟩ | ⟨-, h5, -⟩
        · obtain ⟨_, -, h6⟩ := bind_ok_iff.mp h6
          cases h6
          rw [pc_chargeGas h7, pc_chargeGas h5]
        · exact pc_chargeGas h5
      rcases finishCall_eq_ok h with ⟨-, ⟨after, rfl, -, hs⟩ | ⟨-, -, rfl⟩⟩
      · intro _
        obtain ⟨stack, -, rfl⟩ := skipCall_eq_ok hs
        simp only [advance, refillStateGas, pc_callerFrame, p4, p3, p2, p1]
        exact .inl (Nat.lt_succ_self _)
      · intro child after hres
        obtain ⟨_, hp, h⟩ := bind_ok_iff.mp hres
        cases h
        simp only [advance, pc_pushWord hp]
        rw [incorporateChild_eq]
        split <;>
          (simp only [refillStateGas, pc_callerFrame, p4, p3, p2, p1]; exact Nat.lt_succ_self _)
    · intro stopped
      simp [exceptionalHalt] at stopped
  · intro stopped
    simp [exceptionalHalt] at stopped

theorem createStep_goesOn {kind : CreateKind} {evm : Frame} {result : StepResult TARGET_FORK Nat}
    (h : createStep kind evm = .ok result) : GoesOn evm result := by
  obtain ⟨_, _, _, _, e1, e2, e3, e4, paid, _, h1, h2, h3, h4, h5, h⟩ := createStepUsing_steps h
  have p4 : e4.pc = e3.pc := by
    unfold CreateKind.popScheme at h4
    cases kind
    · cases h4
      rfl
    · obtain ⟨⟨_, _⟩, h4', h4⟩ := bind_ok_iff.mp h4
      cases h4
      exact pc_popWord h4'
  have p5 : paid.pc = evm.pc := by
    obtain ⟨_, -, rfl⟩ := chargeGasAndMemory_eq_ok_iff.mp h5
    simp only [p4, pc_popWord h3, pc_popWord h2, pc_popWord h1]
  have h := (genericCreateUsing_eq_ok h).2.2
  unfold launchCreateUsing at h
  dsimp only at h
  split at h
  · obtain ⟨after, hs, rfl⟩ := EthLib.Base.map_ok_iff.mp h
    intro _
    obtain ⟨stack, -, rfl⟩ := skipCall_eq_ok hs
    simp only [advance, recordAccountRead, p5]
    exact .inl (Nat.lt_succ_self _)
  obtain ⟨address, -, h⟩ := bind_ok_iff.mp h
  rcases keepReads_eq_ok_halt h with h | ⟨e, -, -, rfl⟩
  · obtain ⟨f1, hf1, h⟩ := bind_ok_iff.mp h
    obtain ⟨f2, hf2, h⟩ := bind_ok_iff.mp h
    obtain ⟨state, -, h⟩ := bind_ok_iff.mp h
    have q1 : f1.pc = paid.pc := by
      obtain ⟨_, -, hf1⟩ := bind_ok_iff.mp hf1
      cases hf1
      simp only [recordAccountRead, accessAddress]
      split <;> rfl
    have q2 : f2.pc = paid.pc := (pc_chargeGas hf2).trans q1
    split at h
    · cases h
      intro child after hres
      obtain ⟨_, hp, h⟩ := bind_ok_iff.mp hres
      cases h
      simp only [advance, pc_pushWord hp]
      rw [incorporateChild_eq]
      split <;> (simp only [refillStateGas, q2, p5]; exact Nat.lt_succ_self _)
    · obtain ⟨f3, hf3, h⟩ := bind_ok_iff.mp h
      cases h
      intro _
      simp only [advance, pc_pushWord hf3, refillStateGas, q2, p5]
      exact .inl (Nat.lt_succ_self _)
  · intro stopped
    simp [exceptionalHalt] at stopped

theorem opWidth_pos (op : Op) : 0 < opWidth op := by
  cases op <;> (simp only [opWidth]; omega)

theorem step_goesOn {s : Frame} {result : StepResult TARGET_FORK Nat}
    (h : step TARGET_FORK s = .ok result) : GoesOn s result := by
  by_cases inside : s.pc < s.code.size
  · cases dec : Op.ofByte TARGET_FORK s.code[s.pc] with
    | none =>
      rw [step_of_ofByte_eq_none inside dec] at h
      cases h
    | some op =>
      have since := since_le_of_ofByte_eq_some dec
      cases call : callKindOf op with
      | some kind =>
        rw [step_of_callKindOf inside dec call] at h
        exact callStep_goesOn h
      | none =>
        by_cases create : op = .create ∨ op = .create2
        · obtain ⟨ckind, hstep⟩ : ∃ ckind, step TARGET_FORK s = createStep ckind s := by
            rcases create with rfl | rfl
            · exact ⟨.create, step_of_messageInstruction inside dec
                (by simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep,
                  returnOpStep, environmentStep, accountStep, storageStep, transientStorageStep,
                  logOpStep, selfdestructOpStep, HOrElse.hOrElse, OrElse.orElse, Option.orElse])
                (by simp [messageInstruction, callInstruction, callInstructionFor,
                  createInstruction, HOrElse.hOrElse, OrElse.orElse, Option.orElse])⟩
            · simp only [Op.since] at since
              exact ⟨.create2, step_of_messageInstruction inside dec
                (by simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep,
                  returnOpStep, environmentStep, accountStep, storageStep, transientStorageStep,
                  logOpStep, selfdestructOpStep, HOrElse.hOrElse, OrElse.orElse, Option.orElse])
                (by simp [messageInstruction, callInstruction, callInstructionFor,
                  createInstruction, HOrElse.hOrElse, OrElse.orElse, Option.orElse, since])⟩
          rw [hstep] at h
          exact createStep_goesOn h
        by_cases gas : op = .gas
        · subst gas
          rw [step_of_instruction inside dec instruction_gas] at h
          obtain ⟨after, ok, rfl⟩ := EthLib.Base.map_ok_iff.mp h
          intro _
          obtain ⟨_, paid, ok⟩ := bind_ok_iff.mp ok
          obtain ⟨_, pushed, ok⟩ := bind_ok_iff.mp ok
          cases ok
          simp only [advance, pc_pushWord pushed, pc_chargeGas paid]
          exact .inl (Nat.lt_succ_self _)
        · have supported : meterSupported op = true := by
            cases op <;> simp_all [meterSupported]
          obtain ⟨run, dispatch⟩ := Option.isSome_iff_exists.mp
            (instruction_isSome_of_meterSupported supported call since)
          rw [step_of_instruction inside dec dispatch] at h
          obtain ⟨after, ok, rfl⟩ := EthLib.Base.map_ok_iff.mp h
          intro runs
          obtain ⟨_, _, bridge⟩ := instruction_bridge supported dispatch
          obtain ⟨⟨-, -, pcs, -, -⟩, -⟩ :=
            (bridge s (StateGasMeter.start s.gas 0) (Nat.le_refl _)).1.1 _ ok
          rcases pcs runs with moved | jumped
          · exact .inl (by rw [moved]; have := opWidth_pos op; omega)
          · exact .inr jumped
  · rw [step_of_size_le (Nat.le_of_not_lt inside)] at h
    cases h
    intro stopped
    simp [advance] at stopped

/-! ## The start of a call -/

theorem first_byte : isValidJumpDest (validJumpDestinations CODE) 0 = false := by
  rw [← Bool.not_eq_true]
  intro valid
  have byte := (isValidJumpDest_iff.mp valid).2
  rw [byteAtOrZero_CODE] at byte
  exact absurd byte (by decide +kernel)

section

variable {bound : Nat} {runChild : MessageRunner TARGET_FORK Nat bound}

/-- The frame has the jump destinations of WETH9, and if it runs, its counter is above 0. -/
def Started (evm : Frame) : Prop :=
  evm.validJumpDestinations = validJumpDestinations CODE ∧ (evm.running = true → 0 < evm.pc)

theorem started_step {a b : Frame} (h : StepBy TARGET_FORK bound runChild a b)
    (flags : a.validJumpDestinations = validJumpDestinations CODE) : Started b := by
  cases h with
  | step h =>
    cases h with
    | next running h =>
      refine ⟨(step_keepsCode h).2.trans flags, fun runs => ?_⟩
      rcases step_goesOn h runs with later | jumped
      · exact Nat.lt_of_le_of_lt (Nat.zero_le _) later
      · refine Nat.pos_of_ne_zero fun zero => ?_
        rw [zero, flags, first_byte] at jumped
        cases jumped
    | halt => exact ⟨flags, fun runs => by cases runs⟩
  | child running h lt ran resumed =>
    exact ⟨((step_keepsCode h).2.2 _ _ resumed).2.trans flags,
      fun _ => Nat.lt_of_le_of_lt (Nat.zero_le _) (step_goesOn h _ _ resumed)⟩
  | childHalt => exact ⟨flags, fun runs => by cases runs⟩

/-- In a call to WETH9, only the first frame is a start frame. -/
theorem starts_once {start evm : Frame}
    (flags : start.validJumpDestinations = validJumpDestinations CODE)
    (path : Reaches (StepBy TARGET_FORK bound runChild) start evm) (running : evm.running = true)
    (again : evm.pc = 0) : evm = start := by
  cases path with
  | refl => rfl
  | step first rest =>
    have := (rest.invariant (R := Started) (fun h started => started_step h started.1)
      (started_step first flags)).2 running
    omega

end

end Weth9Verify.Proofs.Exec
