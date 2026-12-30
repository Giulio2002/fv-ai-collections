import Eip4788BeaconRootVerify.Proofs.KeepsOutput
import EthLib.Execution.Proofs.Evm.Logic

/-!
# Code that sends no message runs in one frame

Take code in which no byte is CREATE, CALL, CALLCODE, DELEGATECALL, CREATE2 or STATICCALL. A message
that runs it reaches no frame but its own. `reached_message` says so, and what each of those frames
looks like: it has no output while it runs, and it ends as any `Spec` of the code says.

Both the contract of EIP-4788 and that of EIP-2935 are such code.
-/

namespace Eip4788BeaconRootVerify.Proofs.OneFrame

open EthLib
open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open Eip4788BeaconRootVerify.Evm
open Eip4788BeaconRootVerify.Proofs.KeepsOutput

/-- The six opcodes that start a frame: CREATE, CALL, CALLCODE, DELEGATECALL, CREATE2, STATICCALL. -/
def MESSAGE_BYTES : List UInt8 := [0xf0, 0xf1, 0xf2, 0xf4, 0xf5, 0xfa]

/-- No byte of the code starts a frame. The data of a PUSH counts too, so no jump can matter. -/
def SendsNothing (code : ByteArray) : Prop :=
  ∀ (i : Nat) (h : i < code.size), code[i] ∉ MESSAGE_BYTES

instance (code : ByteArray) : Decidable (SendsNothing code) :=
  inferInstanceAs (Decidable (∀ (i : Nat) (h : i < code.size), code[i] ∉ MESSAGE_BYTES))

/-- At Fusaka, `MESSAGE_BYTES` lists every byte that decodes to a call or a creation. -/
theorem message_bytes : ∀ n : Fin 256, UInt8.ofFin n ∉ MESSAGE_BYTES →
    ((Op.ofByte TARGET_FORK (UInt8.ofFin n)).bind
      (messageInstruction (Meter := Nat) TARGET_FORK)).isNone = true := by
  decide +kernel

variable {evm reached : Evm TARGET_FORK Nat}

/-- A step of code that sends nothing gives the next frame, in the same message and code. -/
theorem step_next (quiet : SendsNothing evm.code) {result : StepResult TARGET_FORK Nat}
    (h : step TARGET_FORK evm = .ok result) :
    ∃ after, result = .next after ∧ after.message = evm.message ∧ after.code = evm.code ∧
      StopsOrKeeps evm after := by
  rcases step_eq_ok_iff.mp h with ⟨-, rfl⟩ |
    ⟨within, op, decoded, ⟨run, after, hop, hr, rfl⟩ | ⟨run, -, hcall, -⟩⟩
  · exact ⟨_, rfl, rfl, rfl, .inl rfl⟩
  · have same := stepRules_messageCode.step h
    exact ⟨after, rfl, same.1, same.2, instruction_out hop hr⟩
  · have none := message_bytes evm.code[evm.pc].toFin (quiet evm.pc within)
    rw [UInt8.ofFin_toFin, decoded, Option.bind_some, hcall] at none
    cases none

/-- A run of a frame whose code sends nothing reaches only later frames of the same message. -/
theorem reached_frame (quiet : SendsNothing evm.code)
    (h : RunReaches TARGET_FORK Nat (.frame evm) reached) :
    reached.message = evm.message ∧ reached.code = evm.code ∧
      Reaches (Step TARGET_FORK) evm reached ∧
      (reached.running = true → reached.output = evm.output) := by
  generalize hs : BurnStart.frame evm = start at h
  induction h generalizing evm with
  | here => cases hs; exact ⟨rfl, rfl, .refl _, fun _ => rfl⟩
  | @next _ after _ running step tail ih =>
    cases hs
    obtain ⟨after', e, hm, hc, keeps⟩ := step_next quiet step
    cases e
    obtain ⟨m, c, r, o⟩ := ih (by rw [hc]; exact quiet) rfl
    refine ⟨m.trans hm, c.trans hc, .step (.next running step) r, fun runs => ?_⟩
    rcases keeps with stopped | same
    · -- A stopped frame reaches only itself.
      rw [r.eq_of_stopped Step.running stopped, stopped] at runs
      cases runs
    · exact (o runs).trans same
  | childRun running step =>
    cases hs
    obtain ⟨_, e, -⟩ := step_next quiet step
    cases e
  | childTail running step =>
    cases hs
    obtain ⟨_, e, -⟩ := step_next quiet step
    cases e
  | _ => cases hs

/-- A message whose code sends nothing reaches only frames of that message.

Each one lies on the run from the first frame of the message, and has no output while it runs. -/
theorem reached_message {msg : Message TARGET_FORK} (quiet : SendsNothing msg.code)
    {state : TransactionState} {sub : Substate} {gas : Nat}
    (h : RunReaches TARGET_FORK Nat (.call msg state sub gas) reached) :
    ∃ entry entrySub, Entered TARGET_FORK msg state sub entry entrySub ∧
      reached.message = msg ∧ reached.code = msg.code ∧
      Reaches (Step TARGET_FORK) (startFrame msg entry entrySub gas) reached ∧
      (reached.running = true → reached.output = .empty) := by
  cases h with
  | @call _ _ entry _ entrySub _ _ entered run =>
    cases run with
    | body _ run =>
      obtain ⟨m, c, r, o⟩ :=
        reached_frame (evm := startFrame msg entry entrySub gas) quiet run
      exact ⟨entry, entrySub, entered, m, c, r, o⟩

/-- A stopped frame on a run ends as any specification of the first frame says. -/
theorem stopped_meets {P Q : Evm TARGET_FORK Nat → Prop} (spec : Spec TARGET_FORK P Q)
    (start : P evm) (run : Reaches (Step TARGET_FORK) evm reached)
    (stopped : reached.running = false) : Q reached := by
  obtain ⟨last, reaches, hs, hq⟩ := spec evm start
  rwa [run.stopped_unique Step.running Step.deterministic reaches stopped hs]

end Eip4788BeaconRootVerify.Proofs.OneFrame
