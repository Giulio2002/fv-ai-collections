import Eip4788BeaconRootVerify.Proofs.OneFrame
import Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Rules
import EthLib.Execution.Proofs.Blocks.SystemCall.BeaconRoots

/-!
# The contract makes no external call, and its code is the code of the EIP

`docs/SPEC.md` says that the contract makes no external call. `p_no_external_call` proves it for
every message that runs the pinned bytecode: there is one frame, and no step of it starts another.
So there is no callee whose behavior a proof could assume, and no reentrancy.
-/

namespace Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.NoCalls

open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open Eip4788BeaconRootVerify.Evm
open Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Rules
open Eip4788BeaconRootVerify.Proofs.OneFrame

/-- No byte of the pinned code is an opcode that starts a frame, not even inside a PUSH. -/
theorem contract_sends_nothing : SendsNothing CODE := by
  rw [CODE_eq, CODE_NAT_eq]
  decide +kernel

/-- **The contract makes no external call.** Any message that runs `CODE`, from any caller and any
state and with any gas, reaches only frames of that same message. No step of them sends a message. -/
theorem p_no_external_call (msg : Message TARGET_FORK) (state : TransactionState) (sub : Substate)
    (gas : Nat) (hcode : msg.code = CODE) (reached : Evm TARGET_FORK Nat)
    (h : RunReaches TARGET_FORK Nat (.call msg state sub gas) reached) :
    reached.message = msg ∧
      ∀ caller message resume, step TARGET_FORK reached ≠ .ok (.child caller message resume) := by
  have quiet : SendsNothing msg.code := hcode ▸ contract_sends_nothing
  obtain ⟨_, _, -, hm, hc, -⟩ := reached_message quiet h
  refine ⟨hm, fun caller message resume hs => ?_⟩
  obtain ⟨_, e, -⟩ := step_next (hc ▸ quiet) hs
  cases e

/-- The pinned code is the code that EthLib transcribes from EIP-4788, byte for byte. -/
theorem p_code_is_eip : CODE = EthLib.Execution.Blocks.BeaconRoots.CODE := by
  rw [CODE_eq, CODE_NAT_eq]
  decide +kernel

end Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.NoCalls
