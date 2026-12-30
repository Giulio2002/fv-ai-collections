import Eip2935BlockHashVerify.Spec.Eip2935BlockHash
import EthLib.Execution.Proofs.Evm.Logic.FaultTables
import EthLib.Execution.Proofs.Blocks.SystemCall.Contract

set_option autoImplicit false

namespace Eip2935BlockHashVerify.Proofs.Eip2935BlockHash
open EthLib.Base (Fork U256 Address Bytes32)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract
  (equal_SYSTEM_ADDRESS_self equal_SYSTEM_ADDRESS_of_ne extendMemory_word)
open GasCosts
open Eip2935BlockHashVerify.Evm
open Eip2935BlockHashVerify.Code.Eip2935BlockHash
open Eip2935BlockHashVerify.Spec.Eip2935BlockHash hiding Ends

theorem CODE_NAT_eq : CODE_NAT =
    0x3373fffffffffffffffffffffffffffffffffffffffe14604657602036036042575f35600143038111604257611fff81430311604257611fff9006545f5260205ff35b5f5ffd5b5f35611fff60014303065500 := by
  decide

scoped macro "code_step" : tactic =>
  `(tactic| evm_step [getElem_CODE, pushData_CODE, validJumpDestinations_CODE, size_CODE, CODE_SIZE, CODE_NAT_eq])
scoped macro "code_fact" : tactic =>
  `(tactic| evm_code [getElem_CODE, pushData_CODE, validJumpDestinations_CODE, size_CODE, CODE_SIZE, CODE_NAT_eq])
scoped macro "code_fault" : tactic =>
  `(tactic| evm_fault [getElem_CODE, pushData_CODE, validJumpDestinations_CODE, size_CODE, CODE_SIZE, CODE_NAT_eq])

variable {msg : Message TARGET_FORK} {state : TransactionState} {sub : Substate} {gas : Nat}

/-- One opcode at any gas: `g` is the gas of the frame, `c` the price, `h` closes a halt. -/
scoped macro "any_gas " g:term:max c:term:max h:term:max : tactic => `(tactic|
  (rcases Nat.lt_or_ge $g $c with hlow | hge
   · exact Spec.consequence (by code_fault) (fun _ h => h) (fun evm h => $h evm h (by omega))
   code_step))

/-- The substate after the contract touches the slot `key` of the running account. -/
def touchSlot (msg : Message TARGET_FORK) (sub : Substate) (key : U256) : Substate :=
  { sub with
    accessedStorageKeys := sub.accessedStorageKeys.insert msg.currentTarget
      ((sub.accessedStorageKeys.getD msg.currentTarget ∅).insert (U256.toBeBytes key)) }

section StaticFault
variable {fork : Fork} {code : ByteArray} {message : Message fork} {pc : Nat} {memory returnData : ByteArray}
  {state : TransactionState} {substate : Substate} {gas : Nat}

/-- SSTORE in a static frame that can pay for it halts on the write, with no output and no gas.

EthLib has the rules for a frame short of gas (`stipend_short_of_sstore`, `price_short_of_sstore`),
and only `Stuck` for a static frame, so this rule is ours. -/
theorem static_fault_of_sstore (hfork : .berlin ≤ fork) (hglam : fork < .glamsterdam)
    {key new : U256} {rest : List U256} {access : AccessKind}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x55) (hstatic : message.isStatic = true)
    (haccess : AccessKind.of (U256.toBeBytes key)
      (substate.accessedStorageKeys.getD message.currentTarget ∅) = access)
    (hstipend : CALL_STIPEND < gas)
    (hgas : sstoreTotalCost fork
      (state.getStorageOriginal message.currentTarget (U256.toBeBytes key))
      (state.getStorage message.currentTarget (U256.toBeBytes key)) new access ≤ gas) :
    Spec fork (At code message pc (key :: new :: rest) memory gas state substate returnData)
      (Faulted .writeInStaticContext
        (state.recordStorageRead message.currentTarget (U256.toBeBytes key))
        { substate with
          accessedStorageKeys := substate.accessedStorageKeys.insert message.currentTarget
            ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert
              (U256.toBeBytes key)) }) := by
  have hist : Fork.istanbul ≤ fork := Nat.le_trans (by decide) hfork
  have hpre : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt hglam
  rw [sstoreTotalCost_of_lt hglam] at hgas
  refine SpecG.toSpec ?_
  apply At.ruleG hlt hbyte (ofByte_of_decode (op := .sstore) rfl (Fork.frontier_le _))
    instruction_sstore runMono_sstore
  rintro evm ⟨-, -, hm, -, hst, -, hg, -, -, -, hs, hss, -⟩
  subst hm hg hs hss haccess
  have hstack : evm.stack = ⟨key :: new :: rest, hst ▸ evm.stack.property⟩ := Subtype.ext hst
  have hng := Nat.not_lt.mpr hgas
  simp [sstoreStep, popWord, hstack, Stack.pop, bind, Except.bind, pure, Except.pure, hpre, hist,
    GasMeter.gasLeft, Nat.not_le.mpr hstipend, accessStorageKey, hfork, recordStorageRead,
    keepReads, refillStateGas, GasMeter.refill, chargeGas, GasMeter.charge, hng, hstatic,
    EvmError.aborts, exceptionalHalt, GasMeter.exhaust, Faulted, chargeStateGas,
    sstoreStateGas_eq, GasMeter.chargeState, throw, throwThe, MonadExceptOf.throw]
end StaticFault

end Eip2935BlockHashVerify.Proofs.Eip2935BlockHash
