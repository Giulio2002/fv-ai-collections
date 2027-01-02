import AaveV3EthereumVerify.Spec.System
import EthLib.Execution.Proofs.Transactions.Depth

/-!
# What "enough gas" means (`AaveV3EthereumVerify.Proofs.Both.EnoughGas`)

Each liveness statement of `Spec/` has the form "there is a `minGas ≤ CALL_GAS` such that each call with at least `minGas` gas
gets to its end". That is the same as "each call with at least 15,000,000 gas does" (`finishesIf_iff`, `pool_call_complete_iff`).

* An ordinary transaction with the highest gas limit gives its call at least 15,707,640 gas, even with 64 KiB of calldata
  (`can_give`). So the liveness statements speak about real calls (`transaction_gives_enough`).
* No call in a transaction has more than 16,756,216 gas (`gas_of_transaction`, `every_frame`). So each of them meets the bound on gas
  of `RealSize`, which is `2 ^ 64`.

None of this is an obligation, and no proof of one needs it.
-/

namespace AaveV3EthereumVerify.Proofs.Both

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts (TX_MAX_GAS_LIMIT TX_DATA_PER_ZERO)
open EthLib.Execution.State (TransactionState BlockState)
open EthLib.Execution.Transactions
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.System

/-- The claim of a liveness statement for the calls with at least `least` gas. -/
def FinishesFrom (least : Nat) {α : Type} (modest : List OutCall → Prop) (code : ByteArray)
    (covers : α → Msg → World → Prop) (script : α → Msg → World → Script) : Prop :=
  ∀ (request : α) (message : Msg) (state entry : TransactionState) (substate entrySubstate : Substate),
    CallOf code message → least ≤ message.gas → Ready message state →
    Entered F message state substate entry entrySubstate → covers request message (.of entry message.currentTarget) →
    ∃ calls ended, Completed message state substate ended ∧ Runs message state substate entry calls ended ∧
      (modest calls → (ended.error = none ∨ ended.error = some .revert) ∧
        Follows message state substate ended (script request message (.of entry message.currentTarget)) calls)

/-- `Completes`, `CompletesInAll` and `RevertsWithGas` claim something for the calls with at least 15,000,000 gas, and for no others. -/
theorem finishesIf_iff {α : Type} {modest : List OutCall → Prop} {code : ByteArray} {covers : α → Msg → World → Prop}
    {script : α → Msg → World → Script} :
    FinishesIf modest code covers script ↔ FinishesFrom CALL_GAS modest code covers script := by
  constructor
  · rintro ⟨least, le, h⟩ request message state entry substate entrySubstate call enough
    exact h request message state entry substate entrySubstate call (Nat.le_trans le enough)
  · exact fun h => ⟨CALL_GAS, Nat.le_refl _, h⟩

/-- So does `pool_call_complete`, the statement about the Pool itself. -/
theorem pool_call_complete_iff : pool_call_complete ↔
    ∀ (request : Request) (message : Msg) (state entry : TransactionState) (substate entrySubstate : Substate),
      CallOf Code.AavePoolEth.CODE message → message.currentTarget = POOL → message.caller ≠ PROXY_ADMIN →
      message.depth + 1 < STACK_DEPTH_LIMIT → CALL_GAS ≤ message.gas → Ready message state →
      Entered F message state substate entry entrySubstate → Live entry → WellFormed request message (.of entry POOL) →
      request.Affordable message (.of entry POOL) →
      ∃ (c : OutCall) (start : TransactionState) (calls : List OutCall) (ended : Frame),
        Completed message state substate ended ∧ Runs message state substate entry [c] ended ∧
        Runs c.message c.caller.state c.caller.substate.child start calls c.ended ∧
        (ModestInAll calls → (ended.error = none ∨ ended.error = some .revert) ∧
          (c.ended.error = none ∨ c.ended.error = some .revert) ∧ Handed message entry substate ended c ∧
          Follows c.message c.caller.state c.caller.substate.child c.ended (poolScript request c.message (.of start POOL)) calls) := by
  constructor
  · rintro ⟨least, le, h⟩ request message state entry substate entrySubstate call at_ other deep enough
    exact h request message state entry substate entrySubstate call at_ other deep (Nat.le_trans le enough)
  · exact fun h => ⟨CALL_GAS, Nat.le_refl _, h⟩

/-- A valid transaction gives its call at most 16,756,216 gas. -/
theorem gas_of_transaction {sender : Address} {tx : Transaction} {intrinsic : Nat}
    (valid : validateTransaction F sender tx = .ok intrinsic) : (allocateGas F tx intrinsic).execution ≤ 16756216 :=
  Nat.le_trans (allocateGas_execution_le_of_valid (by decide) valid) (by decide)

/-- An observer that notes the largest amount of gas of any frame, before any step. -/
def most {Meter : Type} [GasMeter Meter] : RunEvent F Meter → Nat → Nat
  | .step evm _, s => max s (framePotential evm)
  | .ended _, s => s

/-- No frame of a valid transaction ever has more. Before its first step a frame has all the gas of its message. -/
theorem every_frame (env : BlockEnvironment F) (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address) {sender : Address} (valid : validateTransaction F sender tx = .ok included.intrinsicGas)
    {r : TransactionOutput × Nat}
    (run : processTransactionWith (M := StateT Nat (Except EvmError)) (fun event => modify (most event)) env block included tx
      precompiles {} (fun _ => modify id) 0 = .ok r) : r.2 ≤ 16756216 :=
  processTransactionWith_inv_of_gas_le (σ := Nat) (· ≤ 16756216) most
    (fun _ _ _ held h => Nat.max_le.mpr ⟨h, held⟩) (fun _ _ h => h) env block included tx precompiles {}
    (fun _ => id) (fun _ _ h => h) (gas_of_transaction valid) (Nat.zero_le _) run

/-- With the full gas limit, and up to 64 KiB of calldata, an ordinary transaction gives its call 15,707,640 gas or more. -/
theorem can_give {sender : Address} {tx : Transaction} (limit : tx.gas.toNat = TX_MAX_GAS_LIMIT) (call : tx.to.isNone = false)
    (plain : tx.accesses = []) (unsigned : tx.authorizations = []) (small : tx.data.size ≤ 2 ^ 16) :
    15707640 ≤ (allocateGas F tx (intrinsicGas F sender tx)).execution := by
  have bytes : zeroBytes tx.data ≤ tx.data.size := by
    unfold zeroBytes
    exact List.countP_le_length
  have cost : intrinsicGas F sender tx ≤ 21000 + 16 * tx.data.size := by
    have base : (baseCostCase F sender tx).cost F = 21000 := rfl
    have zero : TX_DATA_PER_ZERO = 4 := rfl
    have one : txDataNonZeroCost F = 16 := by decide
    have none1 : accessListCharges F [] = (0, 0) := rfl
    have none2 : accessListDataCost F [] = 0 := rfl
    simp only [intrinsicGas, intrinsicGasBreakdown, IntrinsicGasBreakdown.total, dataCharges, call, plain, unsigned, base, zero, one,
      none1, none2, Bool.false_eq_true, ite_false, List.length_nil, Nat.mul_zero, Nat.add_zero]
    omega
  have before : ¬F ≥ .glamsterdam := by decide
  show _ ≤ (allocateGas F tx (intrinsicGas F sender tx)).execution
  unfold allocateGas
  simp only [before, ite_false, limit]
  have : TX_MAX_GAS_LIMIT = 16777216 := rfl
  omega

/-- So the liveness statements cover the call of such a transaction. -/
theorem transaction_gives_enough {sender : Address} {tx : Transaction} (limit : tx.gas.toNat = TX_MAX_GAS_LIMIT)
    (call : tx.to.isNone = false) (plain : tx.accesses = []) (unsigned : tx.authorizations = []) (small : tx.data.size ≤ 2 ^ 16) :
    CALL_GAS ≤ (allocateGas F tx (intrinsicGas F sender tx)).execution :=
  Nat.le_trans (by decide) (can_give limit call plain unsigned small)


end AaveV3EthereumVerify.Proofs.Both
