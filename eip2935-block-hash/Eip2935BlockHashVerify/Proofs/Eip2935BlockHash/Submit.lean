import Eip2935BlockHashVerify.Proofs.Eip2935BlockHash.Steps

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

variable {msg : Message TARGET_FORK} {state : TransactionState} {sub : Substate} {gas : Nat}

/-- The key that a submission computes: `(NUMBER - 1) mod 8191`, on words. -/
def submitKey (msg : Message TARGET_FORK) : U256 :=
  mod (EthLib.Execution.Evm.sub (BitVec.ofNat 256 msg.blockEnv.number) 1#256) 8191#256

/-- The price of the SSTORE of a submission. -/
def sstorePrice (msg : Message TARGET_FORK) (state : TransactionState) (sub : Substate) : Nat :=
  sstoreTotalCost TARGET_FORK
    (state.getStorageOriginal msg.currentTarget (U256.toBeBytes (submitKey msg)))
    (state.getStorage msg.currentTarget (U256.toBeBytes (submitKey msg)))
    (loadWord msg.calldata 0 32)
    (AccessKind.of (U256.toBeBytes (submitKey msg))
      (sub.accessedStorageKeys.getD msg.currentTarget ∅))

theorem sstorePrice_le (msg : Message TARGET_FORK) (state : TransactionState) (sub : Substate) :
    sstorePrice msg state sub ≤ 22100 := by
  have h := sstoreTotalCost_le (fork := TARGET_FORK) (by decide)
    (state.getStorageOriginal msg.currentTarget (U256.toBeBytes (submitKey msg)))
    (state.getStorage msg.currentTarget (U256.toBeBytes (submitKey msg))) (loadWord msg.calldata 0 32)
    (AccessKind.of (U256.toBeBytes (submitKey msg))
      (sub.accessedStorageKeys.getD msg.currentTarget ∅))
  rw [storageGasScale_of_lt (by decide)] at h
  exact h

/-- Every end of a call by `SYSTEM_ADDRESS`, at any gas, static or not. Outside a static frame it
fails exactly when the gas is below 2344 or below `43 + sstorePrice`. -/
theorem submit_ends (hc : msg.caller = SYSTEM_ADDRESS) (hnum : msg.blockEnv.number < 2 ^ 256)
    (hacc : msg.isStatic = false → (state.getAccountOptional msg.currentTarget).isSome = true)
    {Q : Evm TARGET_FORK Nat → Prop}
    -- An exceptional halt before SSTORE touches the slot. The bound is the EIP-2200 sentry.
    (hfault : ∀ evm, (∃ e, e.aborts = false ∧ Faulted e state sub evm) → gas < 2344 → Q evm)
    -- An exceptional halt inside SSTORE, which keeps the read and the access.
    (hfault' : ∀ evm, (∃ e, e.aborts = false ∧ Faulted e
        (state.recordStorageRead msg.currentTarget (U256.toBeBytes (submitKey msg)))
        (touchSlot msg sub (submitKey msg)) evm) → 
      (msg.isStatic = true ∨ gas < 43 + sstorePrice msg state sub) → Q evm)
    -- The write.
    (hok : ∀ evm state' refund,
      (state.recordStorageRead msg.currentTarget (U256.toBeBytes (submitKey msg))).setStorage
        msg.currentTarget (U256.toBeBytes (submitKey msg)) (loadWord msg.calldata 0 32)
          = .ok state' →
      msg.isStatic = false →
      2344 ≤ gas ∧ 43 + sstorePrice msg state sub ≤ gas ∧
        evm.gas = gas - (43 + sstorePrice msg state sub) →
      Halted false .empty evm.gas state'
        { touchSlot msg sub (submitKey msg) with refundCounter := refund } evm → Q evm) :
    Spec TARGET_FORK (At CODE msg 0 [] .empty gas state sub .empty) Q := by
  have hfork : (.shapella : Fork) ≤ TARGET_FORK := by decide
  have heq : equal (BitVec.ofNat 256 0xfffffffffffffffffffffffffffffffffffffffe)
      msg.caller.toU256 ≠ 0 := by
    rw [hc, equal_SYSTEM_ADDRESS_self]; decide
  any_gas gas 2 hfault
  any_gas (gas - 2) 3 hfault
  any_gas (gas - 5) 3 hfault
  any_gas (gas - 8) 3 hfault
  any_gas (gas - 11) 10 hfault
  any_gas (gas - 21) 1 hfault
  any_gas (gas - 22) 2 hfault
  any_gas (gas - 24) 3 hfault
  any_gas (gas - 27) 3 hfault
  any_gas (gas - 30) 3 hfault
  any_gas (gas - 33) 2 hfault
  any_gas (gas - 35) 3 hfault
  any_gas (gas - 38) 5 hfault
  -- SSTORE at 0x51.
  change Spec TARGET_FORK (At CODE msg 81 [submitKey msg, loadWord msg.calldata 0 32] .empty (gas - 43)
    state sub .empty) Q
  have hprice : sstorePrice msg state sub = sstoreTotalCost TARGET_FORK
    (state.getStorageOriginal msg.currentTarget (U256.toBeBytes (submitKey msg)))
    (state.getStorage msg.currentTarget (U256.toBeBytes (submitKey msg)))
    (loadWord msg.calldata 0 32)
    (AccessKind.of (U256.toBeBytes (submitKey msg))
      (sub.accessedStorageKeys.getD msg.currentTarget ∅)) := rfl
  generalize hk : submitKey msg = key at *
  generalize hacc' : AccessKind.of (U256.toBeBytes key)
      (sub.accessedStorageKeys.getD msg.currentTarget ∅) = access
  -- At most 2300 gas: the EIP-2200 sentry.
  rcases Nat.lt_or_ge CALL_STIPEND (gas - 43) with hst | hst
  swap
  · exact Spec.consequence (stipend_short_of_sstore (by code_fact) (by code_fact) (by decide) hst)
      (fun _ h => h) (fun evm h => hfault evm h (by simp only [CALL_STIPEND] at hst; omega))
  rw [hacc'] at hprice
  -- Short of the price.
  rcases Nat.lt_or_ge (gas - 43) (sstoreTotalCost TARGET_FORK
    (state.getStorageOriginal msg.currentTarget (U256.toBeBytes key))
    (state.getStorage msg.currentTarget (U256.toBeBytes key)) (loadWord msg.calldata 0 32) access)
    with hlow | hge
  · exact Spec.consequence (price_short_of_sstore (by decide) (by decide) (by code_fact) (by code_fact)
      hacc' hst hlow) (fun _ h => h) (fun evm h => hfault' evm ⟨_, rfl, h⟩ (.inr (by omega)))
  -- Paid for, in a static frame.
  rcases hstatic : msg.isStatic with _ | _
  swap
  · exact Spec.consequence (static_fault_of_sstore (by decide) (by decide) (by code_fact) (by code_fact)
      hstatic hacc' hst hge) (fun _ h => h) (fun evm h => hfault' evm ⟨_, rfl, h⟩ (.inl hstatic))
  -- Paid for, and written.
  obtain ⟨state', hset⟩ := EthLib.Execution.State.TransactionState.exists_setStorage
    (U256.toBeBytes key) (loadWord msg.calldata 0 32)
    (tx := state.recordStorageRead msg.currentTarget (U256.toBeBytes key))
    (by rw [(EthLib.Execution.State.TransactionState.recordStorageRead_reads state _ msg.currentTarget _
      (U256.toBeBytes key) default).1]; exact hacc hstatic)
  refine Spec.seq (sstore (by decide) (by code_fact) (by code_fact) hstatic hacc' hst hge hset) ?_
  refine Spec.consequence (stop (by code_fact) (by code_fact)) (fun _ h => h) (fun evm h => ?_)
  refine hok evm state' _ hset hstatic
    ⟨by simp only [CALL_STIPEND] at hst; omega, by simp only [CALL_STIPEND] at hst; omega, ?_⟩
    (h.2.2.2.1 ▸ h)
  rw [h.2.2.2.1, hprice, Nat.sub_sub]

end Eip2935BlockHashVerify.Proofs.Eip2935BlockHash
