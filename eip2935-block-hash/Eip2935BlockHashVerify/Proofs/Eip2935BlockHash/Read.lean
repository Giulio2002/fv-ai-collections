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

/-- The price of SLOAD for the slot `key`: 2100 when it is cold, 100 when it is warm. -/
def sloadPrice (msg : Message TARGET_FORK) (sub : Substate) (key : U256) : Nat :=
  if AccessKind.of (U256.toBeBytes key) (sub.accessedStorageKeys.getD msg.currentTarget ∅) = .cold
  then 2100 else 100

theorem sloadPrice_bounds (msg : Message TARGET_FORK) (sub : Substate) (key : U256) :
    100 ≤ sloadPrice msg sub key ∧ sloadPrice msg sub key ≤ 2100 := by
  unfold sloadPrice; split <;> omega

/-- The gas that a read needs, which is also what it uses: 47, 79 or 106 to reject, and 125 with the
SLOAD to answer. -/
def readCost (msg : Message TARGET_FORK) (sub : Substate) : Nat :=
  if EthLib.Execution.Evm.sub (BitVec.ofNat 256 msg.calldata.size) 32#256 = 0 then
    if greaterThan (loadWord msg.calldata 0 32)
        (EthLib.Execution.Evm.sub (BitVec.ofNat 256 msg.blockEnv.number) 1#256) = 0 then
      if greaterThan (EthLib.Execution.Evm.sub (BitVec.ofNat 256 msg.blockEnv.number)
          (loadWord msg.calldata 0 32)) 8191#256 = 0 then
        125 + sloadPrice msg sub (mod (loadWord msg.calldata 0 32) 8191#256)
      else 106
    else 79
  else 47

theorem readCost_bounds (msg : Message TARGET_FORK) (sub : Substate) :
    47 ≤ readCost msg sub ∧ readCost msg sub ≤ 2225 := by
  have := sloadPrice_bounds msg sub (mod (loadWord msg.calldata 0 32) 8191#256)
  unfold readCost; split <;> (try split) <;> (try split) <;> omega

/-- PUSH0 PUSH0 REVERT at 0x43, after the JUMPDEST at 0x42, at any gas. -/
theorem reject_exit {rest : List U256} (hrest : rest.length ≤ 1) {g : Nat}
    {Q : Evm TARGET_FORK Nat → Prop}
    (hfault : ∀ evm, (∃ e, e.aborts = false ∧ Faulted e state sub evm) → g < 5 → Q evm)
    (hreject : ∀ evm, 5 ≤ g → Halted true .empty (g - 5) state sub evm → Q evm) :
    Spec TARGET_FORK (At CODE msg 66 rest .empty g state sub .empty) Q := by
  have hfork : (.shapella : Fork) ≤ TARGET_FORK := by decide
  any_gas g 1 hfault
  any_gas (g - 1) 2 hfault
  any_gas (g - 3) 2 hfault
  refine Spec.consequence (revert (by decide) (by code_fact) (by code_fact)
    (by rw [extendMemory_of_length_eq_zero]; exact Nat.zero_le _)) (fun _ h => h) ?_
  intro evm h
  rw [extendMemory_of_length_eq_zero] at h
  exact hreject evm (by omega) h

/-- PUSH0 MSTORE PUSH1 32 PUSH0 RETURN at 0x3c, after the SLOAD at 0x3b, at any gas. -/
theorem answer_exit {word : U256} {g : Nat} {s : TransactionState} {sub' : Substate}
    {Q : Evm TARGET_FORK Nat → Prop}
    (hfault : ∀ evm, (∃ e, e.aborts = false ∧ Faulted e s sub' evm) → g < 13 → Q evm)
    (hanswer : ∀ evm, 13 ≤ g → Halted false (wordBytes word) (g - 13) s sub' evm → Q evm) :
    Spec TARGET_FORK (At CODE msg 60 [word] .empty g s sub' .empty) Q := by
  have hfork : (.shapella : Fork) ≤ TARGET_FORK := by decide
  any_gas g 2 hfault
  rcases Nat.lt_or_ge (g - 2) 6 with hlow | hge
  · exact Spec.consequence (price_short_of_mstore (by code_fact) (by code_fact)
      (by simp only [ByteArray.size_empty]
          rw [show (0 : U256) = 0 from rfl, extendMemory_word]; omega))
      (fun _ h => h) (fun evm h => hfault evm ⟨_, rfl, h⟩ (by omega))
  refine Spec.seq (mstore (by code_fact) (by code_fact)
    (by simp only [ByteArray.size_empty, extendMemory_word]; omega)) ?_
  rw [ByteArray.size_empty, extendMemory_word]
  dsimp only
  rw [show BitVec.toNat (0 : U256) = 0 from rfl,
    memoryWrite_whole (by rw [size_memoryExtend, size_wordBytes]; rfl)]
  any_gas (g - 2 - (3 + 3)) 3 hfault
  any_gas (g - 11) 2 hfault
  have hle : extendMemory (wordBytes word).size [(0, 32#256)] = ⟨0, 0⟩ :=
    extendMemory_of_le (by rw [size_wordBytes]; decide)
  refine Spec.consequence («return» (by code_fact) (by code_fact)
    (by rw [hle]; exact Nat.zero_le _)) (fun _ h => h) ?_
  intro evm h
  rw [hle] at h
  dsimp only at h
  rw [memoryExtend_zero, show BitVec.toNat (0 : U256) = 0 from rfl,
    show BitVec.toNat (32#256) = (wordBytes word).size by rw [size_wordBytes]; rfl,
    memoryReadBytes_whole] at h
  exact hanswer evm (by omega) h

/-- Every end of a call by anyone but `SYSTEM_ADDRESS`, at any gas. It fails exactly when the gas is
below `readCost`. -/
theorem read_ends (hc : msg.caller ≠ SYSTEM_ADDRESS) (hnum : msg.blockEnv.number < 2 ^ 256)
    {Q : Evm TARGET_FORK Nat → Prop}
    -- An exceptional halt before SLOAD ends keeps the state and the substate.
    (hfault : ∀ evm, (∃ e, e.aborts = false ∧ Faulted e state sub evm) →
      gas < readCost msg sub → Q evm)
    -- The same after SLOAD, which records the read and the access.
    (hfault' : ∀ evm, (∃ e, e.aborts = false ∧ Faulted e
        (state.recordStorageRead msg.currentTarget
          (U256.toBeBytes (mod (loadWord msg.calldata 0 32) 8191#256)))
        (touchSlot msg sub (mod (loadWord msg.calldata 0 32) 8191#256)) evm) →
      gas < readCost msg sub → Q evm)
    -- The calldata is not 32 bytes.
    (hsize : EthLib.Execution.Evm.sub (BitVec.ofNat 256 msg.calldata.size) 32#256 ≠ 0 →
      ∀ evm, Halted true .empty (gas - 47) state sub evm → Q evm)
    -- The block is `NUMBER` or later.
    (hhigh : EthLib.Execution.Evm.sub (BitVec.ofNat 256 msg.calldata.size) 32#256 = 0 →
      greaterThan (loadWord msg.calldata 0 32)
        (EthLib.Execution.Evm.sub (BitVec.ofNat 256 msg.blockEnv.number) 1#256) ≠ 0 →
      ∀ evm, Halted true .empty (gas - 79) state sub evm → Q evm)
    -- The block is more than 8191 blocks old.
    (hold : EthLib.Execution.Evm.sub (BitVec.ofNat 256 msg.calldata.size) 32#256 = 0 →
      greaterThan (loadWord msg.calldata 0 32)
        (EthLib.Execution.Evm.sub (BitVec.ofNat 256 msg.blockEnv.number) 1#256) = 0 →
      greaterThan (EthLib.Execution.Evm.sub (BitVec.ofNat 256 msg.blockEnv.number)
        (loadWord msg.calldata 0 32)) 8191#256 ≠ 0 →
      ∀ evm, Halted true .empty (gas - 106) state sub evm → Q evm)
    -- The block is in the window.
    (hanswer : EthLib.Execution.Evm.sub (BitVec.ofNat 256 msg.calldata.size) 32#256 = 0 →
      greaterThan (loadWord msg.calldata 0 32)
        (EthLib.Execution.Evm.sub (BitVec.ofNat 256 msg.blockEnv.number) 1#256) = 0 →
      greaterThan (EthLib.Execution.Evm.sub (BitVec.ofNat 256 msg.blockEnv.number)
        (loadWord msg.calldata 0 32)) 8191#256 = 0 →
      ∀ evm s, TransactionState.ReadsAs s state →
        125 + sloadPrice msg sub (mod (loadWord msg.calldata 0 32) 8191#256) ≤ gas →
        Halted false
          (wordBytes (state.getStorage msg.currentTarget
            (U256.toBeBytes (mod (loadWord msg.calldata 0 32) 8191#256))))
          (gas - (125 + sloadPrice msg sub (mod (loadWord msg.calldata 0 32) 8191#256))) s (touchSlot msg sub (mod (loadWord msg.calldata 0 32) 8191#256)) evm →
        Q evm) :
    Spec TARGET_FORK (At CODE msg 0 [] .empty gas state sub .empty) Q := by
  have hfork : (.shapella : Fork) ≤ TARGET_FORK := by decide
  have hne := equal_SYSTEM_ADDRESS_of_ne hc
  have hcost := readCost_bounds msg sub
  have hload := sloadPrice_bounds msg sub (mod (loadWord msg.calldata 0 32) 8191#256)
  any_gas gas 2 hfault
  any_gas (gas - 2) 3 hfault
  any_gas (gas - 5) 3 hfault
  any_gas (gas - 8) 3 hfault
  any_gas (gas - 11) 10 hfault
  any_gas (gas - 21) 3 hfault
  any_gas (gas - 24) 2 hfault
  any_gas (gas - 26) 3 hfault
  any_gas (gas - 29) 3 hfault
  by_cases hs : EthLib.Execution.Evm.sub (BitVec.ofNat 256 msg.calldata.size) 32#256 = 0
  swap
  · replace hcost : readCost msg sub = 47 := by simp only [readCost, hs, ↓reduceIte]
    any_gas (gas - 32) 10 hfault
    exact reject_exit (by simp) (fun evm h _ => hfault evm h (by omega))
      (fun evm _ h => hsize hs evm (by rwa [show gas - 42 - 5 = gas - 47 by omega] at h))
  replace hcost : 79 ≤ readCost msg sub := by
    simp only [readCost, hs, ↓reduceIte]; split <;> (try split) <;> omega
  any_gas (gas - 32) 10 hfault
  any_gas (gas - 42) 2 hfault
  any_gas (gas - 44) 3 hfault
  any_gas (gas - 47) 3 hfault
  any_gas (gas - 50) 2 hfault
  any_gas (gas - 52) 3 hfault
  any_gas (gas - 55) 3 hfault
  any_gas (gas - 58) 3 hfault
  any_gas (gas - 61) 3 hfault
  by_cases hg : greaterThan (loadWord msg.calldata 0 32)
      (EthLib.Execution.Evm.sub (BitVec.ofNat 256 msg.blockEnv.number) 1#256) = 0
  swap
  · replace hcost : readCost msg sub = 79 := by simp only [readCost, hs, hg, ↓reduceIte]
    any_gas (gas - 64) 10 hfault
    exact reject_exit (by simp) (fun evm h _ => hfault evm h (by omega))
      (fun evm _ h => hhigh hs hg evm (by rwa [show gas - 74 - 5 = gas - 79 by omega] at h))
  replace hcost : 106 ≤ readCost msg sub := by
    simp only [readCost, hs, hg, ↓reduceIte]; split <;> omega
  any_gas (gas - 64) 10 hfault
  any_gas (gas - 74) 3 hfault
  any_gas (gas - 77) 3 hfault
  any_gas (gas - 80) 2 hfault
  any_gas (gas - 82) 3 hfault
  any_gas (gas - 85) 3 hfault
  any_gas (gas - 88) 3 hfault
  by_cases ho : greaterThan (EthLib.Execution.Evm.sub (BitVec.ofNat 256 msg.blockEnv.number)
      (loadWord msg.calldata 0 32)) 8191#256 = 0
  swap
  · replace hcost : readCost msg sub = 106 := by simp only [readCost, hs, hg, ho, ↓reduceIte]
    any_gas (gas - 91) 10 hfault
    exact reject_exit (by simp) (fun evm h _ => hfault evm h (by omega))
      (fun evm _ h => hold hs hg ho evm (by rwa [show gas - 101 - 5 = gas - 106 by omega] at h))
  replace hcost : readCost msg sub =
      125 + sloadPrice msg sub (mod (loadWord msg.calldata 0 32) 8191#256) := by
    simp only [readCost, hs, hg, ho, ↓reduceIte]
  any_gas (gas - 91) 10 hfault
  any_gas (gas - 101) 3 hfault
  any_gas (gas - 104) 3 hfault
  any_gas (gas - 107) 5 hfault
  -- SLOAD at 0x3b.
  replace hanswer := hanswer hs hg ho
  generalize hk : mod (loadWord msg.calldata 0 32) 8191#256 = key at *
  generalize hacc : AccessKind.of (U256.toBeBytes key)
      (sub.accessedStorageKeys.getD msg.currentTarget ∅) = access
  have hp : sloadPrice msg sub key = if access = .cold then 2100 else 100 := by
    rw [sloadPrice, hacc]
  rcases Nat.lt_or_ge (gas - 112) (if access = .cold then 2100 else 100) with hlow | hge
  · cases access
    · simp only [↓reduceIte] at hlow hp
      refine Spec.consequence (cold_short_of_sload (by decide) (by code_fact) (by code_fact) ?_ hlow)
        (fun _ h => h) (fun evm h => hfault evm ⟨_, rfl, h⟩ (by omega))
      intro hmem
      simp [AccessKind.of, hmem] at hacc
    · simp only [reduceCtorEq, ↓reduceIte] at hlow hp
      exact Spec.consequence (gas_short_of_sload (by code_fact) (by code_fact)
        (Nat.lt_of_lt_of_le hlow (by decide))) (fun _ h => h) (fun evm h => hfault evm h (by omega))
  refine Spec.seq (sload (by decide) (by code_fact) (by code_fact) hacc hge) ?_
  refine answer_exit (fun evm h hg => hfault' evm h (by omega)) (fun evm h13 h => ?_)
  refine hanswer evm (state.recordStorageRead msg.currentTarget (U256.toBeBytes key))
    (TransactionState.ReadsAs.refl _ |>.recordStorageRead _ _) (by rw [hp]; omega) ?_
  rw [hp, show gas - (125 + if access = .cold then 2100 else 100) =
    gas - 112 - (if access = .cold then 2100 else 100) - 13 by omega]
  exact h
end Eip2935BlockHashVerify.Proofs.Eip2935BlockHash
