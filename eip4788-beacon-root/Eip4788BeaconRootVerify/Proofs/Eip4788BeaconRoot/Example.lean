import Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Set
import Eip4788BeaconRootVerify.Spec.System

/-!
# Concrete worlds and calls

The witnesses of the findings and of the gas floors run in these. `pairWorld` is the fresh world of
the specification, in which one account also holds one pair. `callOf` is a plain call.
-/

namespace Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Example

open EthLib.Base (Fork U256 Address Bytes32 Hash32)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State (BlockState EMPTY_CODE_HASH TransactionState)
open Eip4788BeaconRootVerify.Evm
open Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.System
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Rules
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Get
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Set

/-! ## Worlds -/

/-- The storage that holds the pair `(time, root)` in its two slots, and nothing else. -/
def pairStorage (time root : U256) : Std.ExtTreeMap Bytes32 U256 :=
  ((∅ : Std.ExtTreeMap Bytes32 U256).insert (rootSlot (ringIndex time)).toBeBytes root).insert
    (tsSlot (ringIndex time)).toBeBytes time

/-- The world of a contract that was just deployed, in which the account `own` holds one pair.

For `own = DEPLOYED_ADDRESS`, the contract itself holds the pair. -/
def pairWorld (own : Address) (time root : U256) : BlockState :=
  { freshWorld CODE with
    preState := { (freshWorld CODE).preState with
      storage := (∅ : Std.ExtTreeMap Address (Std.ExtTreeMap Bytes32 U256)).insert own
        (pairStorage time root) } }

/-- The contract is deployed in every such world. -/
theorem deployed_pairWorld (own : Address) (time root : U256) :
    HoldsCode DEPLOYED_ADDRESS CODE (.ofBlock (pairWorld own time root)) :=
  holdsCode_freshWorld codeHyp.hash_ne

theorem slot_pairStorage (time root slot : U256) :
    ((pairStorage time root)[slot.toBeBytes]?).getD 0 =
      setPair time root (fun _ => 0) slot := by
  unfold pairStorage setPair
  by_cases h1 : slot = tsSlot (ringIndex time)
  · subst h1; simp
  · have n1 : (tsSlot (ringIndex time)).toBeBytes ≠ slot.toBeBytes :=
      fun e => h1 (U256.toBeBytes_inj e).symm
    by_cases h2 : slot = rootSlot (ringIndex time)
    · subst h2
      simp [Std.ExtTreeMap.getElem_insert, n1, h1]
    · have n2 : (rootSlot (ringIndex time)).toBeBytes ≠ slot.toBeBytes :=
        fun e => h2 (U256.toBeBytes_inj e).symm
      simp [n1, n2, h1, h2]

/-- The account `own` holds exactly the pair. -/
theorem storageOf_pairWorld (own : Address) (time root slot : U256) :
    storageOf (.ofBlock (pairWorld own time root)) own slot =
      setPair time root (fun _ => 0) slot := by
  rw [← slot_pairStorage]
  simp [pairWorld, freshWorld, worldOf, storageOf, TransactionState.ofBlock,
    TransactionState.getStorage, EthLib.Execution.State.StorageMap.slot,
    EthLib.Execution.State.State.getStorage]

/-- Every other account holds only zeros. -/
theorem storageOf_pairWorld_of_ne {own other : Address} (h : other ≠ own) (time root slot : U256) :
    storageOf (.ofBlock (pairWorld own time root)) other slot = 0 := by
  simp [pairWorld, freshWorld, worldOf, storageOf, TransactionState.ofBlock,
    TransactionState.getStorage, EthLib.Execution.State.StorageMap.slot,
    EthLib.Execution.State.State.getStorage, h.symm]

/-- At the start of a transaction, the original word of a slot is its current word. -/
theorem original_eq (block : BlockState) (own : Address) (key : Bytes32) :
    (TransactionState.ofBlock block).getStorageOriginal own key =
      (TransactionState.ofBlock block).getStorage own key := by
  simp [TransactionState.ofBlock, TransactionState.getStorageOriginal, TransactionState.getStorage,
    EthLib.Execution.State.StorageMap.slot]

/-- No key is accessed in the empty substate. -/
theorem not_accessed_empty (address : Address) (key : Bytes32) :
    ¬Accessed .empty address key := by
  simp [Accessed, Substate.empty]

/-! ## Calls -/

/-- A block with the timestamp `time` and the parent beacon block root `root`. -/
def envOf (time : U256) (root : Hash32) : BlockEnvironment TARGET_FORK :=
  { chainId := 1, coinbase := Address.ofNat 0, number := 1, gasLimit := 60000000,
    timestamp := time, difficulty := 0, blockHashes := [], baseFeePerGas := fun _ => 1,
    prevRandao := fun _ => U256.toBeBytes 0, excessBlobGas := fun _ => 0,
    parentBeaconBlockRoot := fun _ => root, slotNumber := fun _ => 0 }

/-- An ordinary account. -/
abbrev USER : Address := Address.ofNat 0xa11ce

/-- A call from `caller` to the contract, with no value, as `CALL` makes it. -/
def callOf (env : BlockEnvironment TARGET_FORK) (caller : Address) (gas : Nat)
    (calldata : ByteArray) : Message TARGET_FORK :=
  { blockEnv := env,
    txEnv := { origin := USER, gasPrice := 1, blobVersionedHashes := fun _ => [] },
    caller, target := some DEPLOYED_ADDRESS, currentTarget := DEPLOYED_ADDRESS, gas, value := 0,
    calldata, codeAddress := some DEPLOYED_ADDRESS, code := CODE, depth := 1,
    shouldTransferValue := true, isStatic := false, disablePrecompiles := false }

theorem callOf_runs (env : BlockEnvironment TARGET_FORK) (caller : Address) (gas : Nat)
    (calldata : ByteArray) : RunsContract (callOf env caller gas calldata) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem user_ne_system : USER ≠ SYSTEM_ADDRESS := by decide +kernel

/-- Two specifications of one start are about its one end. -/
theorem both_end {msg : Message TARGET_FORK} {state : TransactionState} {sub : Substate}
    {Q Q' : Evm TARGET_FORK Nat → Prop} (hcode : msg.code = CODE)
    (h : Spec TARGET_FORK (Start msg msg.gas state sub) Q)
    (h' : Spec TARGET_FORK (Start msg msg.gas state sub) Q') : ∃ evm, Q evm ∧ Q' evm := by
  obtain ⟨e, r, q⟩ := h.runFrame (bound := msg.gas)
    (runChild := processRunner TARGET_FORK msg.gas) (at_startFrame hcode state sub) (Nat.le_refl _)
  obtain ⟨e', r', q'⟩ := h'.runFrame (bound := msg.gas)
    (runChild := processRunner TARGET_FORK msg.gas) (at_startFrame hcode state sub) (Nat.le_refl _)
  rw [r] at r'
  cases r'
  exact ⟨e, q, q'⟩

end Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Example
