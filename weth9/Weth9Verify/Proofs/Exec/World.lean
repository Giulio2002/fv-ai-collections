import Weth9Verify.Proofs.Exec.Runtime
import Weth9Verify.Proofs.Exec.Ledger

/-!
# Concrete states with WETH9 (`Weth9Verify.Proofs.Exec.World`)

A state given by its accounts, the storage of WETH9 and the codes. The base case of I-1 uses the
simplest one, and the witnesses use two others.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (Address Bytes32 Hash32 U256)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Evm
open EthLib.Execution.State
open Weth9Verify.Evm
open Weth9Verify.Code.Weth9
open Weth9Verify.Spec.Weth9
open Weth9Verify.Spec.System

/-- A state before any transaction, in which only WETH9 has storage. -/
def world (accounts : Std.ExtTreeMap Address Account) (slots : Std.ExtTreeMap Bytes32 U256)
    (codes : Std.ExtTreeMap Hash32 ByteArray) : TransactionState :=
  .ofBlock
    { preState := { accounts, storage := (∅ : StorageMap).insert WETH slots, code := codes }
      accountWrites := ∅
      storageWrites := ∅
      codeWrites := ∅
      storageClears := ∅ }

section

variable {accounts : Std.ExtTreeMap Address Account} {slots : Std.ExtTreeMap Bytes32 U256}
  {codes : Std.ExtTreeMap Hash32 ByteArray}

theorem account_world (address : Address) :
    (world accounts slots codes).getAccountOptional address = accounts[address]? := by
  unfold world TransactionState.ofBlock TransactionState.getAccountOptional
    State.getAccountOptional
  simp only [Std.ExtTreeMap.getElem?_empty]

theorem storeOf_world (slot : U256) :
    storeOf (world accounts slots codes) slot = (slots[U256.toBeBytes slot]?).getD 0 := by
  unfold storeOf storageOf world TransactionState.ofBlock TransactionState.getStorage State.getStorage
    StorageMap.slot
  simp

theorem code_world (hash : Hash32) (ne : hash ≠ EMPTY_CODE_HASH) {code : ByteArray}
    (found : codes[hash]? = some code) : (world accounts slots codes).getCode hash = .ok code := by
  unfold world TransactionState.ofBlock TransactionState.getCode State.getCode
  simp [ne, found]

end

/-- A block. Nothing below depends on it. -/
def someBlock : BlockEnvironment TARGET_FORK where
  chainId := 1
  coinbase := 0
  number := 0
  gasLimit := 0
  timestamp := 0
  difficulty := 0
  blockHashes := []
  baseFeePerGas := fun _ => 0
  prevRandao := fun _ => Vector.replicate 32 0
  excessBlobGas := fun _ => 0
  parentBeaconBlockRoot := fun _ => Vector.replicate 32 0
  slotNumber := fun _ => 0

/-- A transaction. Nothing below depends on it. -/
def someTransaction : TransactionEnvironment TARGET_FORK where
  origin := 0
  gasPrice := 0
  blobVersionedHashes := fun _ => []

/-- The hash of the code of WETH9. -/
def CODE_HASH : Hash32 := keccak256 CODE

/-- It is not the hash of the empty code. -/
theorem hash_CODE_ne : CODE_HASH ≠ EMPTY_CODE_HASH := by
  intro same
  have : U256.fromBeBytes CODE_HASH = U256.fromBeBytes EMPTY_CODE_HASH := by rw [same]
  have doc : U256.fromBeBytes CODE_HASH = RUNTIME_HASH := i1_documented_runtime_holds.2
  rw [doc] at this
  exact absurd this (by decide +kernel)

/-- The slots that the constructor fills. -/
def METADATA : Std.ExtTreeMap Bytes32 U256 :=
  ((((∅ : Std.ExtTreeMap Bytes32 U256).insert (U256.toBeBytes SLOT_NAME)
    (shortStringWord NAME)).insert (U256.toBeBytes SLOT_SYMBOL) (shortStringWord SYMBOL)).insert
      (U256.toBeBytes SLOT_DECIMALS) DECIMALS)

/-- The account of WETH9 with `wei` wei. -/
def wethAccount (wei : U256) : Account := { nonce := 1, balance := wei, codeHash := CODE_HASH }

/-- WETH9 right after its deployment, alone in the world. -/
def fresh : TransactionState :=
  world ((∅ : Std.ExtTreeMap Address Account).insert WETH (wethAccount 0)) METADATA
    ((∅ : Std.ExtTreeMap Hash32 ByteArray).insert CODE_HASH CODE)

theorem metadata_of_slots {state : TransactionState}
    (holds : ∀ slot ∈ METADATA_SLOTS, storeOf state slot =
      (METADATA[U256.toBeBytes slot]?).getD 0) : MetadataIntact state where
  name := (holds _ (by simp [METADATA_SLOTS])).trans (by
    simp only [METADATA, Std.ExtTreeMap.getElem?_insert]
    decide +kernel)
  symbol := (holds _ (by simp [METADATA_SLOTS])).trans (by
    simp only [METADATA, Std.ExtTreeMap.getElem?_insert]
    decide +kernel)
  decimals := (holds _ (by simp [METADATA_SLOTS])).trans (by
    simp only [METADATA, Std.ExtTreeMap.getElem?_insert]
    decide +kernel)

theorem metadata_other {slot : U256} (other : slot ∉ METADATA_SLOTS) :
    (METADATA[U256.toBeBytes slot]?).getD 0 = 0 := by
  have ne : ∀ s ∈ METADATA_SLOTS, U256.toBeBytes s ≠ U256.toBeBytes slot :=
    fun s mem same => other (EthLib.Base.U256.toBeBytes_inj same ▸ mem)
  simp only [METADATA, Std.ExtTreeMap.getElem?_insert]
  have h₀ := ne SLOT_NAME (by simp [METADATA_SLOTS])
  have h₁ := ne SLOT_SYMBOL (by simp [METADATA_SLOTS])
  have h₂ := ne SLOT_DECIMALS (by simp [METADATA_SLOTS])
  simp [h₀, h₁, h₂]

theorem fresh_deployed : FreshlyDeployed fresh := by
  refine ⟨⟨?_, ?_⟩, metadata_of_slots fun slot _ => storeOf_world slot, fun slot other => ?_⟩
  · unfold TransactionState.getAccount
    rw [fresh, account_world]
    simp only [Std.ExtTreeMap.getElem?_insert_self]
    rfl
  · exact code_world CODE_HASH hash_CODE_ne Std.ExtTreeMap.getElem?_insert_self
  · rw [fresh, storeOf_world]
    exact metadata_other other

/-- **I-1**, the base case. A fresh deployment exists, and in each one `S = 0`. -/
theorem i1_base_case_holds : i1_base_case := by
  refine ⟨⟨fresh, fresh_deployed⟩, fun users state apart ⟨_, _, empty⟩ => ?_⟩
  have none : totalBalance users state = 0 := by
    unfold totalBalance
    refine List.sum_eq_zero_iff_forall_eq_nat.mpr ?_
    intro n mem
    obtain ⟨owner, howner, rfl⟩ := List.mem_map.mp mem
    have zero : storeOf state (balanceSlot owner) = 0 :=
      empty _ (apart.metadata (.balance owner) howner)
    show (storeOf state (balanceSlot owner)).toNat = 0
    rw [zero]
    rfl
  exact ⟨none, by unfold Solvent; rw [none]; exact Nat.zero_le _⟩

end Weth9Verify.Proofs.Exec
