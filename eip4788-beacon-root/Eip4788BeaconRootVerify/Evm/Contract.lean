import EthLib.Execution.Proofs.Evm.Call.StorageInvariant
import EthLib.Execution.Proofs.Evm.Logic
import EthLib.Execution.Proofs.Evm.Logic.Steps
import EthLib.Execution.Proofs.Evm.Logic.Slots
import EthLib.Execution.Proofs.Evm.Logic.RunsOk
import EthLib.Execution.Proofs.Evm.Logic.MeterRun
import EthLib.Execution.Proofs.State.CodeAvailability
import EthLib.Execution.Evm.Instructions.Keccak
import EthLib.Execution.Evm.Instructions.MemoryData

/-!
# Reusable Ethereum Smart-Contract Proof Library (`Eip4788BeaconRootVerify.Evm.Contract`)
-/

namespace Eip4788BeaconRootVerify.Evm

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

/-- Target EVM fork configured in `project.yaml`. -/
abbrev TARGET_FORK : Fork := .fusaka

/-- Storage word at `slot` of contract `target` in `state`. -/
def storageOf (state : TransactionState) (target : Address) (slot : U256) : U256 :=
  state.getStorage target (U256.toBeBytes slot)

/-- Solidity mapping slot `keccak256(abi.encode(key, baseSlot))`. -/
def mappingSlot (baseSlot key : U256) : U256 :=
  keccak (wordBytes key ++ wordBytes baseSlot)

/-- Solidity address-keyed mapping slot `keccak256(abi.encode(addr, baseSlot))`. -/
def addrMappingSlot (baseSlot : U256) (addr : Address) : U256 :=
  mappingSlot baseSlot addr.toU256

/-- Solidity nested mapping slot `keccak256(abi.encode(k2, keccak256(abi.encode(k1, baseSlot))))`. -/
def nestedMappingSlot (baseSlot k1 k2 : U256) : U256 :=
  mappingSlot (mappingSlot baseSlot k1) k2

/-- `post` has storage `store` at `target` and preserves all other accounts, storage, and code. -/
def WritesStorage (target : Address) (store : U256 → U256) (S post : TransactionState) : Prop :=
  (∀ slot, storageOf post target slot = store slot) ∧
    (∀ other key, other ≠ target → post.getStorage other key = S.getStorage other key) ∧
    (∀ other, post.getAccountOptional other = S.getAccountOptional other) ∧
    ∀ codeHash, post.getCode codeHash = S.getCode codeHash

theorem WritesStorage.refl (target : Address) (S : TransactionState) :
    WritesStorage target (storageOf S target) S S :=
  ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem WritesStorage.trans {target : Address} {f g : U256 → U256}
    {S S' S'' : TransactionState}
    (h1 : WritesStorage target f S S') (h2 : WritesStorage target g S' S'') :
    WritesStorage target g S S'' :=
  ⟨h2.1, fun o k hne => (h2.2.1 o k hne).trans (h1.2.1 o k hne),
    fun o => (h2.2.2.1 o).trans (h1.2.2.1 o), fun c => (h2.2.2.2 c).trans (h1.2.2.2 c)⟩

/-- First 32 bytes of `calldata`, big-endian, zero-padded past the end (`CALLDATALOAD 0`). -/
def calldataHead (calldata : ByteArray) : U256 := loadWord calldata 0 32

/-- Top 4-byte Solidity function selector (`CALLDATALOAD 0 >>> 224`). -/
def calldataSelector (calldata : ByteArray) : U256 :=
  bitwiseShr (BitVec.ofNat 256 224) (calldataHead calldata)

/-- ABI argument word `idx` (0-indexed) starting after the 4-byte selector (`4 + 32 * idx`). -/
def calldataWord (calldata : ByteArray) (idx : Nat) : U256 :=
  loadWord calldata (4 + 32 * idx) 32

/-- Stopped frame that reverted and left state equivalent to `base`. -/
def Reverts {fork : Fork} (base : TransactionState) (evm : Evm fork Nat) : Prop :=
  TransactionState.ReadsAs evm.state base ∧ evm.error = some .revert

/-- Stopped frame that succeeded with empty return data. -/
def ReturnsEmpty {fork : Fork} (evm : Evm fork Nat) : Prop :=
  evm.error = none ∧ evm.output = .empty

/-- Stopped frame that succeeded and returned the 32-byte big-endian encoding of `word`. -/
def ReturnsWord {fork : Fork} (word : U256) (evm : Evm fork Nat) : Prop :=
  evm.error = none ∧ evm.output = wordBytes word

/-- Stopped frame that left state equivalent to `base` and preserved all state-mutating
`Substate` fields (`logs`, `simulatedLogs`, `accountsToDelete`, `touchedAccounts`, `refundCounter`). -/
def ReadOnly {fork : Fork} (base : TransactionState) (baseSub : Substate) (evm : Evm fork Nat) : Prop :=
  TransactionState.ReadsAs evm.state base ∧
    evm.substate.logs = baseSub.logs ∧
    evm.substate.simulatedLogs = baseSub.simulatedLogs ∧
    evm.substate.accountsToDelete = baseSub.accountsToDelete ∧
    evm.substate.touchedAccounts = baseSub.touchedAccounts ∧
    evm.substate.refundCounter = baseSub.refundCounter

/-- Any EthLib `Spec` whose postcondition implies `Inv evm.state` preserves `Inv` on every `runFrame`. -/
theorem Spec.preservesInvariant {fork : Fork} {P Q : Evm fork Nat → Prop}
    {Inv : TransactionState → Prop}
    (hspec : Spec fork P Q)
    (hQ : ∀ stopped, Q stopped → Inv stopped.state)
    {bound : Nat} {runChild : MessageRunner fork Nat bound}
    {evm : Evm fork Nat} (hp : P evm) (within : GasMeter.gasHeld evm.gas ≤ bound) :
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok stopped ∧
      Inv stopped.state := by
  obtain ⟨stopped, hrun, hq⟩ := Spec.runFrame hspec hp within (runChild := runChild)
  exact ⟨stopped, hrun, hQ stopped hq⟩

end Eip4788BeaconRootVerify.Evm
