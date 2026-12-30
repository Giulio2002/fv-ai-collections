import Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot
import EthLib.Execution.Proofs.Blocks.Unfold
import EthLib.Execution.Proofs.Transactions.StorageInvariant

/-!
# Project-Wide System Specification (`Eip4788BeaconRootVerify.Spec.System`)

Ties the one contract of `eip4788-beacon-root` to the protocol around it. The statements come from
`docs/SPEC.md` and `docs/THREAT_MODEL.md` alone.

STRICT RULE: `Spec/` modules MUST NEVER import the proof modules of this package.

## The system

There is one enrolled contract, and it makes no external call. So there is no external code whose
behavior a proof must assume. The boundary is on the other side, and has three parts:

* **The protocol** calls the contract once per block, as `SYSTEM_ADDRESS` (A-1). `beaconCall` is
  that call, exactly as EthLib's block processing makes it (`startSystemCalls_eq`).
* **Users** run any transaction, which may reach the contract through any other contract.
* **Other system contracts**, such as the one of EIP-2935, are called by the protocol as well. Their
  code is not enrolled, so nothing is assumed about it.

| Obligation                         | Requirements   | What it says                             |
|------------------------------------|----------------|------------------------------------------|
| `protocol_call_stores_root`        | F-1            | the protocol's call always stores a root |
| `user_transaction_cannot_write`    | I-1            | no user transaction writes here (T-1)    |
| `other_system_call_cannot_write`   | I-1            | no other system call writes here         |
| `end_to_end_storage`               | I-1, I-2       | the storage is a function of the blocks  |
| `end_to_end_correct_answer`        | F-2, I-3, I-4  | a lookup returns the right 32 bytes      |
| `end_to_end_available`             | F-2, I-3       | a recent root can be read                |
| `non_vacuous`                      | F-1, F-2       | the hypotheses hold in a concrete world  |
-/

namespace Eip4788BeaconRootVerify.Spec.System

open EthLib.Base (Fork U256 Address Hash32)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts (TX_MAX_GAS_LIMIT)
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (BlockState EMPTY_CODE_HASH TransactionState)
open EthLib.Execution.Blocks (BEACON_ROOTS_CONTRACT BodyState HISTORY_STORAGE_CONTRACT
  SystemCallOutput startSystemCalls startSystemCalls_unfold systemCall systemMessage systemSubstate)
open EthLib.Execution.Transactions (CallAll CallApart Included Transaction TransactionAll
  TransactionApart TransactionOutput processTransaction)
open Eip4788BeaconRootVerify.Evm
open Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot

/-- Number of contracts enrolled in `eip4788-beacon-root`. -/
def CONTRACT_COUNT : Nat := 1

/-- Project-wide bytecode deployment predicate: each enrolled address holds its pinned `CODE`. -/
def SystemDeployed (state : TransactionState) : Prop :=
  HoldsCode DEPLOYED_ADDRESS CODE state

/-! ## 1. The protocol's call -/

/-- EIP-4788 is active at the target fork. -/
theorem dencun_le_target : Fork.dencun ≤ TARGET_FORK := by decide

/-- The root that the protocol supplies in a block: the root of its *parent* beacon block (Q-1). -/
def parentRoot (env : BlockEnvironment TARGET_FORK) : Hash32 :=
  env.parentBeaconBlockRoot dencun_le_target

/-- The 32 bytes of a root, as calldata and as return data. -/
def rootBytes (root : Hash32) : ByteArray := ⟨root.toArray⟩

/-- The word that the 32 bytes of a root write, the first byte the most significant. -/
def rootWord (root : Hash32) : U256 := U256.fromBeBytes root

/-- The call that the protocol makes to the contract at the start of a block (A-1).

It is EthLib's system call: the caller is `SYSTEM_ADDRESS`, the gas is 30,000,000, the value is 0,
and the calldata is the parent beacon block root. -/
def beaconCall (env : BlockEnvironment TARGET_FORK) (block : BlockState) :
    Except EvmError SystemCallOutput :=
  systemCall env block BEACON_ROOTS_CONTRACT.address (rootBytes (parentRoot env))

/-- The enrolled address is the one that the protocol calls. -/
theorem deployed_address_eq : BEACON_ROOTS_CONTRACT.address = DEPLOYED_ADDRESS := rfl

/-- Every block starts with `beaconCall`, before any transaction (A-1).

This is EthLib's own block processing. The next call goes to the contract of EIP-2935. -/
theorem startSystemCalls_eq (env : BlockEnvironment TARGET_FORK) (parentHash : Hash32)
    (body : BodyState) :
    startSystemCalls env parentHash body = (do
      let out ← beaconCall env body.blockState
      let body ← (body.joinCall out.postState).mapError .state
      let out ← systemCall env body.blockState HISTORY_STORAGE_CONTRACT.address
        ⟨parentHash.toArray⟩
      (body.joinCall out.postState).mapError .state) := by
  rw [startSystemCalls_unfold]
  rfl

/-- The word that F-1 reads from the protocol's calldata is the word of the root. -/
theorem calldataHead_rootBytes (root : Hash32) : calldataHead (rootBytes root) = rootWord root := by
  have h : rootBytes root = wordBytes (rootWord root) := by
    simp [rootBytes, rootWord, wordBytes, U256.toBeBytes_fromBeBytes]
  rw [h, calldataHead_wordBytes]

/-- The bytes that F-2 returns for the word of a root are the bytes of the root. -/
theorem wordBytes_rootWord (root : Hash32) : wordBytes (rootWord root) = rootBytes root := by
  simp [rootBytes, rootWord, wordBytes, U256.toBeBytes_fromBeBytes]

/-- **The protocol's call always stores the root.** (F-1, under A-1)

Take any block, on any block state in which the contract is deployed. The call of the protocol runs
to its end, succeeds, and returns no data. The block state after it has the pair
`(timestamp, parent beacon block root)` in the contract's storage, and no other change there. The
contract is still deployed.

There is no hypothesis on gas, because EthLib gives the call the 30,000,000 gas of EIP-4788. -/
def protocol_call_stores_root : Prop :=
  ∀ (env : BlockEnvironment TARGET_FORK) (block : BlockState),
    SystemDeployed (.ofBlock block) →
    ∃ out, beaconCall env block = .ok out ∧
      out.error = none ∧ out.returnData = .empty ∧
      SystemDeployed (.ofBlock out.block) ∧
      ∀ slot, storageOf (.ofBlock out.block) DEPLOYED_ADDRESS slot =
        setPair env.timestamp (rootWord (parentRoot env))
          (storageOf (.ofBlock block) DEPLOYED_ADDRESS) slot

/-! ## 2. Everyone else -/

/-- A-1 for one frame: `SYSTEM_ADDRESS` is not the caller of a frame that runs at the contract. -/
def NotCalledBySystem (frame : Evm TARGET_FORK Nat) : Prop :=
  frame.message.currentTarget = DEPLOYED_ADDRESS → frame.message.caller ≠ SYSTEM_ADDRESS

/-- What is assumed about a user transaction.

It may otherwise do anything: call the contract through any contract, at any depth, with any
calldata, value and gas, create and destroy contracts, and set delegations. -/
structure UserTransaction (env : BlockEnvironment TARGET_FORK) (block : BlockState)
    (included : Included) (tx : Transaction) (out : TransactionOutput) : Prop where
  /-- A-1: no user transaction can have `SYSTEM_ADDRESS` as the caller of the contract.

  Nobody holds the key of that address, and it has no code. -/
  notSystem : TransactionAll Nat NotCalledBySystem env block included tx out
  /-- The transaction deploys no code with the Keccak-256 hash of `CODE` that differs from `CODE`.

  A state finds code by its hash, so a collision of Keccak-256 would replace the contract's code. -/
  noCollision : TransactionApart CODE env block included tx out

/-- What is assumed about a system call to another contract, such as the one of EIP-2935.

These are the conditions of `UserTransaction`. They say nothing else about the code that runs. -/
structure OtherSystemCall (env : BlockEnvironment TARGET_FORK) (block : BlockState)
    (target : Address) (calldata : ByteArray) : Prop where
  /-- `SYSTEM_ADDRESS` is not the caller of a frame at the contract, so `target` is another one. -/
  notSystem : CallAll (Meter := Nat) NotCalledBySystem env.chainId.toNat
    (systemMessage env target calldata) (.ofBlock block) (systemSubstate env target) [] ∅
  /-- The call deploys no code that collides with `CODE` under Keccak-256. -/
  noCollision : CallApart (Meter := Nat) CODE env.chainId.toNat
    (systemMessage env target calldata) (.ofBlock block) (systemSubstate env target) [] ∅

/-- **No user transaction writes the contract's storage.** (I-1, T-1)

Take any transaction that EthLib runs to its end, with success or with failure. Afterwards every
slot of the contract holds the word it held before, and the contract still holds its code. So no
user can forge, change or erase a root. -/
def user_transaction_cannot_write : Prop :=
  ∀ (env : BlockEnvironment TARGET_FORK) (block : BlockState) (included : Included)
    (tx : Transaction) (out : TransactionOutput),
    SystemDeployed (.ofBlock block) →
    processTransaction env block included tx = .ok out →
    UserTransaction env block included tx out →
    SystemDeployed (.ofBlock out.block) ∧ SameStorage (.ofBlock block) (.ofBlock out.block)

/-- **No other system call writes the contract's storage.** (I-1)

The protocol also calls other contracts as `SYSTEM_ADDRESS`. Whatever their code does, it changes no
slot of this contract, and keeps its code. -/
def other_system_call_cannot_write : Prop :=
  ∀ (env : BlockEnvironment TARGET_FORK) (block : BlockState) (target : Address)
    (calldata : ByteArray) (out : SystemCallOutput),
    SystemDeployed (.ofBlock block) →
    systemCall env block target calldata = .ok out →
    OtherSystemCall env block target calldata →
    SystemDeployed (.ofBlock out.block) ∧ SameStorage (.ofBlock block) (.ofBlock out.block)

/-! ## 3. The chain -/

/-- `ChainRun blocks state`: a chain can reach the block state `state`.

`blocks` lists the blocks whose start the chain has run since the contract was deployed, the newest
first. The run starts at a deployed contract with empty storage. Each step is a step of EthLib's
block processing. The run fixes no order and no number of steps, and it assumes nothing about the
timestamps, so it covers every real chain. -/
inductive ChainRun : List (BlockEnvironment TARGET_FORK) → BlockState → Prop where
  /-- The contract is deployed, and its storage is empty. -/
  | deployed {state : BlockState} :
      SystemDeployed (.ofBlock state) →
      (∀ slot, storageOf (.ofBlock state) DEPLOYED_ADDRESS slot = 0) →
      ChainRun [] state
  /-- A block starts: the protocol calls the contract with the parent beacon block root. -/
  | blockStart {blocks : List (BlockEnvironment TARGET_FORK)} {state : BlockState}
      {env : BlockEnvironment TARGET_FORK} {out : SystemCallOutput} :
      ChainRun blocks state →
      beaconCall env state = .ok out →
      ChainRun (env :: blocks) out.block
  /-- A user transaction runs. -/
  | transaction {blocks : List (BlockEnvironment TARGET_FORK)} {state : BlockState}
      {env : BlockEnvironment TARGET_FORK} {included : Included} {tx : Transaction}
      {out : TransactionOutput} :
      ChainRun blocks state →
      processTransaction env state included tx = .ok out →
      UserTransaction env state included tx out →
      ChainRun blocks out.block
  /-- The protocol calls another system contract. -/
  | systemCall {blocks : List (BlockEnvironment TARGET_FORK)} {state : BlockState}
      {env : BlockEnvironment TARGET_FORK} {target : Address} {calldata : ByteArray}
      {out : SystemCallOutput} :
      ChainRun blocks state →
      systemCall env state target calldata = .ok out →
      OtherSystemCall env state target calldata →
      ChainRun blocks out.block
  /-- Any other change that keeps the contract's code and storage, such as a withdrawal. -/
  | other {blocks : List (BlockEnvironment TARGET_FORK)} {state state' : BlockState} :
      ChainRun blocks state →
      SystemDeployed (.ofBlock state') →
      SameStorage (.ofBlock state) (.ofBlock state') →
      ChainRun blocks state'

/-- The F-1 calls that the blocks made, the newest first. -/
def setCalls (blocks : List (BlockEnvironment TARGET_FORK)) : List SetCall :=
  blocks.map fun env => ⟨env.timestamp, rootWord (parentRoot env)⟩

/-- The latest block with timestamp `t`, if there is one. -/
def latestBlock (blocks : List (BlockEnvironment TARGET_FORK)) (t : U256) :
    Option (BlockEnvironment TARGET_FORK) :=
  blocks.find? fun env => env.timestamp = t

/-- The root of the block `env` is still stored: no later block reused the index of its timestamp.

`recent_within_window` shows what this means with 12-second slots: every block of the last 8,191
slots is recent. -/
def Recent (blocks : List (BlockEnvironment TARGET_FORK)) (env : BlockEnvironment TARGET_FORK) :
    Prop :=
  blocks.find? (fun later => ringIndex later.timestamp = ringIndex env.timestamp) = some env

/-- A-2: the timestamps of the blocks strictly increase. The list has the newest block first. -/
def Increasing (blocks : List (BlockEnvironment TARGET_FORK)) : Prop :=
  blocks.Pairwise fun later earlier => earlier.timestamp.toNat < later.timestamp.toNat

/-- The latest F-1 call at `t` came from the latest block with timestamp `t`. -/
theorem latestRoot_setCalls (blocks : List (BlockEnvironment TARGET_FORK)) (t : U256) :
    latestRoot (setCalls blocks) t =
      (latestBlock blocks t).map fun env => rootWord (parentRoot env) := by
  simp only [latestRoot, setCalls, latestBlock, List.find?_map, Option.map_map]
  rfl

/-- The root of a recent block is unexpired. -/
theorem unexpired_of_recent {blocks : List (BlockEnvironment TARGET_FORK)}
    {env : BlockEnvironment TARGET_FORK} (h : Recent blocks env) :
    Unexpired (setCalls blocks) env.timestamp (rootWord (parentRoot env)) := by
  simp only [Unexpired, setCalls, List.find?_map]
  exact congrArg (Option.map fun env => (⟨env.timestamp, rootWord (parentRoot env)⟩ : SetCall)) h

/-- Under A-2, the latest block with a timestamp is the only one, so "latest" adds nothing. -/
theorem latestBlock_of_increasing {blocks : List (BlockEnvironment TARGET_FORK)}
    (increasing : Increasing blocks) {env : BlockEnvironment TARGET_FORK} (mem : env ∈ blocks) :
    latestBlock blocks env.timestamp = some env := by
  induction blocks with
  | nil => cases mem
  | cons newest older ih =>
    obtain ⟨newer, rest⟩ := List.pairwise_cons.mp increasing
    rcases List.mem_cons.mp mem with rfl | mem
    · simp [latestBlock]
    · have ne : newest.timestamp ≠ env.timestamp := fun same =>
        absurd (newer env mem) (by rw [same]; exact Nat.lt_irrefl _)
      have := ih rest mem
      simpa [latestBlock, List.find?_cons, ne] using this

/-- Retention (Q-3): with 12-second slots, a block stays recent for 8,191 slots.

Let each later block be `12 * j` seconds later, with `0 < j < 8191`. Missed slots may leave gaps. -/
theorem recent_within_window {later earlier : List (BlockEnvironment TARGET_FORK)}
    {env : BlockEnvironment TARGET_FORK}
    (window : ∀ block ∈ later, ∃ j, 0 < j ∧ j < RING_SIZE ∧
      block.timestamp.toNat = env.timestamp.toNat + 12 * j) :
    Recent (later ++ env :: earlier) env := by
  have fresh : ∀ block ∈ later, ringIndex block.timestamp ≠ ringIndex env.timestamp := by
    intro block mem same
    obtain ⟨j, hpos, hlt, htime⟩ := window block mem
    simp only [ringIndex, RING_SIZE] at same hlt
    omega
  have none : later.find?
      (fun block => decide (ringIndex block.timestamp = ringIndex env.timestamp)) = none := by
    simpa using fresh
  simp [Recent, List.find?_append, none]

/-- **The storage is a function of the blocks.** (I-1, I-2)

On every chain, the contract's storage is exactly what the protocol's calls wrote, one pair for each
block, from empty storage. No transaction and no other call left a trace in it. Each stored
timestamp stands beside the root of the latest block with that timestamp. -/
def end_to_end_storage : Prop :=
  ∀ (blocks : List (BlockEnvironment TARGET_FORK)) (state : BlockState), ChainRun blocks state →
    SystemDeployed (.ofBlock state) ∧
      (∀ slot, storageOf (.ofBlock state) DEPLOYED_ADDRESS slot = replay (setCalls blocks) slot) ∧
      Paired (setCalls blocks) (storageOf (.ofBlock state) DEPLOYED_ADDRESS)

/-- **A lookup returns the right root.** (F-2, I-3, I-4, against T-1, T-2 and T-3)

Take any chain, and any call to the contract by a caller other than `SYSTEM_ADDRESS`. The call may
come at any point of a transaction: `now` is any state whose contract has the code and the storage
of the block state, which no transaction can change (`user_transaction_cannot_write`).

If the call succeeds, its calldata is 32 bytes that encode some `t ≠ 0`, the chain has a block with
timestamp `t`, and the output is exactly the 32 bytes of the parent beacon block root that the
protocol supplied in the latest such block. Under A-2 that block is the only one
(`latestBlock_of_increasing`). -/
def end_to_end_correct_answer : Prop :=
  ∀ (blocks : List (BlockEnvironment TARGET_FORK)) (state : BlockState), ChainRun blocks state →
    ∀ (now : TransactionState), SystemDeployed now → SameStorage (.ofBlock state) now →
      ∀ (msg : Message TARGET_FORK) (sub : Substate) (ended),
        RunsContract msg →
        msg.caller ≠ SYSTEM_ADDRESS →
        msg.calldata.size < 2 ^ 256 →
        processMessage (Meter := Nat) TARGET_FORK msg now sub = .ok ended →
        ended.val.error = none →
        ∃ t, t ≠ 0 ∧ msg.calldata = wordBytes t ∧
          ∃ env, latestBlock blocks t = some env ∧ ended.val.output = rootBytes (parentRoot env)

/-- **A recent root can be read.** (F-2, I-3, the High severity of the threat model)

Take any chain and any recent block of it with a non-zero timestamp (A-2). A call that asks for that
timestamp, by any caller other than `SYSTEM_ADDRESS`, with enough gas and with any value that it can
pay, returns the 32 bytes of the parent beacon block root that the protocol supplied in that
block. -/
def end_to_end_available : Prop :=
  ∃ minGas, minGas ≤ TX_MAX_GAS_LIMIT ∧
    ∀ (blocks : List (BlockEnvironment TARGET_FORK)) (state : BlockState), ChainRun blocks state →
      ∀ (env : BlockEnvironment TARGET_FORK), env.timestamp ≠ 0 → Recent blocks env →
        ∀ (now : TransactionState), SystemDeployed now → SameStorage (.ofBlock state) now →
          ∀ (msg : Message TARGET_FORK) (sub : Substate),
            RunsContract msg →
            msg.caller ≠ SYSTEM_ADDRESS →
            msg.calldata = wordBytes env.timestamp →
            ValuePaid msg now →
            minGas ≤ msg.gas → msg.gas < 2 ^ 256 →
            ∃ ended, processMessage (Meter := Nat) TARGET_FORK msg now sub = .ok ended ∧
              ended.val.error = none ∧ ended.val.output = rootBytes (parentRoot env)

/-! ## 4. The hypotheses can hold -/

/-- A world with one account, the contract, with code `code` of hash `hash` and empty storage. -/
def worldOf (hash : Hash32) (code : ByteArray) : BlockState where
  preState :=
    { accounts := (∅ : Std.ExtTreeMap Address EthLib.Execution.State.Account).insert
        DEPLOYED_ADDRESS { nonce := 1, balance := 0, codeHash := hash }
      storage := ∅
      code := (∅ : Std.ExtTreeMap Hash32 ByteArray).insert hash code }
  accountWrites := ∅
  storageWrites := ∅
  codeWrites := ∅
  storageClears := ∅

/-- The world in which the contract was just deployed with the code `code`. -/
def freshWorld (code : ByteArray) : BlockState := worldOf (keccak256 code) code

/-- The contract holds its code in the fresh world, unless its hash is that of the empty code. -/
theorem holdsCode_freshWorld {code : ByteArray} (h : keccak256 code ≠ EMPTY_CODE_HASH) :
    HoldsCode DEPLOYED_ADDRESS code (.ofBlock (freshWorld code)) := by
  have account (hash : Hash32) :
      ((TransactionState.ofBlock (worldOf hash code)).getAccount DEPLOYED_ADDRESS).codeHash =
        hash := by
    simp [worldOf, TransactionState.ofBlock, TransactionState.getAccount,
      TransactionState.getAccountOptional, EthLib.Execution.State.State.getAccountOptional]
  have found (hash : Hash32) (hne : hash ≠ EMPTY_CODE_HASH) :
      (TransactionState.ofBlock (worldOf hash code)).getCode hash = .ok code := by
    simp [worldOf, TransactionState.ofBlock, TransactionState.getCode,
      EthLib.Execution.State.State.getCode, hne]
  exact ⟨account _, found _ h⟩

/-- The storage of the contract is empty in the fresh world. -/
theorem storageOf_freshWorld (code : ByteArray) (slot : U256) :
    storageOf (.ofBlock (freshWorld code)) DEPLOYED_ADDRESS slot = 0 := by
  simp [freshWorld, worldOf, storageOf, TransactionState.ofBlock, TransactionState.getStorage,
    EthLib.Execution.State.StorageMap.slot, EthLib.Execution.State.State.getStorage]

/-- **The specification is not vacuous.** (F-1, F-2)

A concrete world exists in which the contract is deployed with empty storage. In it, the protocol
stores the root of a block, and two calls by an ordinary caller then get the two answers of F-2:

* a lookup of the timestamp of the block returns the 32 bytes of the root;
* a lookup of the timestamp 8,191 seconds later, which has the same index, reverts (T-3).

`freshWorld CODE` is such a world, once the hash of `CODE` is known to differ from the hash of the
empty code. -/
def non_vacuous : Prop :=
  ∃ (genesis : BlockState) (env : BlockEnvironment TARGET_FORK) (stored : SystemCallOutput),
    SystemDeployed (.ofBlock genesis) ∧
    (∀ slot, storageOf (.ofBlock genesis) DEPLOYED_ADDRESS slot = 0) ∧
    beaconCall env genesis = .ok stored ∧
    (∃ msg ended, RunsContract msg ∧ msg.caller ≠ SYSTEM_ADDRESS ∧
      msg.calldata = wordBytes env.timestamp ∧
      processMessage (Meter := Nat) TARGET_FORK msg (.ofBlock stored.block) .empty = .ok ended ∧
      ended.val.error = none ∧ ended.val.output = rootBytes (parentRoot env)) ∧
    (∃ msg ended, RunsContract msg ∧ msg.caller ≠ SYSTEM_ADDRESS ∧
      msg.calldata = wordBytes (env.timestamp + 8191) ∧
      ringIndex (env.timestamp + 8191) = ringIndex env.timestamp ∧
      processMessage (Meter := Nat) TARGET_FORK msg (.ofBlock stored.block) .empty = .ok ended ∧
      ended.val.error = some .revert ∧ ended.val.output = .empty)

end Eip4788BeaconRootVerify.Spec.System
