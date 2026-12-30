import Eip2935BlockHashVerify.Spec.Eip2935BlockHash
import EthLib.Execution.Blocks.SystemCall.Call
import EthLib.Execution.Blocks.SystemCall.Contracts
import EthLib.Execution.Proofs.Transactions.StorageInvariant

/-!
# The EIP-2935 block-hash contract on the chain

Written from `docs/SPEC.md` and `docs/THREAT_MODEL.md` alone, without sight of the bytecode.

`Spec/Eip2935BlockHash.lean` specifies one run of the contract. This file specifies what the chain
gets from it:

* the protocol's own call stores the parent hash (F-1, A-1);
* a contract that reads with `STATICCALL`, and enough gas, gets the right word or a clean revert
  (F-2);
* no user transaction changes the contract (I-1);
* over any number of blocks, the storage is the ring buffer of the docs, so a read returns the hash
  of the block it asks for and never that of another block (I-2, I-3).

The same conventions hold: each obligation is a closed `def … : Prop` about `CODE`, and each
`theorem` is already proved.
-/

namespace Eip2935BlockHashVerify.Spec.System

open EthLib.Base (Fork U256 Address Hash32)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Blocks (systemCall)
open EthLib.Execution.Transactions
  (Included Transaction TransactionAll TransactionApart TransactionOutput processTransaction)
open Eip2935BlockHashVerify.Evm
open Eip2935BlockHashVerify.Code.Eip2935BlockHash
open Eip2935BlockHashVerify.Spec.Eip2935BlockHash

/-! ## Deployment -/

/-- Number of contracts enrolled in `eip2935-block-hash`. -/
def CONTRACT_COUNT : Nat := 1

/-- The contract is deployed in `state`: the account at its address holds `CODE`. -/
def SystemDeployed (state : TransactionState) : Prop :=
  HoldsCode DEPLOYED_ADDRESS CODE state

/-- `state` shows the contract as `block` left it: deployed, with the same storage. -/
def ShowsContractOf (block : BlockState) (state : TransactionState) : Prop :=
  SystemDeployed state ∧
    ∀ slot, contractStorage state slot = contractStorage (.ofBlock block) slot

/-- The pinned address is the one that the protocol calls at the start of each block. -/
theorem deployedAddress_eq :
    DEPLOYED_ADDRESS = EthLib.Execution.Blocks.HISTORY_STORAGE_ADDRESS := rfl

/-- The 32 bytes of a block hash. The protocol submits them as calldata, and a read returns them. -/
def hashBytes (hash : Hash32) : ByteArray := ⟨hash.toArray⟩

/-! ## The protocol's call -/

/-- **F-1, as the protocol runs it (A-1).** At the start of a block, EthLib makes this system call
with the hash of the parent block. It always completes and succeeds within the gas that the protocol
gives it, and returns no data. In the block state after it, the hash is in the slot of block
`NUMBER - 1`, and every other word of storage, every account and every code is as before. So the
contract is still deployed. -/
def f1_protocol_call : Prop :=
  ∀ (env : BlockEnvironment TARGET_FORK) (block : BlockState) (parentHash : Hash32),
    SystemDeployed (.ofBlock block) → 1 ≤ env.number → env.number < 2 ^ 256 →
    ∃ out, systemCall env block DEPLOYED_ADDRESS (hashBytes parentHash) = .ok out ∧
      out.error = none ∧ out.returnData = .empty ∧
      WritesStorage DEPLOYED_ADDRESS
        (afterSubmit env.number (U256.fromBeBytes parentHash) (contractStorage (.ofBlock block)))
        (.ofBlock block) (.ofBlock out.block)

/-! ## Reads by other contracts -/

/-- `msg` calls the contract from an account other than `SYSTEM_ADDRESS`, with no value.

`staticCall_externalRead` proves that each `STATICCALL` to the contract sends such a message. The
last condition says that no simulation has moved a precompile, which holds in every block. -/
def ExternalRead (msg : Message TARGET_FORK) (state : TransactionState) : Prop :=
  ContractFrame msg state ∧ msg.caller ≠ SYSTEM_ADDRESS ∧ msg.value = 0 ∧
    msg.codeAddress = some DEPLOYED_ADDRESS ∧ msg.txEnv.precompiles = some

/-- **F-2, as another contract observes it.** With any gas, the whole message completes, changes
nothing and emits no log, and it ends in one of three ways:

* F-2 accepts the calldata, and the message returns the word of the block asked for;
* F-2 rejects the calldata, and the message reverts with no data;
* the message had less gas than `READ_GAS`, and it fails with no data. -/
def f2_external_read : Prop :=
  ∀ (msg : Message TARGET_FORK) (state : TransactionState) (sub : Substate),
    ExternalRead msg state → 1 ≤ msg.blockEnv.number → msg.gas < 2 ^ 256 →
    ∃ ended, processMessage (Meter := Nat) TARGET_FORK msg state sub = .ok ended ∧
      ReadOnly state sub ended.val ∧
      ((Accepted msg.blockEnv.number msg.calldata ∧
          ReturnsWord (answer state msg.calldata) ended.val) ∨
        (Rejected msg.blockEnv.number msg.calldata ∧
          ended.val.error = some .revert ∧ ended.val.output = .empty) ∨
        (msg.gas < READ_GAS ∧ ended.val.error ≠ none ∧ ended.val.output = .empty))

/-! ## User transactions -/

/-- `tx` runs in `env` on `block` with the outcome `out`, as a transaction of a user.

The second condition is A-1: at any call depth, no call to the contract has the caller
`SYSTEM_ADDRESS`. The third says that the transaction exhibits no Keccak-256 collision with `CODE`:
no code that it deploys or delegates to is a different code with the same hash. -/
def UserTransaction (env : BlockEnvironment TARGET_FORK) (block : BlockState) (included : Included)
    (tx : Transaction) (out : TransactionOutput) : Prop :=
  processTransaction env block included tx = .ok out ∧
    TransactionAll Nat (fun frame => frame.message.currentTarget = DEPLOYED_ADDRESS →
      frame.message.caller ≠ SYSTEM_ADDRESS) env block included tx out ∧
    TransactionApart CODE env block included tx out

/-- **I-1, for whole transactions.** Whatever a user transaction does, with any calls, value and
gas, the contract is still deployed after it and no word of its storage has changed (T-1). -/
def i1_transactions_cannot_write : Prop :=
  ∀ (env : BlockEnvironment TARGET_FORK) (block : BlockState) (included : Included)
    (tx : Transaction) (out : TransactionOutput),
    SystemDeployed (.ofBlock block) → UserTransaction env block included tx out →
    ShowsContractOf block (.ofBlock out.block)

/-! ## The reference model -/

/-- The intended storage of the contract in block `b`.

The storage was `start` in block `m`, and each block from `m + 1` to `b` has submitted the hash of
its parent. `hashOf n` is the hash of block `n`. -/
def ring (hashOf : Nat → Hash32) (m : Nat) (start : U256 → U256) : Nat → U256 → U256
  | 0 => start
  | b + 1 =>
    if m ≤ b then afterSubmit (b + 1) (U256.fromBeBytes (hashOf b)) (ring hashOf m start b)
    else start

/-! ## Histories -/

/-- `History hashOf m start b block`: the premise of I-2, up to a point of block `b` where the block
state is `block`.

The contract was deployed in block `m`, with the storage `start`. Since then F-1 has run once in
every block from `m + 1` to `b`, each time with the hash of the parent block. Between those calls,
any user transactions have run. -/
inductive History (hashOf : Nat → Hash32) (m : Nat) (start : U256 → U256) :
    Nat → BlockState → Prop
  /-- The history starts in block `m`, at any point where the contract is deployed. -/
  | start {block : BlockState} (deployed : SystemDeployed (.ofBlock block))
      (storage : ∀ slot, contractStorage (.ofBlock block) slot = start slot) :
      History hashOf m start m block
  /-- Block `b + 1` starts: the protocol submits the hash of block `b`. -/
  | submit {b : Nat} {block : BlockState} {env : BlockEnvironment TARGET_FORK}
      {out : EthLib.Execution.Blocks.SystemCallOutput}
      (before : History hashOf m start b block)
      (number : env.number = b + 1) (bound : b + 1 < 2 ^ 256)
      (call : systemCall env block DEPLOYED_ADDRESS (hashBytes (hashOf b)) = .ok out) :
      History hashOf m start (b + 1) out.block
  /-- A user transaction runs in block `b`. -/
  | transaction {b : Nat} {block : BlockState} {env : BlockEnvironment TARGET_FORK}
      {included : Included} {tx : Transaction} {out : TransactionOutput}
      (before : History hashOf m start b block) (number : env.number = b)
      (user : UserTransaction env block included tx out) :
      History hashOf m start b out.block
  /-- The protocol does anything else that leaves the contract alone, such as a withdrawal or a call
  to another system contract. -/
  | elsewhere {b : Nat} {block block' : BlockState}
      (before : History hashOf m start b block) (alone : ShowsContractOf block (.ofBlock block')) :
      History hashOf m start b block'

/-- `msg` reads the contract in block `b`, from a `state` that shows it as the history left it.

`state` may be a state inside a transaction, where a contract makes the read. -/
def ReadInBlock (b : Nat) (block : BlockState) (msg : Message TARGET_FORK)
    (state : TransactionState) : Prop :=
  ContractFrame msg state ∧ ShowsContractOf block state ∧ msg.caller ≠ SYSTEM_ADDRESS ∧
    msg.blockEnv.number = b ∧ 1 ≤ b

/-! ## I-2: the correct answer -/

/-- **I-2, storage.** At every point of every history, the contract is deployed and its whole
storage is the ring buffer of the reference model.

By `ring_of_window`, no later submission has overwritten the slot of a block of the window. By
`ring_of_unsubmitted`, every slot that no submission has used is untouched. -/
def i2_ring_buffer : Prop :=
  ∀ (hashOf : Nat → Hash32) (m : Nat) (start : U256 → U256) (b : Nat) (block : BlockState),
    History hashOf m start b block →
    SystemDeployed (.ofBlock block) ∧
      ∀ slot, contractStorage (.ofBlock block) slot = ring hashOf m start b slot

/-- **I-2, safety.** With any calldata, value and gas: if a read succeeds, it returns the hash of
the block that its calldata asks for, when that block is `m` or later. -/
def i2_correct_answer : Prop :=
  ∀ (hashOf : Nat → Hash32) (m : Nat) (start : U256 → U256) (b : Nat) (block : BlockState)
    (msg : Message TARGET_FORK) (state : TransactionState) (sub : Substate) (gas : Nat),
    History hashOf m start b block → ReadInBlock b block msg state →
    m ≤ queried msg.calldata →
    Ends msg state sub gas fun evm =>
      evm.error = none → evm.output = hashBytes (hashOf (queried msg.calldata))

/-- **I-2, liveness.** With enough gas, a read of any block of the window from `m` on succeeds and
returns the hash of that block. -/
def i2_window_available : Prop :=
  ∀ (hashOf : Nat → Hash32) (m : Nat) (start : U256 → U256) (b : Nat) (block : BlockState)
    (msg : Message TARGET_FORK) (state : TransactionState) (sub : Substate) (gas : Nat),
    History hashOf m start b block → ReadInBlock b block msg state →
    m ≤ queried msg.calldata → Accepted b msg.calldata → READ_GAS ≤ gas → gas < 2 ^ 256 →
    Ends msg state sub gas fun evm =>
      evm.error = none ∧ evm.output = hashBytes (hashOf (queried msg.calldata))

/-- **The premises of I-2 and I-3 can be met**, so the obligations about histories are not empty:

* the contract can be deployed;
* from every block state that has it, for any block hashes, some history reaches every later block;
* in every such block, the contract can be read with any calldata. -/
def i2_not_vacuous : Prop :=
  (∃ block : BlockState, SystemDeployed (.ofBlock block)) ∧
    (∀ (hashOf : Nat → Hash32) (m b : Nat) (block : BlockState),
      SystemDeployed (.ofBlock block) → m ≤ b → b < 2 ^ 256 →
      ∃ block', History hashOf m (contractStorage (.ofBlock block)) b block') ∧
    ∀ (b : Nat) (block : BlockState) (calldata : ByteArray),
      SystemDeployed (.ofBlock block) → 1 ≤ b → b < 2 ^ 256 → calldata.size < 2 ^ 256 →
      ∃ msg state, ReadInBlock b block msg state ∧ msg.calldata = calldata

/-! ## I-3: no stale answer -/

/-- **I-3.** With any calldata, value and gas: if a read of block `n` succeeds, it does not return
the hash of block `n - 8191` or `n + 8191`, the blocks that share its slot.

The hashes must differ for this to mean anything, so the claim asks that they do. It does not ask
that `n` is in the window. So it also excludes the off-by-one answers of T-2 and T-3. -/
def i3_no_stale_answer : Prop :=
  ∀ (hashOf : Nat → Hash32) (m : Nat) (start : U256 → U256) (b : Nat) (block : BlockState)
    (msg : Message TARGET_FORK) (state : TransactionState) (sub : Substate) (gas stale : Nat),
    History hashOf m start b block → ReadInBlock b block msg state →
    m ≤ queried msg.calldata →
    stale + N = queried msg.calldata ∨ stale = queried msg.calldata + N →
    hashOf stale ≠ hashOf (queried msg.calldata) →
    Ends msg state sub gas fun evm => evm.error = none → evm.output ≠ hashBytes (hashOf stale)

/-! ## Checks of the specification -/

/-- The protocol's calldata is read as the word of the hash, and a read returns that word as the
bytes of the hash. -/
theorem hashBytes_spec (hash : Hash32) :
    calldataHead (hashBytes hash) = U256.fromBeBytes hash ∧
      wordBytes (U256.fromBeBytes hash) = hashBytes hash := by
  have h : wordBytes (U256.fromBeBytes hash) = hashBytes hash := by
    rw [wordBytes, U256.toBeBytes_fromBeBytes, hashBytes]
  exact ⟨by rw [calldataHead, ← h, loadWord_wordBytes], h⟩

/-- Different hashes have different bytes, so a read tells them apart. -/
theorem hashBytes_injective : Function.Injective hashBytes := fun _ _ h =>
  Vector.toArray_inj.mp (congrArg ByteArray.data h)

/-- The state model of the docs: a slot holds the hash of the most recent submitted block that maps
to it. -/
theorem ring_of_latest (hashOf : Nat → Hash32) (start : U256 → U256) {m n b : Nat} (hm : m ≤ n)
    (hn : n < b) (latest : ∀ j, n < j → j < b → slotOf j ≠ slotOf n) :
    ring hashOf m start b (slotOf n) = U256.fromBeBytes (hashOf n) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [ring, ite_eq_left (by omega), afterSubmit, Nat.add_sub_cancel]
    by_cases h : n = b
    · rw [h, ite_eq_left rfl]
    · rw [ite_eq_right fun same => latest b (by omega) (by omega) same.symm]
      exact ih (by omega) fun j hj hjb => latest j hj (by omega)

/-- The state model of the docs: a slot to which no submitted block maps is as it was. In a contract
that started empty it is zero (Q-1). -/
theorem ring_of_unsubmitted (hashOf : Nat → Hash32) (start : U256 → U256) {m b : Nat} {slot : U256}
    (unused : ∀ j, m ≤ j → j < b → slotOf j ≠ slot) : ring hashOf m start b slot = start slot := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [ring]
    split
    · rw [afterSubmit, Nat.add_sub_cancel,
        ite_eq_right fun same => unused b ‹_› (by omega) same.symm]
      exact ih fun j hj hjb => unused j hj (by omega)
    · rfl

/-- The window is the right one: the slot of each block that F-2 accepts, from `m` on, still holds
the hash of that block. -/
theorem ring_of_window (hashOf : Nat → Hash32) (start : U256 → U256) {m b : Nat}
    {calldata : ByteArray} (hb : 1 ≤ b) (window : Accepted b calldata)
    (hm : m ≤ queried calldata) :
    ring hashOf m start b (slotOf (queried calldata)) =
      U256.fromBeBytes (hashOf (queried calldata)) := by
  obtain ⟨-, low, high⟩ := window
  refine ring_of_latest hashOf start hm (by omega) fun j hj hjb same => ?_
  rw [slotOf_eq_iff] at same
  unfold N at *
  omega

/-- The window cannot be longer: the block just before it has lost its slot to a newer block. -/
theorem ring_of_expired (hashOf : Nat → Hash32) (start : U256 → U256) {m n : Nat}
    (hm : m ≤ n + N) :
    ring hashOf m start (n + N + 1) (slotOf n) = U256.fromBeBytes (hashOf (n + N)) := by
  have same : slotOf n = slotOf (n + N) := slotOf_eq_iff.mpr (Nat.add_mod_right n N).symm
  rw [same]
  exact ring_of_latest hashOf start hm (by omega) fun j hj hjb => by omega

/-- Each `STATICCALL` to the contract sends a message that `f2_external_read` describes.

`evm` is the frame of the calling contract, and `call` holds the operands of the call. EthLib gives
a `STATICCALL` the value 0, and finds `CODE` at the address where it is deployed. -/
theorem staticCall_externalRead {evm : Evm TARGET_FORK Nat} {state : TransactionState}
    {call : CallOperands} {callee : Callee} {subCall reservoir : Nat}
    (notSystem : evm.message.currentTarget ≠ SYSTEM_ADDRESS)
    (address : call.address = DEPLOYED_ADDRESS) (value : call.value = 0)
    (code : callee.code = CODE) (codeAddress : callee.codeAddress = DEPLOYED_ADDRESS)
    (account : state.accountExists DEPLOYED_ADDRESS = true)
    (number : evm.message.blockEnv.number < 2 ^ 256)
    (precompiles : evm.message.txEnv.precompiles = some) :
    ExternalRead (callMessage .staticcall call callee subCall reservoir evm) state := by
  refine ⟨⟨code, address, account, number, ?_⟩, notSystem, value, congrArg some codeAddress,
    precompiles⟩
  exact (size_memoryReadBytes_le evm.memory _ _).trans_lt call.inputSize.isLt

end Eip2935BlockHashVerify.Spec.System
