import Eip2935BlockHashVerify.Code.Eip2935BlockHash
import Eip2935BlockHashVerify.Evm.Contract
import EthLib.Execution.Blocks.SystemCall.Message

/-!
# Specification of the EIP-2935 block-hash contract

Written from `docs/SPEC.md` and `docs/THREAT_MODEL.md` alone, without sight of the bytecode. `CODE`
was an opaque constant at the time. The harness replaces it with the pinned bytecode once this file
is locked.

The contract keeps the last 8191 block hashes in a ring buffer. `SYSTEM_ADDRESS` stores one hash per
block (F-1). Anyone else reads a hash by its block number (F-2).

## How to read this file

* Each obligation is a closed `def … : Prop` that `obligations.json` lists. It is a claim about
  `CODE`, which the Prover must prove as it stands.
* Each `theorem` is already proved here, whatever `CODE` is. These check the specification itself:
  that the two forms of the window in F-2 agree, that the threats fall outside it, and that the
  premises of the obligations can be met.
* Safety claims hold for every amount of gas. Claims that a call succeeds, or that it reverts rather
  than runs out of gas, name an amount that must be enough: `SYSTEM_TRANSACTION_GAS` to submit,
  `READ_GAS` to read.
* The hypothesis `1 ≤ msg.blockEnv.number` is assumption A-2. A claim without it does not need it.

This file is about one run of the contract. `Spec/System.lean` is about the chain: the protocol's
call, transactions, and the answers over many blocks.
-/

namespace Eip2935BlockHashVerify.Spec.Eip2935BlockHash

open EthLib.Base (Fork U256 Address Bytes32)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (Account TransactionState)
open EthLib.Execution.Blocks (SYSTEM_TRANSACTION_GAS systemMessage)
open Eip2935BlockHashVerify.Evm
open Eip2935BlockHashVerify.Code.Eip2935BlockHash

/-! ## The ring buffer and the window -/

/-- `N` in the docs: the number of slots of the ring buffer, and of blocks in the window. -/
def N : Nat := 8191

/-- The slot of block `b`: `b mod N`.

Submissions and reads are both specified with this one function, so a contract whose two paths
compute different indices cannot meet both (T-5). -/
def slotOf (b : Nat) : U256 := BitVec.ofNat 256 (b % N)

/-- The storage of the contract in `state`, by slot. -/
abbrev contractStorage (state : TransactionState) : U256 → U256 :=
  storageOf state DEPLOYED_ADDRESS

/-- The storage `store` after F-1 submits `word` in block `number`: one word is replaced. -/
def afterSubmit (number : Nat) (word : U256) (store : U256 → U256) : U256 → U256 :=
  fun slot => if slot = slotOf (number - 1) then word else store slot

/-- `n` in F-2: the block number that a read asks for, as a natural number, so nothing wraps. -/
def queried (calldata : ByteArray) : Nat := (calldataHead calldata).toNat

/-- The calldata with which a caller asks for block `n`: `n` as 32 big-endian bytes. -/
def queryBytes (n : Nat) : ByteArray := wordBytes (BitVec.ofNat 256 n)

/-- F-2 accepts `calldata` in block `number`: 32 bytes, and a block of the last `N`.

`number - N` stops at 0, so it is the docs' `max(0, NUMBER - 8191)`. -/
def Accepted (number : Nat) (calldata : ByteArray) : Prop :=
  calldata.size = 32 ∧ number - N ≤ queried calldata ∧ queried calldata ≤ number - 1

/-- F-2 rejects `calldata` in block `number`: the three conditions of the docs, in their order. -/
def Rejected (number : Nat) (calldata : ByteArray) : Prop :=
  calldata.size ≠ 32 ∨ queried calldata > number - 1 ∨ number - queried calldata > N

/-! ## Runs of the contract -/

/-- The contract runs `msg` at its own account, from `state`.

Every call to the contract has this form, whoever sends it, so this restricts no caller. The last
two conditions are bounds that EthLib leaves out of its types and that hold on any chain: `NUMBER`
aborts the run of a block numbered `2 ^ 256` or more, and `CALLDATASIZE` wraps there. -/
def ContractFrame (msg : Message TARGET_FORK) (state : TransactionState) : Prop :=
  msg.code = CODE ∧ msg.currentTarget = DEPLOYED_ADDRESS ∧
    state.accountExists DEPLOYED_ADDRESS = true ∧
    msg.blockEnv.number < 2 ^ 256 ∧ msg.calldata.size < 2 ^ 256

/-- The run of `msg` from `state` with `gas` units of gas stops, in a frame that satisfies `Q`.

EthLib's `Spec` is total correctness over steps that send no message. So each obligation also says
that the contract makes no external call and that its run never aborts. The run is deterministic:
`Q` describes the only way it can end. A failed run has `error ≠ none`. -/
def Ends (msg : Message TARGET_FORK) (state : TransactionState) (sub : Substate) (gas : Nat)
    (Q : Evm TARGET_FORK Nat → Prop) : Prop :=
  Spec TARGET_FORK (fun evm => evm = startFrame msg state sub gas) Q

/-- The gas that must be enough for any read: 21000, the base price of a transaction.

The docs give no figure, so this one is a choice: whoever can pay for a transaction can pay for a
read. The claim that *some* amount is enough would hold of every contract, and so say nothing:
`2 ^ 256` is enough, as no run has that much. To submit, the figure is the 30 million that the
protocol gives. -/
def READ_GAS : Nat := GasCosts.TX_BASE

/-! ## F-1: submit -/

/-- What F-1 leaves when it succeeds.

It returns no data. The first 32 bytes of calldata, with missing bytes as zero, are in the slot of
block `NUMBER - 1`. Every other slot, every account with its balance and code, and transient storage
are as before. There is no new log, and no account is marked as deleted or touched. -/
def Submitted (msg : Message TARGET_FORK) (state : TransactionState) (sub : Substate)
    (evm : Evm TARGET_FORK Nat) : Prop :=
  ReturnsEmpty evm ∧
    WritesStorage DEPLOYED_ADDRESS
      (afterSubmit msg.blockEnv.number (calldataHead msg.calldata) (contractStorage state))
      state evm.state ∧
    (∀ address key,
      evm.state.getTransientStorage address key = state.getTransientStorage address key) ∧
    evm.substate.logs = sub.logs ∧
    evm.substate.simulatedLogs = sub.simulatedLogs ∧
    evm.substate.accountsToDelete = sub.accountsToDelete ∧
    evm.substate.touchedAccounts = sub.touchedAccounts

/-- **F-1, safety.** With any gas, calldata and value: if a call by `SYSTEM_ADDRESS` succeeds, its
effect is the submission and nothing else. -/
def f1_submit_effect : Prop :=
  ∀ (msg : Message TARGET_FORK) (state : TransactionState) (sub : Substate) (gas : Nat),
    ContractFrame msg state → 1 ≤ msg.blockEnv.number → msg.caller = SYSTEM_ADDRESS →
    Ends msg state sub gas fun evm => evm.error = none → Submitted msg state sub evm

/-- **F-1, liveness.** With at least the gas that the protocol gives, a call by `SYSTEM_ADDRESS`
succeeds, whatever the size of its calldata (Q-3) and its value (Q-2).

The frame must not be static, since no contract can write in a static frame. -/
def f1_submit_succeeds : Prop :=
  ∀ (msg : Message TARGET_FORK) (state : TransactionState) (sub : Substate) (gas : Nat),
    ContractFrame msg state → 1 ≤ msg.blockEnv.number → msg.caller = SYSTEM_ADDRESS →
    msg.isStatic = false → SYSTEM_TRANSACTION_GAS ≤ gas → gas < 2 ^ 256 →
    Ends msg state sub gas (Submitted msg state sub)

/-! ## F-2: read -/

/-- The word that F-2 returns for `calldata`: `storage[n mod N]`. It may be a zero that no
submission has replaced yet (Q-1). -/
def answer (state : TransactionState) (calldata : ByteArray) : U256 :=
  contractStorage state (slotOf (queried calldata))

/-- **F-2, safety.** With any gas and value: if a read succeeds, its calldata was acceptable and it
returned the word of the block asked for. If it fails, for any reason, it returned no data. -/
def f2_read_sound : Prop :=
  ∀ (msg : Message TARGET_FORK) (state : TransactionState) (sub : Substate) (gas : Nat),
    ContractFrame msg state → 1 ≤ msg.blockEnv.number → msg.caller ≠ SYSTEM_ADDRESS →
    Ends msg state sub gas fun evm =>
      (evm.error = none →
        Accepted msg.blockEnv.number msg.calldata ∧
          evm.output = wordBytes (answer state msg.calldata)) ∧
      (evm.error ≠ none → evm.output = .empty)

/-- **F-2, liveness.** With enough gas, a read of any block of the window succeeds and returns its
word, in a static frame or not, and whatever the value (Q-2). -/
def f2_accepted_returns : Prop :=
  ∀ (msg : Message TARGET_FORK) (state : TransactionState) (sub : Substate) (gas : Nat),
    ContractFrame msg state → 1 ≤ msg.blockEnv.number → msg.caller ≠ SYSTEM_ADDRESS →
    Accepted msg.blockEnv.number msg.calldata → READ_GAS ≤ gas → gas < 2 ^ 256 →
    Ends msg state sub gas (ReturnsWord (answer state msg.calldata))

/-- **F-2, rejection.** With enough gas, a read that F-2 rejects ends in `REVERT` with no data, and
the state reads as before (T-2, T-3, T-4, T-6). -/
def f2_rejected_reverts : Prop :=
  ∀ (msg : Message TARGET_FORK) (state : TransactionState) (sub : Substate) (gas : Nat),
    ContractFrame msg state → 1 ≤ msg.blockEnv.number → msg.caller ≠ SYSTEM_ADDRESS →
    Rejected msg.blockEnv.number msg.calldata → READ_GAS ≤ gas → gas < 2 ^ 256 →
    Ends msg state sub gas fun evm => Reverts state evm ∧ evm.output = .empty

/-- **F-2, no effect.** With any gas, calldata and value, and however it ends, a call by anyone but
`SYSTEM_ADDRESS` changes no storage, account, code or transient storage, and emits no log. -/
def f2_read_only : Prop :=
  ∀ (msg : Message TARGET_FORK) (state : TransactionState) (sub : Substate) (gas : Nat),
    ContractFrame msg state → msg.caller ≠ SYSTEM_ADDRESS →
    Ends msg state sub gas (ReadOnly state sub)

/-! ## I-1: write authority -/

/-- **I-1, who.** With any gas, calldata and value, and however the run ends: if a word of the
contract's storage changed, the caller was `SYSTEM_ADDRESS` (T-1). -/
def i1_write_authority : Prop :=
  ∀ (msg : Message TARGET_FORK) (state : TransactionState) (sub : Substate) (gas : Nat),
    ContractFrame msg state →
    Ends msg state sub gas fun evm =>
      ∀ slot, contractStorage evm.state slot ≠ contractStorage state slot →
        msg.caller = SYSTEM_ADDRESS

/-- **I-1, where.** With any gas, calldata and value, and however the run ends: if a word of the
contract's storage changed, it is the word at `(NUMBER - 1) mod 8191`. No storage of another account
ever changes. -/
def i1_write_slot : Prop :=
  ∀ (msg : Message TARGET_FORK) (state : TransactionState) (sub : Substate) (gas : Nat),
    ContractFrame msg state → 1 ≤ msg.blockEnv.number →
    Ends msg state sub gas fun evm =>
      (∀ slot, contractStorage evm.state slot ≠ contractStorage state slot →
        slot = slotOf (msg.blockEnv.number - 1)) ∧
      ∀ other key, other ≠ DEPLOYED_ADDRESS →
        evm.state.getStorage other key = state.getStorage other key

/-! ## I-4: slot range -/

/-- `sub` records a use of the storage key `key` of `address`.

The EVM records there every key that a frame loads or stores (EIP-2929). -/
def Accessed (sub : Substate) (address : Address) (key : Bytes32) : Prop :=
  ∃ keys, sub.accessedStorageKeys[address]? = some keys ∧ key ∈ keys

/-- **I-4.** With any caller, gas, calldata and value, and however the run ends, each storage key
that the run adds to the record is one of the slots 0 to 8190 of the contract.

`sub` is arbitrary, so it may be a record with no key, and then the run adds every key it uses. -/
def i4_slot_range : Prop :=
  ∀ (msg : Message TARGET_FORK) (state : TransactionState) (sub : Substate) (gas : Nat),
    ContractFrame msg state → 1 ≤ msg.blockEnv.number →
    Ends msg state sub gas fun evm =>
      ∀ address key, Accessed evm.substate address key → ¬Accessed sub address key →
        address = DEPLOYED_ADDRESS ∧ (U256.fromBeBytes key).toNat < N

/-! ## Checks of the specification

No proof here depends on what `CODE` is. -/

/-- The premises of the obligations can be met: in any block, the contract can run for any caller,
with any calldata and value, in a static frame or not. -/
theorem contractFrame_exists {number : Nat} (hn : number < 2 ^ 256) (caller : Address)
    {calldata : ByteArray} (hc : calldata.size < 2 ^ 256) (value : U256) (isStatic : Bool) :
    ∃ msg state, ContractFrame msg state ∧ msg.blockEnv.number = number ∧ msg.caller = caller ∧
      msg.calldata = calldata ∧ msg.value = value ∧ msg.isStatic = isStatic := by
  let env : BlockEnvironment TARGET_FORK :=
    { chainId := 1, coinbase := default, number, gasLimit := 0, timestamp := 0, difficulty := 0
      blockHashes := [], baseFeePerGas := fun _ => 0, prevRandao := fun _ => default
      excessBlobGas := fun _ => 0, parentBeaconBlockRoot := fun _ => default
      slotNumber := fun _ => 0 }
  let state : TransactionState := .ofBlock
    { preState := ⟨∅, ∅, ∅⟩, storageWrites := ∅, codeWrites := ∅, storageClears := ∅
      accountWrites := (∅ : Std.ExtTreeMap Address (Option Account)).insert DEPLOYED_ADDRESS
        (some ⟨0, 0, default⟩) }
  let msg : Message TARGET_FORK :=
    { systemMessage env DEPLOYED_ADDRESS calldata with caller, value, isStatic, code := CODE }
  refine ⟨msg, state, ⟨rfl, rfl, ?_, hn, hc⟩, rfl, rfl, rfl, rfl, rfl⟩
  simp [state, TransactionState.accountExists, TransactionState.getAccountOptional,
    TransactionState.ofBlock]

/-- The amounts of gas in the obligations are amounts that a run can have. -/
theorem enoughGas_lt : READ_GAS < 2 ^ 256 ∧ SYSTEM_TRANSACTION_GAS < 2 ^ 256 := by decide

/-- EthLib's `SYSTEM_ADDRESS` is the address that the docs give. -/
theorem systemAddress_eq :
    SYSTEM_ADDRESS = Address.ofNat 0xfffffffffffffffffffffffffffffffffffffffe := rfl

/-- The docs describe the window twice, by what F-2 rejects and by the range it accepts. The two
descriptions agree, by A-2. -/
theorem accepted_iff_not_rejected {number : Nat} (h : 1 ≤ number) (calldata : ByteArray) :
    Accepted number calldata ↔ ¬Rejected number calldata := by
  unfold Accepted Rejected N
  omega

/-- T-2: the block just before the window is rejected. Its slot holds a hash 8191 blocks newer. -/
theorem rejected_of_just_expired {number : Nat} {calldata : ByteArray}
    (h : queried calldata + 8192 = number) : Rejected number calldata := by
  unfold Rejected N
  omega

/-- T-3 and T-4: the current block, and every number from there up to `2 ^ 256 - 1`, is rejected. -/
theorem rejected_of_not_past {number : Nat} (h : 1 ≤ number) {calldata : ByteArray}
    (hn : number ≤ queried calldata) : Rejected number calldata := by
  unfold Rejected
  omega

/-- T-6: calldata of any size other than 32 is rejected. -/
theorem rejected_of_size_ne {number : Nat} {calldata : ByteArray} (h : calldata.size ≠ 32) :
    Rejected number calldata :=
  .inl h

/-- The calldata for block `n` has 32 bytes and asks for block `n`. -/
theorem queryBytes_spec {n : Nat} (h : n < 2 ^ 256) :
    (queryBytes n).size = 32 ∧ queried (queryBytes n) = n := by
  refine ⟨size_wordBytes _, ?_⟩
  rw [queried, queryBytes, calldataHead, loadWord_wordBytes, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

/-- Both ends of the window are accepted, and it holds exactly the last `N` blocks. -/
theorem accepted_queryBytes {number n : Nat} (h : 1 ≤ number) (hn : n < 2 ^ 256) :
    Accepted number (queryBytes n) ↔ n < number ∧ number ≤ n + N := by
  obtain ⟨hsize, hquery⟩ := queryBytes_spec hn
  unfold Accepted
  rw [hsize, hquery]
  omega

/-- The slot of a block is below `N`. -/
theorem toNat_slotOf (b : Nat) : (slotOf b).toNat = b % N ∧ b % N < N := by
  have h : b % N < N := Nat.mod_lt _ (by decide)
  refine ⟨?_, h⟩
  rw [slotOf, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (h.trans (by decide))

/-- Two blocks share a slot exactly when their numbers agree modulo `N`. -/
theorem slotOf_eq_iff {a b : Nat} : slotOf a = slotOf b ↔ a % N = b % N := by
  refine ⟨fun h => ?_, fun h => by rw [slotOf, slotOf, h]⟩
  rw [← (toNat_slotOf a).1, ← (toNat_slotOf b).1, h]

end Eip2935BlockHashVerify.Spec.Eip2935BlockHash
