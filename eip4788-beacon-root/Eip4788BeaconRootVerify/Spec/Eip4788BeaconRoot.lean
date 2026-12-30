import Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot
import Eip4788BeaconRootVerify.Evm.Contract
import EthLib.Execution.Blocks.SystemCall

/-!
# Specification for `eip4788-beacon-root` (`Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot`)

Role: EIP-4788 ring-buffer storing parent beacon block roots indexed by `timestamp % 8191`
Address: `0x000F3df6D732807Ef1319fB7B8bB8522d0Beac02`

STRICT CLEAN-ROOM RULE:
- Modules under `Spec/` hold ONLY human-intent specifications, target predicates, state models,
  and security invariants (authored blind to bytecode!).
- They MUST NEVER import the proof modules of this package.
- Once locked in `harness_manifest.json`, the Prover MUST NOT modify files under `Spec/`.

## How to read this file

1. **Reference model.** `setPair` is the effect of F-1 on storage, and `lookup` is the answer of
   F-2. Both are plain functions on `U256 → U256`. The invariants I-2 and I-3 are stated over a
   ghost history of F-1 calls.
2. **Sanity theorems.** They are proved here, about the model alone. They show that the model meets
   the intent (for example, a lookup never returns a root stored at another timestamp), and they
   are ready for the Prover to reuse.
3. **Obligations.** These are the closed propositions about the pinned `CODE`, listed in
   `obligations.json`. None of them is proved here.

| Obligation            | Requirements     | Level   | Gas                 |
|-----------------------|------------------|---------|---------------------|
| `f1_set`              | F-1              | frame   | `∃ minGas`, uniform |
| `f1_set_atomic`       | F-1, I-1, I-2    | message | every gas           |
| `f2_get_returns`      | F-2              | frame   | `∃ minGas`, uniform |
| `f2_get_reverts`      | F-2, I-4         | frame   | `∃ minGas`, uniform |
| `f2_get_sound`        | F-2, I-1, I-3    | frame   | every gas           |
| `i1_write_authority`  | I-1              | message | every gas           |
| `i2_pairing`          | I-2              | trace   | every gas           |
| `i3_correct_answer`   | I-3              | trace   | every gas           |
| `i3_available`        | F-2, I-3         | trace   | `∃ minGas`, uniform |
| `i4_zero_never_valid` | I-4, F-2         | frame   | both                |
| `i5_slot_range`       | I-5              | frame   | every gas           |

A *frame* statement starts from the first frame of the code and uses EthLib's `Spec`. A *message*
statement is about `processMessage`, which moves the value and rolls a failed call back. A *trace*
statement is about every sequence of messages from a fresh deployment.

EthLib's `Spec` follows steps that send no message. So each frame statement also says that the
contract makes no external call and creates no contract, as `docs/SPEC.md` requires.
-/

namespace Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts (TX_MAX_GAS_LIMIT)
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Blocks (SYSTEM_TRANSACTION_GAS)
open EthLib.Execution.State (TransactionState)
open Eip4788BeaconRootVerify.Evm
open Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot

/-! ## 1. Reference model: the two ring buffers -/

/-- `N`: the length of each ring buffer. -/
def RING_SIZE : Nat := 8191

/-- The last slot that the contract may ever access (I-5). -/
def LAST_SLOT : Nat := 16381

/-- `t mod N`: the index that the timestamp `t` uses in both buffers. -/
def ringIndex (t : U256) : Nat := t.toNat % RING_SIZE

/-- The slot of `ts[k]`, which is `k`. -/
def tsSlot (k : Nat) : U256 := BitVec.ofNat 256 k

/-- The slot of `root[k]`, which is `N + k`. -/
def rootSlot (k : Nat) : U256 := BitVec.ofNat 256 (RING_SIZE + k)

/-- The storage of one contract: the word at each slot, zero where nothing was written. -/
abbrev Store := U256 → U256

/-- The effect of F-1 on storage.

With `k = time mod N`, it sets `ts[k] = time` and `root[k] = root`. Every other slot keeps its
word. -/
def setPair (time root : U256) (store : Store) : Store := fun slot =>
  if slot = tsSlot (ringIndex time) then time
  else if slot = rootSlot (ringIndex time) then root
  else store slot

/-- The answer of F-2 to `calldata`: `some root` when it returns `root`, `none` when it reverts.

Let `t` be the first 32 bytes of the calldata, big-endian. The lookup is valid when the calldata is
exactly 32 bytes, `t` is not zero, and `ts[t mod N]` equals `t` in all 256 bits. It then answers
`root[t mod N]`. -/
def lookup (store : Store) (calldata : ByteArray) : Option U256 :=
  let t := calldataHead calldata
  if calldata.size = 32 ∧ t ≠ 0 ∧ store (tsSlot (ringIndex t)) = t then
    some (store (rootSlot (ringIndex t)))
  else none

/-! ## 2. Reference model: the history of F-1 calls

The history is a ghost variable. The contract does not store it, and the invariants I-2 and I-3 talk
about it. Every list below holds the newest call first.
-/

/-- One completed F-1 call. -/
structure SetCall where
  /-- The timestamp of the block that made the call. -/
  time : U256
  /-- The word that the call supplied: its calldata `[0..32)`, with missing bytes read as zero. -/
  root : U256

/-- The word supplied by the latest F-1 call at timestamp `t`, or none if there was no such call. -/
def latestRoot (history : List SetCall) (t : U256) : Option U256 :=
  (history.find? fun call => call.time = t).map (·.root)

/-- The root stored at `t` is `root`, and no later F-1 call reused its slots.

The latest F-1 call whose timestamp has the index of `t` was made at `t` itself, with `root`.

`unexpired_within_window` shows what this means for a chain with 12-second slots: every root of the
last 8,191 slots is unexpired. -/
def Unexpired (history : List SetCall) (t root : U256) : Prop :=
  history.find? (fun call => ringIndex call.time = ringIndex t) = some ⟨t, root⟩

/-- The storage that a history of F-1 calls leaves, from empty storage. -/
def replay : List SetCall → Store
  | [] => fun _ => 0
  | call :: earlier => setPair call.time call.root (replay earlier)

/-- I-2, as a relation between storage and history.

If `ts[k]` is not zero, it has index `k`, and `root[k]` is the word supplied by the latest F-1 call
at timestamp `ts[k]`. -/
def Paired (history : List SetCall) (store : Store) : Prop :=
  ∀ k, k < RING_SIZE → store (tsSlot k) ≠ 0 →
    ringIndex (store (tsSlot k)) = k ∧
      latestRoot history (store (tsSlot k)) = some (store (rootSlot k))

/-! ## 3. Sanity theorems about the reference model -/

/-- The range of I-5 is exactly the two buffers. -/
theorem last_slot_eq : LAST_SLOT + 1 = 2 * RING_SIZE := rfl

/-- An index is below `N`. -/
theorem ringIndex_lt (t : U256) : ringIndex t < RING_SIZE :=
  Nat.mod_lt _ (by decide)

/-- `+ N` does not overflow, so the slot of `ts[k]` is the number `k`. -/
theorem toNat_tsSlot {k : Nat} (h : k < RING_SIZE) : (tsSlot k).toNat = k := by
  simp only [tsSlot, RING_SIZE, BitVec.toNat_ofNat] at *
  omega

/-- `+ N` does not overflow, so the slot of `root[k]` is the number `N + k`. -/
theorem toNat_rootSlot {k : Nat} (h : k < RING_SIZE) : (rootSlot k).toNat = RING_SIZE + k := by
  simp only [rootSlot, RING_SIZE, BitVec.toNat_ofNat] at *
  omega

/-- Two indices with the same timestamp slot are equal. -/
theorem tsSlot_inj {i j : Nat} (hi : i < RING_SIZE) (hj : j < RING_SIZE)
    (h : tsSlot i = tsSlot j) : i = j := by
  rw [← toNat_tsSlot hi, h, toNat_tsSlot hj]

/-- Two indices with the same root slot are equal. -/
theorem rootSlot_inj {i j : Nat} (hi : i < RING_SIZE) (hj : j < RING_SIZE)
    (h : rootSlot i = rootSlot j) : i = j := by
  have := congrArg BitVec.toNat h
  rw [toNat_rootSlot hi, toNat_rootSlot hj] at this
  omega

/-- The two buffers do not overlap (I-5, T-4). -/
theorem tsSlot_ne_rootSlot {i j : Nat} (hi : i < RING_SIZE) (hj : j < RING_SIZE) :
    tsSlot i ≠ rootSlot j := by
  intro h
  have := congrArg BitVec.toNat h
  rw [toNat_tsSlot hi, toNat_rootSlot hj] at this
  omega

/-- F-1 stores the timestamp at its index. -/
theorem setPair_tsSlot (time root : U256) (store : Store) :
    setPair time root store (tsSlot (ringIndex time)) = time := by
  simp [setPair]

/-- F-1 stores the root at the index of its timestamp. -/
theorem setPair_rootSlot (time root : U256) (store : Store) :
    setPair time root store (rootSlot (ringIndex time)) = root := by
  simp [setPair, (tsSlot_ne_rootSlot (ringIndex_lt time) (ringIndex_lt time)).symm]

/-- F-1 keeps the timestamp at every other index. -/
theorem setPair_tsSlot_of_ne {time : U256} {k : Nat} (hk : k < RING_SIZE)
    (h : k ≠ ringIndex time) (root : U256) (store : Store) :
    setPair time root store (tsSlot k) = store (tsSlot k) := by
  have h₁ : tsSlot k ≠ tsSlot (ringIndex time) := fun e => h (tsSlot_inj hk (ringIndex_lt time) e)
  have h₂ : tsSlot k ≠ rootSlot (ringIndex time) := tsSlot_ne_rootSlot hk (ringIndex_lt time)
  simp [setPair, h₁, h₂]

/-- F-1 keeps the root at every other index. -/
theorem setPair_rootSlot_of_ne {time : U256} {k : Nat} (hk : k < RING_SIZE)
    (h : k ≠ ringIndex time) (root : U256) (store : Store) :
    setPair time root store (rootSlot k) = store (rootSlot k) := by
  have h₁ : rootSlot k ≠ tsSlot (ringIndex time) :=
    (tsSlot_ne_rootSlot (ringIndex_lt time) hk).symm
  have h₂ : rootSlot k ≠ rootSlot (ringIndex time) :=
    fun e => h (rootSlot_inj hk (ringIndex_lt time) e)
  simp [setPair, h₁, h₂]

/-- When F-2 answers, and what it answers. -/
theorem lookup_eq_some_iff {store : Store} {calldata : ByteArray} {root : U256} :
    lookup store calldata = some root ↔
      calldata.size = 32 ∧ calldataHead calldata ≠ 0 ∧
        store (tsSlot (ringIndex (calldataHead calldata))) = calldataHead calldata ∧
        store (rootSlot (ringIndex (calldataHead calldata))) = root := by
  simp only [lookup]
  split
  · rename_i h
    exact ⟨fun e => ⟨h.1, h.2.1, h.2.2, Option.some.inj e⟩, fun e => congrArg some e.2.2.2⟩
  · rename_i h
    exact ⟨fun e => (nomatch e), fun e => absurd ⟨e.1, e.2.1, e.2.2.1⟩ h⟩

/-- No storage makes the timestamp zero valid (I-4, T-2). -/
theorem lookup_zero (store : Store) {calldata : ByteArray} (h : calldataHead calldata = 0) :
    lookup store calldata = none := by
  simp [lookup, h]

/-- The model reads a 32-byte input as the word that was encoded. -/
theorem calldataHead_wordBytes (t : U256) : calldataHead (wordBytes t) = t :=
  loadWord_wordBytes t

/-- The storage that a history leaves meets I-2. -/
theorem replay_paired (history : List SetCall) : Paired history (replay history) := by
  induction history with
  | nil =>
    intro k _ h
    exact absurd rfl h
  | cons call earlier ih =>
    intro k hk hne
    simp only [replay] at hne ⊢
    by_cases h : k = ringIndex call.time
    · subst h
      rw [setPair_tsSlot, setPair_rootSlot]
      exact ⟨rfl, by simp [latestRoot]⟩
    · rw [setPair_tsSlot_of_ne hk h] at hne ⊢
      rw [setPair_rootSlot_of_ne hk h]
      obtain ⟨hindex, hlatest⟩ := ih k hk hne
      refine ⟨hindex, ?_⟩
      -- The timestamp at another index is another timestamp.
      have other : call.time ≠ replay earlier (tsSlot k) := fun e => h (by rw [e, hindex])
      simpa [latestRoot, List.find?_cons, other] using hlatest

/-- I-2 gives I-3: a valid lookup answers with the word of the latest F-1 call at `t` (T-3). -/
theorem latestRoot_of_lookup {history : List SetCall} {store : Store}
    (paired : Paired history store) {calldata : ByteArray} {root : U256}
    (h : lookup store calldata = some root) :
    latestRoot history (calldataHead calldata) = some root := by
  obtain ⟨-, hne, hts, hroot⟩ := lookup_eq_some_iff.mp h
  have := (paired _ (ringIndex_lt (calldataHead calldata)) (by rw [hts]; exact hne)).2
  rwa [hts, hroot] at this

/-- An unexpired root is what the lookup of its timestamp answers. -/
theorem lookup_replay_of_unexpired {history : List SetCall} {t root : U256} (ht : t ≠ 0)
    (h : Unexpired history t root) : lookup (replay history) (wordBytes t) = some root := by
  rw [lookup_eq_some_iff, calldataHead_wordBytes]
  refine ⟨size_wordBytes t, ht, ?_⟩
  induction history with
  | nil => cases h
  | cons call earlier ih =>
    by_cases same : ringIndex call.time = ringIndex t
    · have : call = ⟨t, root⟩ := by simpa [Unexpired, List.find?_cons, same] using h
      subst this
      exact ⟨setPair_tsSlot t root _, setPair_rootSlot t root _⟩
    · have h' : Unexpired earlier t root := by
        simpa [Unexpired, List.find?_cons, same] using h
      simp only [replay]
      rw [setPair_tsSlot_of_ne (ringIndex_lt t) (Ne.symm same),
        setPair_rootSlot_of_ne (ringIndex_lt t) (Ne.symm same)]
      exact ih h'

/-- Retention (Q-3): with 12-second slots, a root expires only after 8,191 slots.

Let the F-1 calls after the one at `t` have been made `12 * j` seconds later, each with
`0 < j < 8191`. Then none of them reused the index of `t`, since 12 and 8191 are coprime. -/
theorem unexpired_within_window {later earlier : List SetCall} {t root : U256}
    (window : ∀ call ∈ later, ∃ j, 0 < j ∧ j < RING_SIZE ∧ call.time.toNat = t.toNat + 12 * j) :
    Unexpired (later ++ ⟨t, root⟩ :: earlier) t root := by
  have fresh : ∀ call ∈ later, ringIndex call.time ≠ ringIndex t := by
    intro call mem same
    obtain ⟨j, hpos, hlt, htime⟩ := window call mem
    simp only [ringIndex, RING_SIZE] at same hlt
    omega
  have none : later.find? (fun call => decide (ringIndex call.time = ringIndex t)) = none := by
    simpa using fresh
  simp [Unexpired, List.find?_append, none]

/-! ## 4. What the statements about `CODE` quantify over -/

/-- The first frame of the pinned code: program counter 0, empty stack, memory and return data.

It has `gas` gas left. The message fixes the caller, the calldata, the value and the block. -/
abbrev Start (msg : Message TARGET_FORK) (gas : Nat) (state : TransactionState)
    (sub : Substate) : Evm TARGET_FORK Nat → Prop :=
  At CODE msg 0 [] .empty gas state sub .empty

/-- A message that runs `code` at the contract's own address, as CALL, STATICCALL, a transaction and
a system call do.

It fixes every field that selects the code. Caller, value, calldata, gas, depth, block and the
static flag stay free.

An account that borrows this code, with DELEGATECALL, CALLCODE or an EIP-7702 delegation, runs it on
its own storage. That is not this contract, so such messages are out of scope. -/
structure RunsAtContract (code : ByteArray) (msg : Message TARGET_FORK) : Prop where
  /-- The message calls the contract, and creates none. -/
  target : msg.target = some DEPLOYED_ADDRESS
  /-- The code uses the storage of the contract. -/
  currentTarget : msg.currentTarget = DEPLOYED_ADDRESS
  /-- The code comes from the contract. -/
  codeAddress : msg.codeAddress = some DEPLOYED_ADDRESS
  /-- The code that runs is `code`. -/
  code : msg.code = code
  /-- Every precompile sits at its own address, as in every block. -/
  precompiles : msg.txEnv.precompiles = some

/-- A message that runs the contract: the pinned `CODE`, at the contract's own address. -/
abbrev RunsContract (msg : Message TARGET_FORK) : Prop := RunsAtContract CODE msg

/-- The value of the message, if it moves any, can be paid.

Neither path checks the value (Q-4). A message whose value cannot be paid never starts. -/
def ValuePaid (msg : Message TARGET_FORK) (state : TransactionState) : Prop :=
  msg.shouldTransferValue = true → msg.value ≠ 0 →
    ∃ paid, state.moveEther TARGET_FORK msg.caller msg.currentTarget msg.value = .ok paid

/-- `post` is `pre` with the pair of F-1 in the contract's storage, and with no other change.

Every other slot, every other account, all code and all transient storage stay the same. -/
def StoresPair (time root : U256) (pre post : TransactionState) : Prop :=
  WritesStorage DEPLOYED_ADDRESS (setPair time root (storageOf pre DEPLOYED_ADDRESS)) pre post ∧
    ∀ address key, post.getTransientStorage address key = pre.getTransientStorage address key

/-- The frame added no log, marked no account for deletion and touched no account.

It says nothing of the refund counter, which the gas rules of SSTORE may change. -/
def Silent (sub : Substate) (evm : Evm TARGET_FORK Nat) : Prop :=
  evm.substate.logs = sub.logs ∧
    evm.substate.simulatedLogs = sub.simulatedLogs ∧
    evm.substate.accountsToDelete = sub.accountsToDelete ∧
    evm.substate.touchedAccounts = sub.touchedAccounts

/-- The frame reverted with empty data. -/
def RevertsEmpty (evm : Evm TARGET_FORK Nat) : Prop :=
  evm.error = some .revert ∧ evm.output = .empty

/-- The frame ran out of gas, which returns no data. -/
def RunsOutOfGas (evm : Evm TARGET_FORK Nat) : Prop :=
  evm.error = some .outOfGas ∧ evm.output = .empty

/-- The storage of the contract is the same in both states. -/
def SameStorage (pre post : TransactionState) : Prop :=
  ∀ slot, storageOf post DEPLOYED_ADDRESS slot = storageOf pre DEPLOYED_ADDRESS slot

/-! ## 5. F-1 Set -/

/-- **F-1 Set.** A call from `SYSTEM_ADDRESS` succeeds, stores exactly one pair and returns nothing.

With `k = TIMESTAMP mod N`, it sets `ts[k] = TIMESTAMP` and `root[k] = calldata[0..32)`, with
missing bytes read as zero. It changes no other state and adds no log.

* No calldata-size check (Q-5): the calldata is arbitrary.
* No value check (Q-4): the value of `msg` is arbitrary.
* One bound `minGas` serves every call, and the 30,000,000 gas of the protocol's call covers it.
* `msg.isStatic = false`, since no code can write in a static call.
* `HoldsCode` says that the contract is deployed. The EVM writes storage only at an account that
  exists. -/
def f1_set : Prop :=
  ∃ minGas, minGas ≤ SYSTEM_TRANSACTION_GAS ∧
    ∀ (msg : Message TARGET_FORK) (gas : Nat) (state : TransactionState) (sub : Substate),
      msg.currentTarget = DEPLOYED_ADDRESS →
      msg.caller = SYSTEM_ADDRESS →
      msg.isStatic = false →
      msg.calldata.size < 2 ^ 256 →
      HoldsCode DEPLOYED_ADDRESS CODE state →
      minGas ≤ gas → gas < 2 ^ 256 →
      Spec TARGET_FORK (Start msg gas state sub) fun evm =>
        ReturnsEmpty evm ∧
          StoresPair msg.blockEnv.timestamp (calldataHead msg.calldata) state evm.state ∧
          Silent sub evm

/-- **F-1 is atomic at every gas.** A call from `SYSTEM_ADDRESS` stores the whole pair or nothing.

A half-written pair would put a root beside the timestamp of another block, which I-2 forbids.

* On success, the storage of the contract is exactly the pair of F-1 on top of the old storage.
* On failure, the storage is unchanged. The call fails only because it ran out of gas, or because it
  was static. It never reverts, since F-1 has no condition to check.
* Either way it returns no data. -/
def f1_set_atomic : Prop :=
  ∀ (msg : Message TARGET_FORK) (state : TransactionState) (sub : Substate) (ended),
    RunsContract msg →
    msg.caller = SYSTEM_ADDRESS →
    msg.calldata.size < 2 ^ 256 →
    HoldsCode DEPLOYED_ADDRESS CODE state →
    processMessage (Meter := Nat) TARGET_FORK msg state sub = .ok ended →
    ended.val.output = .empty ∧
      ((ended.val.error = none ∧
          ∀ slot, storageOf ended.val.state DEPLOYED_ADDRESS slot =
            setPair msg.blockEnv.timestamp (calldataHead msg.calldata)
              (storageOf state DEPLOYED_ADDRESS) slot) ∨
        ((ended.val.error = some .outOfGas ∨
            (msg.isStatic = true ∧ ended.val.error = some .writeInStaticContext)) ∧
          SameStorage state ended.val.state))

/-! ## 6. F-2 Get -/

/-- **F-2 Get, valid lookup.** Any caller but `SYSTEM_ADDRESS` gets the stored root.

The calldata is 32 bytes that encode `t ≠ 0`, and `ts[t mod N] = t`. The call returns the 32 bytes
of `root[t mod N]`. It writes nothing and adds no log.

The value of `msg` is arbitrary (Q-4), and the call may be static. One bound `minGas` serves every
call, and the gas limit of a transaction covers it. -/
def f2_get_returns : Prop :=
  ∃ minGas, minGas ≤ TX_MAX_GAS_LIMIT ∧
    ∀ (msg : Message TARGET_FORK) (gas : Nat) (state : TransactionState) (sub : Substate)
      (root : U256),
      msg.currentTarget = DEPLOYED_ADDRESS →
      msg.caller ≠ SYSTEM_ADDRESS →
      lookup (storageOf state DEPLOYED_ADDRESS) msg.calldata = some root →
      minGas ≤ gas → gas < 2 ^ 256 →
      Spec TARGET_FORK (Start msg gas state sub) fun evm =>
        ReturnsWord root evm ∧ ReadOnly state sub evm

/-- **F-2 Get, invalid lookup.** Any caller but `SYSTEM_ADDRESS` gets a revert with empty data.

The lookup is invalid when the calldata is not 32 bytes (T-5), when `t = 0` (T-2), or when
`ts[t mod N] ≠ t` (T-3). The call writes nothing and adds no log. -/
def f2_get_reverts : Prop :=
  ∃ minGas, minGas ≤ TX_MAX_GAS_LIMIT ∧
    ∀ (msg : Message TARGET_FORK) (gas : Nat) (state : TransactionState) (sub : Substate),
      msg.currentTarget = DEPLOYED_ADDRESS →
      msg.caller ≠ SYSTEM_ADDRESS →
      msg.calldata.size < 2 ^ 256 →
      lookup (storageOf state DEPLOYED_ADDRESS) msg.calldata = none →
      minGas ≤ gas → gas < 2 ^ 256 →
      Spec TARGET_FORK (Start msg gas state sub) fun evm =>
        RevertsEmpty evm ∧ ReadOnly state sub evm

/-- **F-2 is sound at every gas.** No amount of gas gives a wrong answer or a write.

A call from any caller but `SYSTEM_ADDRESS` ends in exactly one of three ways:

* the lookup is valid, and the call returns exactly the word that F-2 names;
* the lookup is invalid, and the call reverts with empty data;
* the call ran out of gas, and returns no data.

In each case it leaves the state, the logs and the refund counter as they were. -/
def f2_get_sound : Prop :=
  ∀ (msg : Message TARGET_FORK) (gas : Nat) (state : TransactionState) (sub : Substate),
    msg.currentTarget = DEPLOYED_ADDRESS →
    msg.caller ≠ SYSTEM_ADDRESS →
    msg.calldata.size < 2 ^ 256 →
    Spec TARGET_FORK (Start msg gas state sub) fun evm =>
      ReadOnly state sub evm ∧
        ((∃ root, lookup (storageOf state DEPLOYED_ADDRESS) msg.calldata = some root ∧
            ReturnsWord root evm) ∨
          (lookup (storageOf state DEPLOYED_ADDRESS) msg.calldata = none ∧ RevertsEmpty evm) ∨
          RunsOutOfGas evm)

/-! ## 7. I-1 Write authority -/

/-- **I-1 Write authority.** Only `SYSTEM_ADDRESS` changes the storage, and only one pair of slots.

Take any call to the contract, by any caller, with any calldata, value and gas. If it changes the
word at a slot, then its caller is `SYSTEM_ADDRESS`, and the slot is `TIMESTAMP mod 8191` or
`8191 + (TIMESTAMP mod 8191)`.

`Spec.System.user_transaction_cannot_write` lifts this to everything a user transaction can do. -/
def i1_write_authority : Prop :=
  ∀ (msg : Message TARGET_FORK) (state : TransactionState) (sub : Substate) (ended),
    RunsContract msg →
    HoldsCode DEPLOYED_ADDRESS CODE state →
    processMessage (Meter := Nat) TARGET_FORK msg state sub = .ok ended →
    ∀ slot,
      storageOf ended.val.state DEPLOYED_ADDRESS slot ≠ storageOf state DEPLOYED_ADDRESS slot →
      msg.caller = SYSTEM_ADDRESS ∧
        (slot = tsSlot (ringIndex msg.blockEnv.timestamp) ∨
          slot = rootSlot (ringIndex msg.blockEnv.timestamp))

/-! ## 8. I-2 and I-3: every sequence of calls from empty storage -/

/-- The history after a message that ended in the frame `ended`.

A completed call from `SYSTEM_ADDRESS` is an F-1 call, and becomes the latest one. A failed call was
rolled back, so it is no F-1 call. -/
def recordCall (msg : Message TARGET_FORK) (ended : Evm TARGET_FORK Nat)
    (history : List SetCall) : List SetCall :=
  if msg.caller = SYSTEM_ADDRESS ∧ ended.error = none then
    ⟨msg.blockEnv.timestamp, calldataHead msg.calldata⟩ :: history
  else history

/-- `Trace history state`: the contract can reach `state`, and `history` lists its F-1 calls.

A trace starts at a deployed contract with empty storage. It then goes on with any calls to the
contract, by any callers, at any timestamps, in any order. Between the calls, the rest of the world
may change in any way that keeps the code and the storage of the contract.

It assumes neither A-1 nor A-2: timestamps may repeat, decrease or be zero. -/
inductive Trace : List SetCall → TransactionState → Prop where
  /-- The contract is deployed, and its storage is empty. -/
  | deployed {state : TransactionState} :
      HoldsCode DEPLOYED_ADDRESS CODE state →
      (∀ slot, storageOf state DEPLOYED_ADDRESS slot = 0) →
      Trace [] state
  /-- A call to the contract ends, with success or with failure. -/
  | call {history : List SetCall} {state : TransactionState} {msg : Message TARGET_FORK}
      {sub : Substate} {ended} :
      Trace history state →
      RunsContract msg →
      msg.calldata.size < 2 ^ 256 →
      processMessage (Meter := Nat) TARGET_FORK msg state sub = .ok ended →
      Trace (recordCall msg ended.val history) ended.val.state
  /-- The rest of the world changes. -/
  | other {history : List SetCall} {state state' : TransactionState} :
      Trace history state →
      HoldsCode DEPLOYED_ADDRESS CODE state' →
      SameStorage state state' →
      Trace history state'

/-- **I-2 Pairing.** In every reachable state, each stored timestamp stands beside its own root.

If `ts[k] ≠ 0`, then `ts[k] mod N = k`, and `root[k]` is the calldata of the latest F-1 call made at
timestamp `ts[k]`.

The first two parts say more than I-2 does. The contract still holds its code, and the whole storage
is what the F-1 calls wrote, and nothing else. -/
def i2_pairing : Prop :=
  ∀ (history : List SetCall) (state : TransactionState), Trace history state →
    HoldsCode DEPLOYED_ADDRESS CODE state ∧
      (∀ slot, storageOf state DEPLOYED_ADDRESS slot = replay history slot) ∧
      Paired history (storageOf state DEPLOYED_ADDRESS)

/-- **I-3 Correct answer.** A successful F-2 returns the word of the latest F-1 call at `t`.

Take any reachable state and any call by a caller other than `SYSTEM_ADDRESS`, with any gas. If it
succeeds, then its calldata is 32 bytes that encode some `t ≠ 0`, an F-1 call was made at `t`, and
the output is exactly the word that the latest such call supplied. So it never returns a root stored
at another timestamp, such as `t + 8191` (T-3). -/
def i3_correct_answer : Prop :=
  ∀ (history : List SetCall) (state : TransactionState), Trace history state →
    ∀ (msg : Message TARGET_FORK) (sub : Substate) (ended),
      RunsContract msg →
      msg.caller ≠ SYSTEM_ADDRESS →
      msg.calldata.size < 2 ^ 256 →
      processMessage (Meter := Nat) TARGET_FORK msg state sub = .ok ended →
      ended.val.error = none →
      msg.calldata.size = 32 ∧ calldataHead msg.calldata ≠ 0 ∧
        ∃ root, latestRoot history (calldataHead msg.calldata) = some root ∧
          ended.val.output = wordBytes root

/-- **Availability.** A stored, unexpired root can be read.

The severity rubric of `docs/THREAT_MODEL.md` rates the opposite as High. Take any reachable state
in which the root stored at `t ≠ 0` is unexpired. A call that asks for `t`, by any caller other than
`SYSTEM_ADDRESS`, with enough gas and with any value that it can pay, returns that root. -/
def i3_available : Prop :=
  ∃ minGas, minGas ≤ TX_MAX_GAS_LIMIT ∧
    ∀ (history : List SetCall) (state : TransactionState), Trace history state →
      ∀ (t root : U256), t ≠ 0 → Unexpired history t root →
        ∀ (msg : Message TARGET_FORK) (sub : Substate),
          RunsContract msg →
          msg.caller ≠ SYSTEM_ADDRESS →
          msg.calldata = wordBytes t →
          ValuePaid msg state →
          minGas ≤ msg.gas → msg.gas < 2 ^ 256 →
          ∃ ended, processMessage (Meter := Nat) TARGET_FORK msg state sub = .ok ended ∧
            ReturnsWord root ended.val

/-! ## 9. I-4 Zero is never valid -/

/-- **I-4 Zero is never valid.** A lookup of the timestamp zero reverts, whatever the storage holds.

The storage is arbitrary, so this covers a contract whose `ts[0]` was never written and equals `t`.

* At every gas, the call fails, returns no data and writes nothing.
* With enough gas, it fails by a revert. -/
def i4_zero_never_valid : Prop :=
  ∃ minGas, minGas ≤ TX_MAX_GAS_LIMIT ∧
    ∀ (msg : Message TARGET_FORK) (gas : Nat) (state : TransactionState) (sub : Substate),
      msg.currentTarget = DEPLOYED_ADDRESS →
      msg.caller ≠ SYSTEM_ADDRESS →
      msg.calldata.size < 2 ^ 256 →
      calldataHead msg.calldata = 0 →
      Spec TARGET_FORK (Start msg gas state sub) fun evm =>
        evm.error ≠ none ∧ evm.output = .empty ∧ ReadOnly state sub evm ∧
          (minGas ≤ gas → gas < 2 ^ 256 → evm.error = some .revert)

/-! ## 10. I-5 Slot range -/

/-- The storage key `key` of the account `address` was accessed, by EIP-2929.

SLOAD and SSTORE both record the key that they access. -/
def Accessed (sub : Substate) (address : Address) (key : EthLib.Base.Bytes32) : Prop :=
  key ∈ sub.accessedStorageKeys.getD address ∅

/-- **I-5 Slot range.** The contract accesses only slots 0 to 16381, and its buffers do not overlap.

Take any call, by any caller, with any calldata and gas. Each storage key that it accesses, by a
read or by a write, is one of the contract's own slots 0 to 16381. No slot serves both as a
timestamp and as a root (T-4).

A key that was accessed before the call leaves no new record. The substate `sub` is arbitrary, so
the statement also covers a call before which no key was accessed.

Both the read path and the write path are covered. `HoldsCode` serves the write path only. -/
def i5_slot_range : Prop :=
  (∀ i j, i < RING_SIZE → j < RING_SIZE → tsSlot i ≠ rootSlot j) ∧
    ∀ (msg : Message TARGET_FORK) (gas : Nat) (state : TransactionState) (sub : Substate),
      msg.currentTarget = DEPLOYED_ADDRESS →
      msg.calldata.size < 2 ^ 256 →
      HoldsCode DEPLOYED_ADDRESS CODE state →
      Spec TARGET_FORK (Start msg gas state sub) fun evm =>
        ∀ address key, Accessed evm.substate address key → ¬Accessed sub address key →
          address = DEPLOYED_ADDRESS ∧
            ∃ slot : U256, slot.toNat ≤ LAST_SLOT ∧ key = slot.toBeBytes

end Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot
