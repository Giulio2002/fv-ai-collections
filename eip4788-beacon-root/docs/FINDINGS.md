# Bytecode Audit & Verification Findings: `eip4788-beacon-root`

> **Verdict / Current Phase**: `PROVED, PENDING AUDIT` | **Contracts**: `1` | **Fork**: `fusaka` | **Package**: `Eip4788BeaconRootVerify`
>
> All findings below are derived strictly from the pinned EVM runtime bytecodes (`data/*.runtime.hex`, `docs/disasm/*.disasm.txt`), treating bytecode — never docs or Solidity source — as ground truth.

---

## 1. Executive Summary

**No `[BUG]` found.** All 18 locked obligations are proved for the pinned 97 bytes, exactly as the specification states them. None was refuted, weakened or given an extra hypothesis. What remains is three documentation errors and four unexpected behaviors. None of them lets anyone forge or change a root in this contract.

What this rests on:

- **Proofs.** `Summary.lean` exports 55 theorems: the 18 obligations, the exact behavior and gas of both paths at every gas value, the theorems behind the findings, and results about whole transactions and blocks. These include lookups that a contract makes in the middle of a transaction. Only `[WEIRD-4]` and two cases of `[WEIRD-1]` have no theorem: a lookup behind a wrapper, and one whose value the caller cannot pay. All 55 depend only on `propext`, `Classical.choice` and `Quot.sound`.
- **The right code.** The pinned bytes equal the code that EthLib transcribes from EIP-4788 (`pinned_code_is_eip_code`). So EthLib's own theorem about chains of accepted blocks, `BeaconRoots.Opening.response_of_written`, is about this code too. It was proved independently of this package and gives the same answers.
- **Testing.** The proofs are about EthLib's model of the EVM. To check that model, 58,893 calls were run on EthLib's interpreter and on a small EVM written separately from it. Outcome, output, gas, refund and storage agree on all of them. The calls are 3,702 edge-case and random ones, and 55,191 for the inputs named in section 2.
  - The accessed storage keys were compared in the first 3,702 calls only, and they differ in 387. All 387 ran out of gas: the small EVM records the key of an `SLOAD` that the frame cannot pay for, and EthLib does not. No caller can see this, because a failed call discards its accessed keys.
- **Assumptions.** Section 2 of `docs/SPEC_DEVIATIONS.md` lists every hypothesis of the theorems, and what goes wrong without it. It also names three that the locked chain statements make without saying so. Theorems now cover all three, except for two facts that it names: that EthLib's blocks have no further steps, and that only F-1 calls had written the storage with which Fusaka started. The assumptions about the rest of the system can all hold: one concrete block meets them from its first system call to its last, with a user's lookup in between (`witness_whole_block`). They also hold for a transaction in which another contract makes the lookup (`witness_nested_lookup`).

### Counts by Category & Severity

| Category | Critical | High | Medium | Low | Info | Total |
|---|---:|---:|---:|---:|---:|---:|
| `[BUG]` Security / Soundness Vulnerability | 0 | 0 | 0 | 0 | 0 | **0** |
| `[INACCURACY]` Spec / Doc / ABI Mismatch | 0 | 0 | 0 | 2 | 1 | **3** |
| `[WEIRD]` Unexpected Bytecode Behavior / Quirk | 0 | 0 | 0 | 2 | 2 | **4** |
| `[CHECK]` Open Proof Obligation / Risky Boundary | 0 | 6 | 1 | 2 | 0 | **9** |

All nine checks are closed: each names the theorems that prove it.

### Quick-Scan Index

| ID | Category | Severity | Contract(s) | Summary (1 line) | Proof Status |
|---|---|---|---|---|---|
| `[INACCURACY-1]` | INACCURACY | Low | `eip4788-beacon-root` | Appendix A describes a Solidity ABI contract; the code has no selectors | `Lean-proved` |
| `[INACCURACY-2]` | INACCURACY | Low | `eip4788-beacon-root` | Roots expire when overwritten, not after a fixed time | `Lean-proved` |
| `[INACCURACY-3]` | INACCURACY | Info | `eip4788-beacon-root` | "The latest F-1 call" must mean the latest completed one | `Lean-proved` |
| `[WEIRD-1]` | WEIRD | Low | `eip4788-beacon-root` | Running out of gas looks like "root not found" | `Lean-proved`; behind a wrapper, `EVM-reproduced` |
| `[WEIRD-2]` | WEIRD | Low | `eip4788-beacon-root` | Run by `DELEGATECALL`, the code answers from the borrower's storage | `Lean-proved` |
| `[WEIRD-3]` | WEIRD | Info | `eip4788-beacon-root` | A read simulated as `SYSTEM_ADDRESS` succeeds with empty data | `Lean-proved` |
| `[WEIRD-4]` | WEIRD | Info | `eip4788-beacon-root` | Harmless leftovers from hand-written assembly | `Opcode-traced` |
| `[CHECK-1]` | CHECK | High | `eip4788-beacon-root` | A read never gives a wrong answer, at any gas | `Lean-proved` |
| `[CHECK-2]` | CHECK | High | `eip4788-beacon-root` | A write stores exactly one pair, inside slots 0 to 16381 | `Lean-proved` |
| `[CHECK-3]` | CHECK | High | `eip4788-beacon-root` | A half-written pair never survives | `Lean-proved` |
| `[CHECK-4]` | CHECK | High | `eip4788-beacon-root` | Only `SYSTEM_ADDRESS` can change storage | `Lean-proved` |
| `[CHECK-5]` | CHECK | High | `eip4788-beacon-root` | Timestamps and roots stay paired over any history of calls | `Lean-proved` |
| `[CHECK-6]` | CHECK | High | `eip4788-beacon-root` | The protocol's call always writes; no other transaction or system call can | `Lean-proved` |
| `[CHECK-7]` | CHECK | Medium | `eip4788-beacon-root` | On a whole chain, a read returns the root the protocol supplied, also in the middle of a transaction | `Lean-proved` |
| `[CHECK-8]` | CHECK | Low | `eip4788-beacon-root` | Exact gas floors: 4,320 for a read, 44,251 for a write | `Lean-proved` |
| `[CHECK-9]` | CHECK | Low | `eip4788-beacon-root` | The specification is not vacuous | `Lean-proved` |

---

## 2. Security Vulnerabilities (`[BUG]`)

**None found.** These attack classes were checked and cleared. The tests tried specific inputs, and the theorems cover all of them. Theorem names are in `Eip4788BeaconRootVerify.Summary`.

| Attack class | What was tried | What stops it | Proved by |
|---|---|---|---|
| **T-1** Forged root | All 160 callers that differ from `SYSTEM_ADDRESS` in one bit, the contract itself, 0 and 1 | `0x00–0x19` compares the full caller. Both `SSTORE`s sit behind that one jump. | `Eip4788BeaconRoot_i1_write_authority`, `System_user_transaction_cannot_write` |
| **T-2** Zero timestamp | `t = 0` on empty storage and with junk in slots 0 and 8191 | `0x27–0x2b` rejects zero before any `SLOAD`. | `Eip4788BeaconRoot_i4_zero_never_valid` |
| **T-3** Stale root | Lookups 8191, 2^64·8191 and other multiples of 8191 away from the stored timestamp, and all 256 stored timestamps that differ from `t` in one bit | `0x35` compares all 256 bits. | `Eip4788BeaconRoot_i3_correct_answer`, `System_end_to_end_correct_answer`, `mid_transaction_correct_answer` |
| **T-4** Buffer overlap | Timestamps with index 0 and 8190, and random ones | Timestamps use slots 0–8190 and roots 8191–16381. | `Eip4788BeaconRoot_i5_slot_range` |
| **T-5** Malformed calldata | Lengths 0–31, 33–69, 95–97 and 1,000 | `0x1a–0x20` accepts exactly 32 bytes. | `Eip4788BeaconRoot_f2_get_reverts` |
| Stored root cannot be read | A lookup of a stored timestamp from nine callers other than `SYSTEM_ADDRESS`, with and without value | The read path uses neither the value nor the caller. | `Eip4788BeaconRoot_i3_available`, `System_end_to_end_available` |
| Half-written pair | A write at every gas value below its floor: 0–44,250 on fresh slots, 0–10,050 on used ones | The frame runs out of gas, and the failed call is rolled back. | `Eip4788BeaconRoot_f1_set_atomic` |
| Reentrancy, failed external calls | Search for call and create opcodes | There are none. | `no_external_call` |
| Lost or stolen ether | A read with 5 wei, successful and reverted | A failed call returns its value. The value of a successful call stays in the contract, which cannot send ether (Q-4). | `quirk_4_value_stays`, `no_external_call` |
| Arithmetic overflow | Largest index | `8190 + 8191 = 16381`, and the modulus is a non-zero constant. | `Eip4788BeaconRoot_i5_slot_range`, `read_frame_exact`, `write_frame_exact` |

---

## 3. Spec, Documentation & ABI Inaccuracies (`[INACCURACY]`)

Everything else in `docs/SPEC.md` matches the bytecode: the size, the hash, F-1, F-2, I-1, I-4, I-5 and the arithmetic section. I-2 and I-3 match once they are read as `[INACCURACY-3]` says. F-2 leaves out one outcome, running out of gas, which is `[WEIRD-1]`.

### `[INACCURACY-1]` (Low) — Appendix A describes a Solidity ABI contract, but the code has no selectors

- **TL;DR**: Appendix A names a solc-compiled `BeaconRootsPredeploy` and says unmatched calldata must revert. The bytecode matches no selectors at all, and an ABI-encoded lookup always reverts.
- **Where**: `eip4788-beacon-root` · PCs `0x00–0x23` · `docs/SPEC.md:56`, `docs/SPEC.md:58`, `docs/SPEC.md:61`
- **Spec / Doc Claim**: "Generated from the verified contract ABI", "`BeaconRootsPredeploy` (solc 0.8.35)", "unmatched calldata must revert".
- **Actual Bytecode**: The code looks at the caller (`0x00–0x19`), then at the calldata size (`0x1a–0x20`), and never at a selector.
  - From `SYSTEM_ADDRESS`, any calldata succeeds, even none.
  - From anyone else, any 32 bytes are read as a timestamp, whatever the first four are.
  - A selector plus one argument is 36 bytes, so it reverts at `0x21–0x23` after 46 gas.
  - Nothing looks like solc output: there is no dispatcher, no free-memory pointer and no metadata.
- **Impact**: A client generated from this appendix would make calls that always revert. The appendix also contradicts `docs/SPEC.md:5`, `docs/SPEC.md:30` and quirk Q-5. No root or fund is at risk.
- **Verification Status**: `Lean-proved (Eip4788BeaconRootVerify.Summary.inaccuracy_1_abi_call_reverts, Eip4788BeaconRootVerify.Summary.inaccuracy_1_system_accepts_any_calldata)`
- **Recommendation**: Replace the appendix with: "No ABI, selectors or events. `SYSTEM_ADDRESS` may send any calldata. Everyone else must send exactly 32 bytes, the big-endian timestamp."

### `[INACCURACY-2]` (Low) — Roots expire when they are overwritten, not after a fixed time

- **TL;DR**: Q-3 says retention is time-based. The read path never looks at the current time, so an old root stays readable until a later block reuses its index.
- **Where**: `eip4788-beacon-root` · PCs `0x24–0x48` (the read path, which has no `TIMESTAMP`), `0x56`, `0x5f` (the only overwrites) · `docs/THREAT_MODEL.md:40`
- **Spec / Doc Claim**: "Retention is time-based. With 12-second slots, a timestamp's index is reused after 8,191 slots (about 27 hours)".
- **Actual Bytecode**: A read only checks that the stored timestamp equals `t` (`0x35`). On any chain, a lookup of a non-zero `t` with enough gas succeeds exactly when the newest block with the index of `t` has the timestamp `t`. If the slot that would reuse the index is missed, the root stays for at least another 8,191 slots.
  - Proved on a chain with slot 8,191 missed: at slot 16,381, which is 54.6 hours after slot 0, a lookup of slot 0 still succeeds. A lookup of slot 1 reverts.
- **Impact**: A consumer that relies on the revert as an age limit can accept a root that is at least twice as old as it expects, with no upper limit. The root is still the right one for its timestamp.
  - Each further missed slot at the same index adds another 27 hours.
  - If 1% of slots are missed at random, about 80 of the 8,191 indexes hold a root older than 27 hours at any time, and about one holds a root older than 54 hours.
- **Verification Status**: `Lean-proved (Eip4788BeaconRootVerify.Summary.inaccuracy_2_expires_when_overwritten, Eip4788BeaconRootVerify.Summary.inaccuracy_2_old_root_still_readable)`
- **Recommendation**: Reword Q-3: "A root stays readable until a later block reuses its index. With 12-second slots that is 8,191 slots, or longer if that slot is missed." Define "unexpired" in `docs/THREAT_MODEL.md:32` the same way. Consumers that need a maximum age must compare `t` with `block.timestamp` themselves.

### `[INACCURACY-3]` (Info) — "The latest F-1 call" must mean the latest completed one

- **TL;DR**: I-2 and I-3 say that a stored root comes from "the latest F-1 call" at its timestamp. An F-1 call that fails stores nothing, so it does not count.
- **Where**: `eip4788-beacon-root` · PCs `0x4d–0x60` (the write path) · `docs/SPEC.md:36`, `docs/SPEC.md:37`
- **Spec / Doc Claim**: "`root[k]` is the calldata of the latest F-1 call made at timestamp `ts[k]`", and "exactly the one supplied by the latest F-1 call at timestamp `t`".
- **Actual Bytecode**: An F-1 call fails if it has too little gas or is static, and its writes are then rolled back. Say that a call stores root A at time `T`, and that a second F-1 call at `T` runs out of gas. The second one is the latest F-1 call, but the contract still returns A.
- **Impact**: None on a real chain, because the protocol's call always completes (`System_protocol_call_stores_root`). Taken literally, though, the two invariants are false.
- **Verification Status**: `Lean-proved (Eip4788BeaconRootVerify.Summary.Eip4788BeaconRoot_f1_set_atomic)`. `check_3_half_pair_inside_the_frame` has a concrete F-1 call that fails and stores nothing.
- **Recommendation**: Write "the latest completed F-1 call" in I-2 and I-3. The locked `recordCall` already counts only completed calls.

---

## 4. Weird & Unexpected Bytecode Behaviors (`[WEIRD]`)

**Known quirks from `docs/THREAT_MODEL.md`, checked against the bytecode:**

| Quirk | Holds? | Detail | Proved by |
|---|---|---|---|
| **Q-1** Parent root | Yes | The code stores the word that the protocol sends, unchanged. A block's transactions can already read the root stored for that block. | `block_start_stores_root`, `root_readable_in_its_block` |
| **Q-2** Missed slots | Yes | The lookup reverts at `0x39–0x3b`, after at most 2,204 gas. | `read_message_exact` |
| **Q-3** Retention | Partly | See `[INACCURACY-2]`. | `inaccuracy_2_expires_when_overwritten` |
| **Q-4** Locked ETH | Yes | There is no `CALLVALUE`. The value of a successful call stays in the contract for good, and a failed call returns it. | `quirk_4_value_stays`, `no_external_call` |
| **Q-5** Any set calldata | Yes | Short calldata is padded with zeros. A zero root then reads back as a success with 32 zero bytes. | `inaccuracy_1_system_accepts_any_calldata`, `read_message_exact` |

### `[WEIRD-1]` (Low) — Running out of gas looks like "root not found"

- **TL;DR**: A read that gets too little gas fails with no data, just like a read of a missing root. Only the leftover gas can tell the two apart.
- **Where**: `eip4788-beacon-root` · PCs `0x34`, `0x42`, `0x3b` · opcodes `SLOAD`, `SLOAD`, `REVERT`
- **Trigger**: A lookup of a stored `t` with less than 4,320 gas when both slots are cold. The floor is 2,320 if one of the two slots is warm, and 320 if both are.
- **Observed Behavior**:

  | Call | Success flag | Return data | Gas left |
  |---|---:|---:|---:|
  | Stored `t`, 4,320 gas | 1 | 32 bytes | 0 |
  | Stored `t`, 4,319 gas | 0 | 0 bytes | 0 |
  | Missing `t`, 4,319 gas | 0 | 0 bytes | 2,115 |

  Forwarding all the gas does not prevent it. In the next table a sender calls an outer contract, which asks a wrapper contract, which makes the lookup and returns its success flag. Every call forwards all its gas, and the root is stored. At the gas limits in the last column, the transaction succeeds and the outer contract records "not found":

  | Gas the wrapper spends before the lookup | What the outer contract does with the answer | Gas limits with a false "not found" |
  |---:|---|---:|
  | 34,425 | emits an event | none |
  | 43,250 | emits an event | 71,878–74,883 |
  | 292,800 | overwrites a used storage slot | none |
  | 317,250 | overwrites a used storage slot | 349,426–353,233 |

- **Impact**: The contract itself fails closed. Its callers can fail open in two ways:
  - A caller caps the gas below 4,320 and takes failure as proof of a missed slot.
  - A wrapper passes the false answer on. A contract that makes the lookup itself and forwards all its gas has at most 68 gas left after a false "not found". It can return that answer, but not act on it. A contract further out keeps one 64th of its own gas, and can act on it. The sender of the transaction can cause this through the gas limit.
- **Verification Status**: `Lean-proved (Eip4788BeaconRootVerify.Summary.weird_1_out_of_gas_looks_missing, Eip4788BeaconRootVerify.Summary.weird_1_false_missing_leaves_68)` for the lookup and for the 68 gas. `EVM-reproduced` for the wrapper and for a value that cannot be paid, with EthLib's `processTransaction` (`rounds/prover-scratch/weird1/`).
- **Recommendation**:
  - Do not cap the gas of a lookup, and do not treat a failed lookup as proof that a slot was missed.
  - A wrapper must forward all its gas, and must revert if a lookup fails and 68 gas or less is left. With this guard, both false answers in the table are gone, and missing roots are still reported.
  - Send no value with a lookup. If the caller cannot pay the value, the call fails before the contract runs, and gives back the gas it was given. That looks like a missing root, and the guard does not catch it. For example, in a transaction with a gas limit of 100,000, a contract that holds 1,000 wei sends 1,001 with the lookup of a stored root. It gets flag 0 and no data, and has 69,487 gas left.
  - Formal specs must allow out of gas as a third outcome, as `f2_get_sound` does.

### `[WEIRD-2]` (Low) — Borrowed code answers from the borrower's storage

- **TL;DR**: Run through `DELEGATECALL`, `CALLCODE` or an EIP-7702 delegation, the code reads the borrowing account's own slots. It can then return any word stored there as a "root".
- **Where**: `eip4788-beacon-root` · PCs `0x34`, `0x42` · opcode `SLOAD`, with no `ADDRESS` check anywhere
- **Trigger**: A borrower whose slot `t mod 8191` holds `t`. The proof uses slot 5 = `5`, slot 8196 = `0xbad` and calldata `5`.
- **Observed Behavior**: By `DELEGATECALL`, the borrower gets success and the word `0x…0bad`. By `STATICCALL` from the same frame, the lookup reverts, because the contract itself has never stored a root.
- **Impact**: The contract's own storage is not affected. Invariant I-3 does not hold for the borrower, because the answer comes from its own storage and not from the protocol. `docs/SPEC.md` does not mention this limit.
- **Verification Status**: `Lean-proved (Eip4788BeaconRootVerify.Summary.weird_2_borrowed_code_answers)`
- **Recommendation**: Look roots up with `CALL` or `STATICCALL` only, and say so in `docs/SPEC.md`. The locked specs already leave borrowed code out (`RunsAtContract`). `read_frame_exact` describes it for any borrower.

### `[WEIRD-3]` (Info) — A read simulated as `SYSTEM_ADDRESS` succeeds with empty data

- **TL;DR**: `SYSTEM_ADDRESS` always takes the write path. A simulated lookup with that sender succeeds but returns nothing.
- **Where**: `eip4788-beacon-root` · PCs `0x00–0x19`, `0x4d–0x60` · opcodes `CALLER`, `EQ`, `JUMPI`, `STOP`
- **Trigger**: An `eth_call` or trace with `from = 0xfffffffffffffffffffffffffffffffffffffffe` and a stored `t` as calldata.
- **Observed Behavior**: Success with 0 bytes. From an ordinary sender, the same call returns the 32-byte root.
- **Impact**: Off-chain only. No transaction can have this sender (A-1), and a simulation discards its writes. A tool that decodes missing data as zero would show a zero root.
- **Verification Status**: `Lean-proved (Eip4788BeaconRootVerify.Summary.weird_3_system_read_is_empty)`
- **Recommendation**: Simulate lookups from any other address, and treat any return size other than 32 bytes as an error.

### `[WEIRD-4]` (Info) — Harmless leftovers from hand-written assembly

- **TL;DR**: The code spends a few bytes more than it needs and leaves a value on the stack at two of its reverts. Neither changes what it does.
- **Where**: `eip4788-beacon-root` · PCs `0x2c`, `0x3d`, `0x4e`, `0x5a` (`PUSH3 0x001fff`) · `0x21–0x23`, `0x39–0x3b`, `0x4a–0x4c` (`PUSH0 PUSH0 REVERT`)
- **Trigger**: Any call.
- **Observed Behavior**: The constant 8191 is pushed four times with a needless leading zero byte. The same revert stub appears three times. The stack still holds the index at `0x3b` and `t` at `0x4c`.
- **Impact**: None.
- **Verification Status**: `Opcode-traced`
- **Recommendation**: Nothing for integrators. Proofs of the revert paths must allow a non-empty stack.

---

## 5. High-Priority Verification Checks (`[CHECK]`)

Ordered from the riskiest boundary to the full system. All are proved. Theorem names are in `Eip4788BeaconRootVerify.Summary`.

### `[CHECK-1]` (High) — A read never gives a wrong answer, at any gas

- **Target**: `eip4788-beacon-root` / `Spec/Eip4788BeaconRoot.lean::f2_get_sound`, `f2_get_returns`, `f2_get_reverts`, `i4_zero_never_valid`
- **Why it matters**: Rules out a missing zero check (T-2), a truncated comparison (T-3), a wrong size check (T-5) and a partial answer when gas runs low.
- **Required Hypotheses**: The code runs at the contract's address, the caller is not `SYSTEM_ADDRESS`, and the calldata is shorter than 2^256 bytes. The "with enough gas" parts hold from 4,320 gas.
- **Status**: `Lean-proved (Eip4788BeaconRoot_f2_get_sound, Eip4788BeaconRoot_f2_get_returns, Eip4788BeaconRoot_f2_get_reverts, Eip4788BeaconRoot_i4_zero_never_valid)`

### `[CHECK-2]` (High) — A write stores exactly one pair, inside slots 0 to 16381

- **Target**: `eip4788-beacon-root` / `Spec/Eip4788BeaconRoot.lean::f1_set`, `i5_slot_range`
- **Why it matters**: Rules out overlapping buffers (T-4), a third written slot, and logs or transient storage left behind.
- **Required Hypotheses**: The contract is deployed (`HoldsCode`) and the calldata is shorter than 2^256 bytes. `f1_set` also needs `SYSTEM_ADDRESS` as the caller, a non-static call and 44,251 gas.
- **Status**: `Lean-proved (Eip4788BeaconRoot_f1_set, Eip4788BeaconRoot_i5_slot_range)`

### `[CHECK-3]` (High) — A half-written pair never survives

- **Target**: `eip4788-beacon-root` / `Spec/Eip4788BeaconRoot.lean::f1_set_atomic`
- **Why it matters**: A new timestamp beside an old root would be a wrong answer. Inside the frame this state does occur, with 22,137 to 44,250 gas on fresh slots or 5,037 to 10,050 on used ones. Only the rollback of the failed call removes it.
- **Required Hypotheses**: The statement is about the whole message (`processMessage`). The same claim about the frame alone is false, as `check_3_half_pair_inside_the_frame` shows with 10,050 gas.
- **Status**: `Lean-proved (Eip4788BeaconRoot_f1_set_atomic, check_3_half_pair_inside_the_frame)`

### `[CHECK-4]` (High) — Only `SYSTEM_ADDRESS` can change storage

- **Target**: `eip4788-beacon-root` / `Spec/Eip4788BeaconRoot.lean::i1_write_authority`
- **Why it matters**: Rules out a forged root (T-1).
- **Required Hypotheses**: The contract is deployed. There is no bound on the calldata size, so the proof covers every size, although `CALLDATASIZE` counts modulo 2^256.
- **Status**: `Lean-proved (Eip4788BeaconRoot_i1_write_authority)`

### `[CHECK-5]` (High) — Timestamps and roots stay paired over any history of calls

- **Target**: `eip4788-beacon-root` / `Spec/Eip4788BeaconRoot.lean::i2_pairing`, `i3_correct_answer`, `i3_available`
- **Why it matters**: Rules out a stale or mismatched root after the buffer wraps (T-3), and a stored root that cannot be read, which the threat model rates High.
- **Required Hypotheses**: The history starts from empty storage. Timestamps may repeat, go backwards or be zero; only `i3_available` asks for `t ≠ 0`.
- **Status**: `Lean-proved (Eip4788BeaconRoot_i2_pairing, Eip4788BeaconRoot_i3_correct_answer, Eip4788BeaconRoot_i3_available)`

### `[CHECK-6]` (High) — The protocol's call always writes; no other transaction or system call can

- **Target**: `eip4788-beacon-root` / `Spec/System.lean::protocol_call_stores_root`, `user_transaction_cannot_write`, `other_system_call_cannot_write`
- **Why it matters**: Extends T-1 from one call to everything a real transaction can do, at any call depth.
- **Required Hypotheses**: A-1 for every frame that runs at the contract (`notSystem`). No deployed code may collide with this one under Keccak-256 (`noCollision`), which `docs/SPEC.md` does not list as an assumption. For the other system calls of a Fusaka block, neither has to be assumed. The called contracts must hold the code of their EIPs instead, and a few more conditions apply:
  - the call to EIP-2935 at the start of the block meets both, if the block number is below 2^256 (`witness_eip2935_call`);
  - the calls to EIP-7002 and EIP-7251 at its end keep this contract without them, if the state holds the code of every account and both request queues are well formed (`block_end_keeps_contract`).
- **Status**: `Lean-proved (System_protocol_call_stores_root, System_user_transaction_cannot_write, System_other_system_call_cannot_write, block_start_stores_root, block_end_keeps_contract, witness_eip2935_call)`

### `[CHECK-7]` (Medium) — On a whole chain, a read returns the root the protocol supplied

- **Target**: `eip4788-beacon-root` / `Spec/System.lean::end_to_end_storage`, `end_to_end_correct_answer`, `end_to_end_available`
- **Why it matters**: This is the property that integrators rely on. It fails if the per-call results do not combine.
- **Required Hypotheses**: Those of `[CHECK-6]` for every step of the chain. The locked statements make three more assumptions. Theorems now cover them, except for the two facts in italics:
  - Between its calls and transactions, a block leaves the contract alone. This holds for the withdrawals, the rewards and the start of the next block (`withdrawals_continue_chain`, `rewards_continue_chain`, `next_block_continues_chain`). *That a block has no other such step is read from EthLib's source.*
  - A lookup sees the storage that the contract had before the transaction. This holds for every call that a contract makes to it in the middle of a user transaction (`mid_transaction`). Such a lookup returns the right root (`mid_transaction_correct_answer`), and a recent root can be read with 4,320 gas (`mid_transaction_available`). A transaction that calls the contract directly sees that storage too (`direct_transaction`), and returns the right root if it succeeds (`direct_transaction_correct_answer`).
  - The chain starts at empty storage. It may also start from any storage that F-1 calls wrote (`chain_from_history`). *That Fusaka started from such a storage is assumed.*

  The two theorems about whole lookup transactions need a few more hypotheses, such as the checks that a block makes before it includes a transaction. `docs/SPEC_DEVIATIONS.md` lists them.
- **Status**: `Lean-proved (System_end_to_end_storage, System_end_to_end_correct_answer, System_end_to_end_available, withdrawals_continue_chain, rewards_continue_chain, next_block_continues_chain, chain_from_history, mid_transaction, mid_transaction_correct_answer, mid_transaction_available, direct_transaction, direct_transaction_correct_answer, lookup_transaction_returns_root, root_readable_in_its_block)`

### `[CHECK-8]` (Low) — Exact gas floors: 4,320 for a read, 44,251 for a write

- **Target**: `eip4788-beacon-root` / no locked definition; stated in `Proofs/Eip4788BeaconRoot/Floors.lean`
- **Why it matters**: `gas_bounds` is a target in `harness_manifest.json`, but the locked specs only bound the gas by 16,777,216 for a read and 30,000,000 for a write. `[WEIRD-1]` depends on the exact numbers.
- **Required Hypotheses**: Fusaka gas prices. For the write, a deployed contract and a non-static call.
- **Status**: `Lean-proved (check_8_answer_floor, check_8_revert_floor, check_8_store_floor, read_frame_exact, write_frame_exact)`

  | Least gas that is always enough for | Gas |
  |---|---:|
  | a valid lookup to return the root | 4,320 |
  | an invalid lookup to revert | 2,204 |
  | the protocol's call to store the pair | 44,251 |

  One gas less fails for some input in each row. The floor can also be higher than the gas used: rewriting an unchanged pair uses 4,451 gas but needs 4,552, because `SSTORE` refuses to run with 2,300 gas or less.

### `[CHECK-9]` (Low) — The specification is not vacuous

- **Target**: `eip4788-beacon-root` / `Spec/System.lean::non_vacuous`
- **Why it matters**: A theorem whose hypotheses cannot hold says nothing. `non_vacuous` has one real write, one successful read and one revert at `t + 8191`. The witnesses add the hypotheses about the rest of the system: a whole block with its four system calls and a user's lookup, a transaction in which another contract makes the lookup, and every direct call by an ordinary sender.
- **Required Hypotheses**: None for `System_non_vacuous`, `witness_whole_block` and `witness_nested_lookup`, which build a concrete world. `witness_direct_call` asks for a transaction without delegations, and that no stored word is a Keccak-256 collision with the code.
- **Status**: `Lean-proved (System_non_vacuous, witness_whole_block, witness_nested_lookup, witness_direct_call)`
