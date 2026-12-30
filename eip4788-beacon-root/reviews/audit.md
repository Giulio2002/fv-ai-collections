# Audit report, round 3: `eip4788-beacon-root`

**No bug, and nothing that blocks.** The 97 pinned bytes do what the locked specification says. All 18 locked obligations are proved exactly as they are locked, all ten mechanical gates pass, and the findings of round 2 are fixed.

I found four minor points, all in documents and comments (P2-1 to P2-4). None changes what the bytecode does or what a theorem says, so they do not hold up the verdict: every lead is closed, no hypothesis hides a flaw, no proof is missing or vacuous, and no gate failed. The appendix has two tested patches for them.

**What the result still rests on.** The documents name all four:

- No user transaction reaches the contract with `SYSTEM_ADDRESS` as the caller (A-1, `notSystem`).
- No other deployed code has the Keccak-256 hash of this code (`noCollision`).
- Before Fusaka, only the protocol's own calls had written the contract's storage (`written`).
- EthLib models the EVM of Fusaka correctly.

**One side effect of my work.** My clean build refreshed 14 Git index files in the shared packages under `/opt/template`. No content changed. Section 6 has the details.

In this report, a *read* is a call by anyone but `SYSTEM_ADDRESS`, and a *write* is a call by `SYSTEM_ADDRESS`. Lean paths are relative to `Eip4788BeaconRootVerify/`. `gate-report.md` and `prover-handoff.md` are those of round 3.

---

## 1. Bugs, Inaccuracies & Weird Behaviors Summary

### Bugs

None. There is no `docs/COUNTEREXAMPLE.md`, no `[BUG]` card and no `counterexample_*` theorem, and I found nothing that should have been one.

### New in this round

All four are minor, and none is about the bytecode.

| # | What | Where | Item |
|---|---|---|---|
| 1 | A test is said to use nine callers. It used eight different ones. | `docs/FINDINGS.md:66` | P2-1 |
| 2 | The transactions of the two big witnesses are not signed, and no document says so. Two comments suggest that a block would include them. | `Proofs/System/WholeBlock.lean:210`, `Proofs/System/NestedLookup.lean:755` | P2-2 |
| 3 | The list of all hypotheses leaves out one field of `LookupTransaction`, and a comment describes that structure loosely. | `docs/SPEC_DEVIATIONS.md:82`, `Summary.lean:388` | P2-3 |
| 4 | That a block has no other step is "read from EthLib's source, not proved". It can be proved, and I did. | `docs/SPEC_DEVIATIONS.md:62`, `:107`, `docs/FINDINGS.md:19`, `:246` | P2-4, optional |

### Already documented, and confirmed against the bytes

| Finding | How I confirmed it |
|---|---|
| `[INACCURACY-1]` No selectors | The code has no `PUSH4` and compares no selector. In my test calls, all 4,284 reads whose calldata is not 32 bytes, and that had the 46 gas they need, revert with no data. |
| `[INACCURACY-2]` Roots expire when overwritten | `TIMESTAMP` occurs only at `0x52` and `0x54`, on the write path. I recomputed the 27 and 54.6 hours and the estimates for missed slots. |
| `[INACCURACY-3]` "Latest" means "latest completed" | None of the 20,582 failed writes in my test calls changed the storage. |
| `[WEIRD-1]` Out of gas looks like "not found" | Every boundary in the table of gas limits is the same on my own EVM, and both "none" rows hold at every gas limit up to 100,000 and 400,000. The recommended guard removes both false answers and still reports missing roots (tried in steps of 97 gas, and at every value around the boundaries). The example with an unpayable value is right too: 69,487 gas left. |
| `[WEIRD-2]` Borrowed code answers from the borrower's storage | In 11,855 of my test calls another account runs the code. Both interpreters use that account's slots. |
| `[WEIRD-3]` A read as `SYSTEM_ADDRESS` succeeds with no data | No call from `SYSTEM_ADDRESS` returned data. All of them take the jump at `0x19`. |
| `[WEIRD-4]` Harmless leftovers | `PUSH3 0x001fff` is at `0x2c`, `0x3d`, `0x4e` and `0x5a`. The index is still on the stack at `0x3b`, and `t` at `0x4c`. |
| `[CHECK-1]` to `[CHECK-9]` | Each theorem that a card names is exported and says what the card says. The gas floors (4,320, 2,204 and 44,251) hold on my own EVM too, and one gas less fails. |

### Leads that I followed and closed

- **Would the locked specification notice a wrong byte?** Yes. I replaced each of the 97 bytes by each of the 255 other values. I tested these 24,735 mutants against executable versions of the locked predicates that I wrote. 24,579 of them break one. With enough gas, the other 156 behave like the original: they change an operand that is unused or zero either way, a `SWAP1` where `DUP2` does the same, or the final `STOP`.
- **Can a block touch the contract in a way that no theorem covers?** No. I proved that every Fusaka block that EthLib accepts is a step of the chain that the theorems are about, under the hypotheses listed in P2-4.
- **Does the guard of `[WEIRD-1]` miss the call depth limit?** At depth 1,024 a call fails and gives its gas back, and the guard would not notice. No transaction gets that deep. Each call passes on at most 63/64 of the gas, so from the cap of 16,777,216 less than 100 gas is left after 794 nested calls.
- **Does EthLib differ from the execution specs?** In one place that I came across, and nobody can see it. EthLib does not record the storage key of an `SLOAD` that the frame cannot pay for, and the execution specs do. A failed call discards its recorded keys. My own EVM does as EthLib does, so the comparison in section 5 does not show this. `docs/FINDINGS.md:18` reports the same for 387 of the Prover's test calls. That is right: all 387 are reads that ran out of gas, with one extra key each.

---

## 2. Checklist results

| Item | Result | Evidence |
|---|---|---|
| **1.** Every hypothesis of every theorem in `Summary.lean` | PASS | Section 3. None hides a bug, an inaccuracy or a weird behavior. |
| **1.** Disassembly against `docs/SPEC.md` and `docs/LAYOUT.md` | PASS | My own disassembler gives the same 59 instructions, 23 opcodes and four `JUMPDEST`s (`0x24`, `0x3c`, `0x49`, `0x4d`). The caller check is at `0x00–0x19`, the size check at `0x1a–0x20`, the zero check at `0x27–0x2b` and the 256-bit comparison at `0x35`. The modulus 8191 is at `0x2c` and `0x4e`, and the root offset 8191 at `0x3d` and `0x5a`. The three reverts (`0x23`, `0x3b`, `0x4c`) return no data. Where the documents differ, there is an `[INACCURACY]` card. |
| **1.** Everything is in `docs/FINDINGS.md`, in the template's format | PASS | The counts (0, 3, 4, 9), the index and the 16 cards agree, and no card lacks a field. The statuses are right: `[WEIRD-4]` is `Opcode-traced`, `[WEIRD-1]` is partly `EVM-reproduced`, and the rest is `Lean-proved`. One test description is off (P2-1). |
| **2.** Counterexamples | PASS | There are none to validate. |
| **3.** Gates `bytecode_pin`, `immutable_files`, `spec_proof_separation`, `spec_lock`, `hash_test` | PASS | `gate-report.md:3–6`, `:9`. I repeated each one: my own Keccak-256 gives `0xf57acd40…f4b02c` for the 97 bytes, all 13 hashes in `harness_manifest.json` match, and `Test/Hash.lean:30` prints `CODE OK`. |
| **3.** `Spec/` is clean and faithful | PASS | It imports only `Code`, `Evm.Contract`, `Spec` and EthLib. I compared each locked predicate with `docs/SPEC.md`, and tested their strength with the mutants above. |
| **3.** The locked predicates themselves are proved | PASS | All 18 exports (`Summary.lean:26–78`) have the locked constant as their exact type. |
| **3.** `Proofs/System.lean` ties the parts together | PASS | There is one contract, so its boundaries are with the protocol, with users and with other system contracts. `Proofs/System/` covers the protocol's call (`Calls.lean`), users at any call depth (`MidTransaction.lean`), the other three system calls of a block (`OtherCalls.lean`) and whole chains (`Chain.lean`). |
| **4.** Gates `forbidden_tokens`, `lake_build`, `axioms_audit`, `summary_coverage`, `spec_obligations` | PASS | `gate-report.md:7–8`, `:10–12`. I repeated them too: `lake build --wfail` exits 0 in a clean copy (2,270 jobs), all 55 theorems are audited, and all 57 axiom reports stay within the three allowed axioms. |
| **4.** Every theorem is non-trivial | PASS | `all_pinned_code_sizes` only states the size of the code. All others say something about what the code or EthLib does. |
| **5.** No contradictory preconditions | PASS | `System_non_vacuous` has a write, a successful read and a revert. `witness_whole_block`, `witness_nested_lookup`, `witness_eip2935_call` and `witness_direct_call` meet the assumptions about the rest of the system. |
| **5.** Witnesses for `SpecOn` / `MeetsOk` | PASS | No theorem uses either. The words occur only in two template comments (`Proofs/Eip4788BeaconRoot.lean:7`, `Proofs/System.lean:20`). The contract makes no external call (`no_external_call`). |
| **5.** Theorems link to EthLib's real interpreter | PASS | They are about `processMessage`, `systemCall`, `processTransaction` and `Spec`, which is about the steps of `runFrame`. `Proofs/Eip4788BeaconRoot/Message.lean:68` and `:108` make that link. |
| **5.** `docs/SPEC.md` is covered | PASS | Next table. |

### Coverage of the specification

| Requirement | Bytes | Proved by, in `Summary.lean` |
|---|---|---|
| F-1 Set | `0x4d–0x60` | `Eip4788BeaconRoot_f1_set`, `_f1_set_atomic`, `System_protocol_call_stores_root` |
| F-2 Get | `0x1a–0x4c` | `Eip4788BeaconRoot_f2_get_returns`, `_f2_get_reverts`, `_f2_get_sound` |
| I-1 Write authority (T-1) | `0x00–0x19`, `0x56`, `0x5f` | `Eip4788BeaconRoot_i1_write_authority`, `System_user_transaction_cannot_write`, `System_other_system_call_cannot_write` |
| I-2 Pairing (T-3, T-4) | `0x56`, `0x5f` | `Eip4788BeaconRoot_i2_pairing`, `System_end_to_end_storage` |
| I-3 Correct answer (T-3) | `0x34–0x35`, `0x42` | `Eip4788BeaconRoot_i3_correct_answer`, `System_end_to_end_correct_answer`, `mid_transaction_correct_answer`, `direct_transaction_correct_answer` |
| I-4 Zero (T-2) | `0x27–0x2b`, `0x49–0x4c` | `Eip4788BeaconRoot_i4_zero_never_valid` |
| I-5 Slot range (T-4) | `0x34`, `0x42`, `0x56`, `0x5f` | `Eip4788BeaconRoot_i5_slot_range` |
| Malformed calldata (T-5) | `0x1a–0x23` | `Eip4788BeaconRoot_f2_get_reverts` |
| A stored, unexpired root can be read | `0x24–0x48` | `Eip4788BeaconRoot_i3_available`, `System_end_to_end_available`, `mid_transaction_available` |
| Arithmetic | `0x31`, `0x35`, `0x41`, `0x53`, `0x5e` | `read_frame_exact`, `write_frame_exact` |
| No external calls | no such opcode | `no_external_call` |
| Q-1 to Q-5 | — | The table at `docs/FINDINGS.md:123–127` names a theorem for each. |

### Findings of round 2

| Finding | Now |
|---|---|
| P1-1 (a) The transaction's own call was not covered | Fixed: `direct_transaction` (`Summary.lean:512`) and `direct_transaction_correct_answer` (`:532`). |
| P1-1 (b) `written` was called proved | Fixed: `docs/SPEC_DEVIATIONS.md:63`, `:85` and `:104–106` call it an assumption, and so do `docs/FINDINGS.md:19` and `:248`. |
| P2-1 The guard misses a value that cannot be paid | Fixed: `docs/FINDINGS.md:158`. The numbers are right. |
| P2-2 No witness with an inner call | Fixed: `witness_nested_lookup` (`Summary.lean:346`). |

The Prover asked for a second look at this new Lean code, because the round 2 auditor wrote it (`prover-handoff.md:5`). I read all of `NestedLookup.lean` and the new section of `MidTransaction.lean`, and found nothing wrong. The 37 bytes of the wrapper decode to the program in its comment. `LooksUp` holds only of a frame that really makes a successful lookup. Run on EthLib and on my own EVM, the transaction returns the root and uses 28,129 gas.

---

## 3. The hypotheses of the 55 theorems

Fourteen theorems have no hypothesis: `all_pinned_code_sizes`, `System_non_vacuous`, `jump_destinations`, `pinned_code_is_eip_code`, `inaccuracy_2_old_root_still_readable`, `weird_1_out_of_gas_looks_missing`, `weird_2_borrowed_code_answers`, `weird_3_system_read_is_empty`, `check_3_half_pair_inside_the_frame`, the three `check_8` theorems, `witness_whole_block` and `witness_nested_lookup`. The others use these:

| Hypothesis | What it leaves out | Where that is covered |
|---|---|---|
| The caller is, or is not, `SYSTEM_ADDRESS` | The other path of the jump at `0x19` | Each path has its own theorems, and `[WEIRD-3]` covers a read as `SYSTEM_ADDRESS`. |
| `RunsContract`, or `currentTarget = DEPLOYED_ADDRESS` | Accounts that borrow the code | `[WEIRD-2]`. `read_frame_exact` and `write_frame_exact` hold for any account. |
| `HoldsCode`, `SystemDeployed`, or an account that exists (`write_frame_exact`) | A world without the contract | The chain theorems prove that the code stays. |
| Enough gas | Calls that run out | `f1_set_atomic`, `f2_get_sound`, `read_frame_exact` and `write_frame_exact` hold at every gas. The three `check_8` theorems prove that the floors are the least possible. |
| `isStatic = false`, for a write | Static writes | `f1_set_atomic` and `write_frame_exact` include them. They fail at `0x56`. |
| `calldata.size < 2 ^ 256`, `gas < 2 ^ 256` | Sizes that no call can have | Empty, short and long calldata are all included. No proof of an obligation uses the bound on the gas. |
| `ValuePaid` | Calls that never start, because the caller cannot pay the value | `[WEIRD-1]` says what the caller sees. Any value that can be paid is included. |
| `t ≠ 0`, `timestamp ≠ 0` | The timestamp zero | It always reverts (I-4). |
| `Unexpired`, `Recent` | Roots that a later block overwrote | `inaccuracy_2_expires_when_overwritten` proves that this is the exact condition. |
| EthLib runs the call, transaction or block step to its end (`= .ok …`) | Runs with no result | `System_protocol_call_stores_root`, `read_message_exact`, `block_start_stores_root` and `lookup_transaction_returns_root` prove that there is a result. |
| `UserTransaction`, `OtherSystemCall` | Callers that are `SYSTEM_ADDRESS`, and hash collisions | Assumed, and documented (`docs/SPEC_DEVIATIONS.md:38–39`). Four witnesses meet them. |
| Empty storage at the start (`Trace`, `ChainRun`), or `written` in `chain_from_history` | Storage that something else wrote before Fusaka | Assumed, and documented (`docs/SPEC_DEVIATIONS.md:63`, `:85`, `:104–106`). |
| `now` has the contract's code and storage | A change in the middle of a transaction | `mid_transaction` and `direct_transaction` prove that there is none. |
| `HasCodes`, `HistoryDeployed`, `QueueReady`, a block number from 1 to 2^256 − 1 | Broken states of other system contracts, and the genesis block | About whole blocks only. `witness_whole_block` meets all of them. |
| `LookupTransaction` | Transactions that a block would not include, or that have too little gas for the lookup | One field is missing from the list: P2-3. |
| `apart`, in `witness_direct_call` | A stored word that collides with the code | Documented (`docs/SPEC_DEVIATIONS.md:83`). |
| `sender.running = true`, in the `mid_transaction` theorems | Frames that have halted | EthLib never steps such a frame. |
| `shouldTransferValue = true`, in `quirk_4_value_stays` | Messages that move no value | Only `DELEGATECALL` and the protocol's own system calls. The value of a system call is 0. |
| `paid`, `forwards`, `short`, in `weird_1_false_missing_leaves_68` | Callers that cap the gas of the lookup | The card tells callers not to do that. The bound is tight: with 4,387 gas to share, exactly 68 is left. |
| Fixed inputs of a finding, such as a selector of 4 bytes | Everything that the finding is not about | — |

---

## 4. Actionable findings

### P0

None.

### P1

None.

### P2-1. `docs/FINDINGS.md:66` counts nine callers where there were eight

- **What:** The row "Stored root cannot be read" says that a stored root was looked up "from nine callers other than `SYSTEM_ADDRESS`". The list in `rounds/prover-scratch/fuzz/gen2.py:17` has nine entries, but `SYS^1` and `SYS+1` are the same address, `0xffff…ffff`.
- **Bytes:** `0x00–0x19`, the caller check.
- **Impact:** None. All eight callers get the root, with and without value, and `Eip4788BeaconRoot_i3_available` covers every caller.
- **Next step:** Write "eight" (patch A).

### P2-2. The witness transactions are not signed, and no document says so

- **What:** `lookupTx` (`Proofs/System/WholeBlock.lean:206`) and `wrapperTx` (`Proofs/System/NestedLookup.lean:751`) have `v = r = s = 0`. The comments at `Proofs/System/WholeBlock.lean:210` and `Proofs/System/NestedLookup.lean:755` say that the records below them are "what the inclusion checks give for the transaction". EthLib's `checkInclusion` gives these records only if it is told the sender. Otherwise it answers `invalidSignature`. `prover-handoff.md:54` has the same gap.
- **Impact:** Small. `witness_whole_block` and `witness_nested_lookup` show that the hypotheses of the locked statements can hold, and those say nothing about signatures. But a reader could take the witness block for one that EthLib would accept.
- **What I did about it:** I ran three Fusaka blocks with 17 signed transactions through EthLib's `applyBody`, using the public example key of EIP-155. They include direct lookups, lookups through the same wrapper, one lookup at the gas floor and one just below it. Every result is what my own EVM gives.
- **Next step:** Say it in both comments and in `docs/SPEC_DEVIATIONS.md` (patch A).

### P2-3. One field of `LookupTransaction` is not in the list of hypotheses

- **What:** `docs/FINDINGS.md:19` says that section 2 of `docs/SPEC_DEVIATIONS.md` lists every hypothesis. Its row for `LookupTransaction` (`:82`) leaves out `least`, that the gas limit covers the least gas of the transaction (`Proofs/System/Transactions.lean:293`). Also, `Summary.lean:388` says that `LookupTransaction` "lists what a block checks before it includes the transaction". It leaves out some of these checks, such as the nonce and the signature.
- **Impact:** None on `lookup_transaction_returns_root` and `root_readable_in_its_block`. With fewer checks assumed, they are stronger. For a real lookup, `least` follows from the field `gas`: the floor for 32 bytes of calldata is at most 22,280 gas, and `gas` asks for at least 25,448.
- **Next step:** Add the field to the table, and reword the comment (patch A).

### P2-4. That a block has no other step can be proved (optional)

- **What:** `docs/SPEC_DEVIATIONS.md:62` and `:107` say that this is read from EthLib's source, not proved. That is correct, and I have now proved it. `accepted_block_continues_chain` says: if a chain reaches a state, and EthLib's `stateTransition` accepts a Fusaka block on it, then the chain with exactly that block added reaches the state after it.
- **Hypotheses:** Those of the single steps, and no others: `HasCodes`, `HistoryDeployed`, a block number from 1 to 2^256 − 1, `QueueReady` for both request queues, and `UserTransaction` for each transaction.
- **Checks:** It uses only the three allowed axioms. Three altered versions fail to compile, as they should: one in which the chain does not grow, one in which it grows by two blocks, and one without the assumption `UserTransaction`.
- **Impact:** Of the two facts that the chain statements still take for granted, one goes. `written` stays.
- **Next step:** Apply patch B. It adds `Proofs/System/BlockBody.lean`, one export, one `#print axioms` line and the matching corrections in the documents.

---

## 5. What I ran

All of this was done in this round. "My own EVM" is a small Python interpreter. I wrote it from my knowledge of the EIPs, before I looked at the Prover's.

| Check | Result |
|---|---|
| Clean copy of the workspace, `lake build --wfail` | Exit 0, no warnings |
| `leanchecker` on all 33 modules of the package | Exit 0 |
| Two independent type checkers, nanoda and con-leche, on the 57 audited theorems and everything they depend on | Both accept all declarations. nanoda was set to reject any axiom but the three. It also reports that it could not print the axioms, which is a display step. |
| Own scan of the 34 Lean files | None of the forbidden constructs. The only `#eval` is the harness's hash test. |
| The 14 packages against `lake-manifest.json` | All at the pinned commits, and their source files equal those commits |
| EthLib's `processMessage` against my own EVM, 86,556 calls | No difference in outcome, output, gas, refund, storage, recorded keys, number of logs, transient storage or balance. No wrong answer, no storage change by a read or by a failed write, and no key above 16381. |
| Three signed blocks through EthLib's `applyBody`, with the contract as fee recipient and withdrawal target | Same results, storage and balances as on my own EVM |
| All 24,735 single-byte mutants | Section 1 |
| Gas figures in `docs/LAYOUT.md` and `docs/FINDINGS.md` | Recomputed by hand and on my own EVM. All correct. |
| The Prover's 58,893 stored test calls | As `docs/FINDINGS.md:17–18` says |
| The Prover's three programs in `rounds/prover-scratch/weird1/` | Same output as the stored files |
| Every theorem name and line reference in the documents | All exist and say what is claimed |
| Patches A and B, each alone and both together, on fresh copies | `lake build --wfail` exits 0, all 13 hashed files are unchanged, and every export is audited. Patch B makes it 56 theorems and 58 axiom reports. |

---

## 6. Limits, and one side effect

- **No network.** `data/SOURCE.md` says that the bytes came from the live chain through a public RPC. I did not repeat that. They have the hash that the audit request names, and they equal EthLib's transcription of EIP-4788.
- **The model.** The theorems are about EthLib's EVM. My tests found no difference that matters, but tests are not a proof. I read EthLib only where these proofs use it.
- **The assumptions** at the top of this report stay assumptions. I did not prove `written` for the blocks of Dencun and Pectra.
- **Side effect.** Lake runs `git diff` in each package that it loads. In my first build, this refreshed the file times that Git caches in `/opt/template/.lake/packages/*/.git/index`, 14 files that I had not created. The workspace reaches these packages through its `.lake/packages` link. Afterwards I compared each index with its commit: the same files, with the same contents. Nothing has to be undone. For the patch tests I kept Lake away from these files.
- **Everything else is unchanged.** By hash, the workspace, its `.lake` folder and the `rounds` folder are as I found them, apart from this report. My experiments are in `/tmp/aud3`.

---

## Appendix. The two patches

Save a block as a file and run `patch -p1 < file` in the root of the workspace. The patches are independent of each other, and neither touches a locked file.

### Patch A: wording (P2-1, P2-2, P2-3)

```diff
--- a/Eip4788BeaconRootVerify/Proofs/System/NestedLookup.lean
+++ b/Eip4788BeaconRootVerify/Proofs/System/NestedLookup.lean
@@ -752,7 +752,8 @@
   { nonce := 0, gasPrice := 1, gas := 100000, «to» := some WRAPPER_ADDRESS, value := 0,
     data := wordBytes T, v := 0, r := 0, s := 0 }
 
-/-- What the inclusion checks give for the transaction. -/
+/-- What the inclusion checks give for the transaction, if they are told the sender. The transaction is
+not signed, so they cannot recover it. -/
 def included : Included :=
   { sender := USER, intrinsicGas := intrinsicGas TARGET_FORK USER wrapperTx, gasPrice := 1,
     blobGasUsed := 0 }
--- a/Eip4788BeaconRootVerify/Proofs/System/WholeBlock.lean
+++ b/Eip4788BeaconRootVerify/Proofs/System/WholeBlock.lean
@@ -207,7 +207,8 @@
   { nonce := 0, gasPrice := 1, gas := 100000, «to» := some DEPLOYED_ADDRESS, value := 0,
     data := wordBytes T, v := 0, r := 0, s := 0 }
 
-/-- What the inclusion checks give for the transaction of the user. -/
+/-- What the inclusion checks give for the transaction of the user, if they are told the sender. The
+transaction is not signed, so they cannot recover it. -/
 def included : Included :=
   { sender := USER, intrinsicGas := intrinsicGas TARGET_FORK USER lookupTx, gasPrice := 1,
     blobGasUsed := 0 }
--- a/Eip4788BeaconRootVerify/Summary.lean
+++ b/Eip4788BeaconRootVerify/Summary.lean
@@ -385,7 +385,7 @@
   Proofs.System.OtherCalls.p_block_end env body codes hcode withdrawals consolidations
 
 /-- A user transaction that asks for a stored timestamp succeeds, and its output is the root.
-`LookupTransaction` lists what a block checks before it includes the transaction. -/
+`LookupTransaction` describes such a transaction, with those checks of a block that the proof needs. -/
 theorem lookup_transaction_returns_root {env : BlockEnvironment TARGET_FORK} {block : BlockState}
     {included : Included} {tx : Transaction} {t root : U256}
     (hcode : SystemDeployed (.ofBlock block))
--- a/docs/FINDINGS.md
+++ b/docs/FINDINGS.md
@@ -63,7 +63,7 @@
 | **T-3** Stale root | Lookups 8191, 2^64·8191 and other multiples of 8191 away from the stored timestamp, and all 256 stored timestamps that differ from `t` in one bit | `0x35` compares all 256 bits. | `Eip4788BeaconRoot_i3_correct_answer`, `System_end_to_end_correct_answer`, `mid_transaction_correct_answer` |
 | **T-4** Buffer overlap | Timestamps with index 0 and 8190, and random ones | Timestamps use slots 0–8190 and roots 8191–16381. | `Eip4788BeaconRoot_i5_slot_range` |
 | **T-5** Malformed calldata | Lengths 0–31, 33–69, 95–97 and 1,000 | `0x1a–0x20` accepts exactly 32 bytes. | `Eip4788BeaconRoot_f2_get_reverts` |
-| Stored root cannot be read | A lookup of a stored timestamp from nine callers other than `SYSTEM_ADDRESS`, with and without value | The read path uses neither the value nor the caller. | `Eip4788BeaconRoot_i3_available`, `System_end_to_end_available` |
+| Stored root cannot be read | A lookup of a stored timestamp from eight callers other than `SYSTEM_ADDRESS`, with and without value | The read path uses neither the value nor the caller. | `Eip4788BeaconRoot_i3_available`, `System_end_to_end_available` |
 | Half-written pair | A write at every gas value below its floor: 0–44,250 on fresh slots, 0–10,050 on used ones | The frame runs out of gas, and the failed call is rolled back. | `Eip4788BeaconRoot_f1_set_atomic` |
 | Reentrancy, failed external calls | Search for call and create opcodes | There are none. | `no_external_call` |
 | Lost or stolen ether | A read with 5 wei, successful and reverted | A failed call returns its value. The value of a successful call stays in the contract, which cannot send ether (Q-4). | `quirk_4_value_stays`, `no_external_call` |
--- a/docs/SPEC_DEVIATIONS.md
+++ b/docs/SPEC_DEVIATIONS.md
@@ -79,7 +79,7 @@
 | `HistoryDeployed`, `QueueReady` | The contracts of EIP-2935, EIP-7002 and EIP-7251 hold the code of their EIPs. In the queues of the last two, the head is not past the tail, and the excess plus the count fits a word. | EthLib does not prove what these contracts do. |
 | `HasCodes` | The state holds the code of every account | EthLib cannot load a missing code. |
 | `1 ≤ env.number < 2 ^ 256` | The block is not the genesis block, and its number fits a word | EIP-2935 has no parent block to record, or EthLib's `NUMBER` fails. |
-| `LookupTransaction` | An ordinary account sends the 32 bytes of a timestamp, with no value and no delegation. It can pay for the gas, the price covers the base fee, and 4,320 gas are left for the call. All ether together fits a word. | The block would not include the transaction, the lookup could run out of gas, or a balance in EthLib could overflow. |
+| `LookupTransaction` | An ordinary account sends the 32 bytes of a timestamp, with no value and no delegation. It can pay for the gas, the price covers the base fee, and 4,320 gas are left for the call. The gas limit covers the least gas of the transaction (`least`), which follows from the 4,320 gas when `included` holds the real intrinsic gas. All ether together fits a word. | The block would not include the transaction, the lookup could run out of gas, or a balance in EthLib could overflow. |
 | `apart`, in `witness_direct_call` | No stored word has the Keccak-256 hash of `CODE` | `noCollision` is about the output of every frame, even of one that deploys no code. The output of a lookup is a stored word. |
 | `msg.shouldTransferValue = true`, in `quirk_4_value_stays` | The message moves its value, as every kind of call but `DELEGATECALL` does | `DELEGATECALL` reports a value but moves none. |
 | `written`, in `chain_from_history` | The storage at the start is what a list of F-1 calls wrote | Junk in the storage could pass as a stored pair. |
@@ -91,6 +91,8 @@
 
 They also hold when another contract makes the lookup. In `witness_nested_lookup`, a user calls a small contract that asks for the root of the block with `STATICCALL`. So the theorems about lookups in the middle of a transaction are not empty.
 
+The transactions of both witnesses are not signed (`v = r = s = 0`), so `included` names the sender. A real block takes the sender from the signature and would not include them. No theorem says that a signature is valid.
+
 More generally, `notSystem` and `noCollision` are proved for the call to EIP-2935 in any block (`witness_eip2935_call`), and for any direct call by an ordinary sender that sets no delegation (`witness_direct_call`).
 
 ### Not needed
```

### Patch B: the theorem about whole blocks (P2-4, optional)

```diff
--- a/Eip4788BeaconRootVerify/Proofs/System/BlockBody.lean
+++ b/Eip4788BeaconRootVerify/Proofs/System/BlockBody.lean
@@ -0,0 +1,136 @@
+import Eip4788BeaconRootVerify.Proofs.System.Chain
+import Eip4788BeaconRootVerify.Proofs.System.OtherCalls
+
+/-!
+# A whole block in one theorem
+
+A Fusaka block that EthLib accepts is a step of `ChainRun`: no other kind of step is in it.
+-/
+
+namespace Eip4788BeaconRootVerify.Proofs.System.BlockBody
+
+open EthLib.Base
+open EthLib.Execution.Evm
+open EthLib.Execution.State (BlockState TransactionState State)
+open EthLib.Execution.Blocks
+open EthLib.Execution.Transactions
+open Eip4788BeaconRootVerify.Evm
+open Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot
+open Eip4788BeaconRootVerify.Spec.System
+open Eip4788BeaconRootVerify.Proofs.System.Calls
+open Eip4788BeaconRootVerify.Proofs.System.Chain
+open Eip4788BeaconRootVerify.Proofs.System.OtherCalls
+
+/-- A-1 and "no collision" for each transaction of the block, on the state on which it runs. -/
+def UsersOnly (env : BlockEnvironment TARGET_FORK) (txs : List Transaction) (started : BodyState) :
+    Prop :=
+  ∀ before item, FoldVisits
+      (fun (before : BodyOutput TARGET_FORK) (item : Transaction × Nat) =>
+        applyTransaction env item.2 before item.1 {})
+      ⟨started, .zero, 0, [], [], []⟩ txs.zipIdx before item →
+    ∀ included out,
+      checkInclusion env.chainId env before.gas (.ofBlock before.block) item.1 = .ok included →
+      processTransaction env before.block included item.1 = .ok out →
+      UserTransaction env before.block included item.1 out
+
+/-- The block state after a call that joins a body is that of the call. -/
+theorem joined {body after : BodyState} {tx : TransactionState} (h : body.joinCall tx = .ok after) :
+    after.blockState = tx.incorporateTxIntoBlock.blockState := by
+  obtain ⟨_, -, rfl⟩ := BodyState.joinCall_eq_ok h
+  rfl
+
+/-- **The body of a Fusaka block is a run of `ChainRun`.** It adds exactly one block. -/
+theorem body_continues_chain {config : ChainConfig} {env : BlockEnvironment TARGET_FORK}
+    {block : Block TARGET_FORK Transaction} {start : BlockState}
+    {blocks : List (BlockEnvironment TARGET_FORK)}
+    (chain : ChainRun blocks start) (run : ApplyBodyRun config env block start {})
+    (codes : HasCodes (.ofBlock start)) (history : HistoryDeployed (.ofBlock start))
+    (hpos : 1 ≤ env.number) (hnumber : env.number < 2 ^ 256)
+    (users : UsersOnly env block.transactions run.started)
+    (withdrawals : QueueReady WITHDRAWAL_REQUEST_CONTRACT.address
+      EthLib.Execution.Blocks.WithdrawalRequests.CODE (.ofBlock run.withdrawn.blockState))
+    (consolidations : QueueReady CONSOLIDATION_REQUEST_CONTRACT.address
+      EthLib.Execution.Blocks.ConsolidationRequests.CODE (.ofBlock run.withdrawn.blockState)) :
+    ChainRun (env :: blocks) run.rewarded := by
+  -- The DAO transfer does nothing.
+  have dao : run.transferred = start := by
+    have := run.transferredOk
+    rw [daoTransfer_of_paris_le (by decide)] at this
+    exact (Except.ok.inj this).symm
+  have startedOk := run.startedOk
+  rw [dao] at startedOk
+  -- The two system calls at the start.
+  obtain ⟨after, ran, started⟩ := p_block_start env block.header.parentHash (.init start) codes
+    (p_end_to_end_storage _ _ chain).1 history hpos hnumber
+  rw [startedOk] at ran
+  cases ran
+  have opened : ChainRun (env :: blocks) run.started.blockState := started.chain blocks chain
+  -- The transactions, one by one.
+  have txs : ChainRun (env :: blocks) run.txs.body.blockState := by
+    refine foldlM_ok_invariant_of_visits
+      (P := fun o : BodyOutput TARGET_FORK => ChainRun (env :: blocks) o.body.blockState)
+      (fun before item next visits holds step => ?_) opened run.txsOk
+    obtain ⟨tx, rfl⟩ := applyTransaction_steps step
+    show ChainRun _ tx.body.blockState
+    rw [joined tx.bodyOk]
+    exact .transaction holds tx.outOk (users before item visits _ _ tx.includedOk tx.outOk)
+  -- The withdrawals.
+  obtain ⟨paid, paidOk, joinOk⟩ := run.withdrawnOk (by decide)
+  have withdrawn : ChainRun (env :: blocks) run.withdrawn.blockState :=
+    p_withdrawals (body := run.txs.body.beginBlockAccessIndex
+      (UInt32.ofNat (block.transactions.length + 1))) txs paidOk joinOk
+  -- The two system calls at the end.
+  have inv := bodyInvariant_hasCodes (fork := TARGET_FORK)
+  have codes' : HasCodes (.ofBlock run.withdrawn.blockState) :=
+    inv.join (inv.index _ _ (inv.applyTransactions
+      (inv.startSystemCalls (body := .init start) codes startedOk) run.txsOk))
+      (inv.withdrawalState_rel paidOk) joinOk
+  obtain ⟨ended, read, -, -, step⟩ := p_block_end env run.withdrawn codes'
+    (p_end_to_end_storage _ _ withdrawn).1 withdrawals consolidations
+  obtain ⟨_, soFar, -, readOk, same⟩ := (blockRequests_eq_ok run.requestedOk).2 (by decide)
+  rw [← readRequests_of_pectra (by decide), read] at readOk
+  cases readOk
+  have requested : ChainRun (env :: blocks) run.requested.blockState := by
+    have : run.requested = ended.body := congrArg RequestsOutput.body same
+    rw [this]
+    exact step _ withdrawn
+  -- The rewards.
+  exact p_rewards requested run.rewardedOk
+
+/-- The block state with which a block starts, on the state after its parent. -/
+abbrev fresh (state : State) : BlockState := ⟨state, ∅, ∅, ∅, ∅⟩
+
+/-- **Every block that EthLib accepts at Fusaka is a step of `ChainRun`.** -/
+theorem accepted_block_continues_chain {chain : BlockChain} {block : Block TARGET_FORK Transaction}
+    {checkSeal : Bool} {post : State} {blocks : List (BlockEnvironment TARGET_FORK)}
+    (before : ChainRun blocks (fresh chain.state))
+    (accepted : stateTransition chain block checkSeal = .ok post)
+    (codes : HasCodes (.ofBlock (fresh chain.state)))
+    (history : HistoryDeployed (.ofBlock (fresh chain.state)))
+    (hnumber : 1 ≤ block.header.number ∧ block.header.number < 2 ^ 256)
+    (rest : ∀ hashes, recentHashes chain.recent = .ok hashes →
+      ∀ run : ApplyBodyRun chain.config (blockEnvironment chain.config hashes block.header) block
+          (fresh chain.state) {},
+        UsersOnly (blockEnvironment chain.config hashes block.header) block.transactions
+          run.started ∧
+        QueueReady WITHDRAWAL_REQUEST_CONTRACT.address
+          EthLib.Execution.Blocks.WithdrawalRequests.CODE (.ofBlock run.withdrawn.blockState) ∧
+        QueueReady CONSOLIDATION_REQUEST_CONTRACT.address
+          EthLib.Execution.Blocks.ConsolidationRequests.CODE (.ofBlock run.withdrawn.blockState)) :
+    ∃ hashes, recentHashes chain.recent = .ok hashes ∧
+      ChainRun (blockEnvironment chain.config hashes block.header :: blocks) (fresh post) := by
+  obtain ⟨-, -, hashes, output, _, hHashes, hBody, -, -, rfl⟩ := stateTransition_eq_ok accepted
+  obtain ⟨run, rfl⟩ := applyBody_steps hBody
+  obtain ⟨users, w, c⟩ := rest hashes hHashes run
+  exact ⟨hashes, hHashes, p_next_block
+    (body_continues_chain before run codes history hnumber.1 hnumber.2 users w c)⟩
+
+/-- The environment of that block has the timestamp and the parent beacon root of its header. -/
+theorem header_supplies {config : ChainConfig} {hashes : List Hash32}
+    (header : Header TARGET_FORK) :
+    (blockEnvironment config hashes header).timestamp = header.timestamp ∧
+      parentRoot (blockEnvironment config hashes header) =
+        header.parentBeaconBlockRoot (by decide) :=
+  ⟨rfl, rfl⟩
+
+end Eip4788BeaconRootVerify.Proofs.System.BlockBody
--- a/Eip4788BeaconRootVerify/Proofs/System.lean
+++ b/Eip4788BeaconRootVerify/Proofs/System.lean
@@ -9,6 +9,7 @@
 import Eip4788BeaconRootVerify.Proofs.System.WholeBlock
 import Eip4788BeaconRootVerify.Proofs.System.MidTransaction
 import Eip4788BeaconRootVerify.Proofs.System.NestedLookup
+import Eip4788BeaconRootVerify.Proofs.System.BlockBody
 import Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.NoCalls
 import Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Floors
 import Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Leads
--- a/Eip4788BeaconRootVerify/Summary.lean
+++ b/Eip4788BeaconRootVerify/Summary.lean
@@ -439,6 +439,31 @@
                       codeWrites := ∅, storageClears := ∅ } :=
   Proofs.System.Chain.p_next_block run
 
+/-- Every Fusaka block that EthLib accepts is one step of the chain, so it has no other kind of
+step. The hypotheses are those of the steps: the code of every account, the contract of EIP-2935,
+both request queues, and `UserTransaction` for each transaction of the block. -/
+theorem accepted_block_continues_chain {chain : EthLib.Execution.Blocks.BlockChain}
+    {block : EthLib.Execution.Blocks.Block TARGET_FORK Transaction} {checkSeal : Bool}
+    {post : EthLib.Execution.State.State} {blocks : List (BlockEnvironment TARGET_FORK)}
+    (before : ChainRun blocks (Proofs.System.BlockBody.fresh chain.state))
+    (accepted : EthLib.Execution.Blocks.stateTransition chain block checkSeal = .ok post)
+    (codes : HasCodes (.ofBlock (Proofs.System.BlockBody.fresh chain.state)))
+    (history : HistoryDeployed (.ofBlock (Proofs.System.BlockBody.fresh chain.state)))
+    (hnumber : 1 ≤ block.header.number ∧ block.header.number < 2 ^ 256)
+    (rest : ∀ hashes, EthLib.Execution.Blocks.recentHashes chain.recent = .ok hashes →
+      let env := EthLib.Execution.Blocks.blockEnvironment chain.config hashes block.header
+      ∀ run : EthLib.Execution.Blocks.ApplyBodyRun chain.config env block
+          (Proofs.System.BlockBody.fresh chain.state) {},
+        Proofs.System.BlockBody.UsersOnly env block.transactions run.started ∧
+        QueueReady WITHDRAWAL_REQUEST_CONTRACT.address
+          EthLib.Execution.Blocks.WithdrawalRequests.CODE (.ofBlock run.withdrawn.blockState) ∧
+        QueueReady CONSOLIDATION_REQUEST_CONTRACT.address
+          EthLib.Execution.Blocks.ConsolidationRequests.CODE (.ofBlock run.withdrawn.blockState)) :
+    ∃ hashes, EthLib.Execution.Blocks.recentHashes chain.recent = .ok hashes ∧
+      ChainRun (EthLib.Execution.Blocks.blockEnvironment chain.config hashes block.header :: blocks)
+        (Proofs.System.BlockBody.fresh post) :=
+  Proofs.System.BlockBody.accepted_block_continues_chain before accepted codes history hnumber rest
+
 /-- A chain can start from any storage that F-1 calls wrote. `ChainRun` starts at empty storage and
 runs every block at the target fork, but the contract is older than that fork. So take a state that
 holds the code, and whose storage is what a list of F-1 calls wrote. It is the state of a chain whose
--- a/Eip4788BeaconRootVerify/Test/Axioms.lean
+++ b/Eip4788BeaconRootVerify/Test/Axioms.lean
@@ -58,6 +58,7 @@
 #print axioms Eip4788BeaconRootVerify.Summary.withdrawals_continue_chain
 #print axioms Eip4788BeaconRootVerify.Summary.rewards_continue_chain
 #print axioms Eip4788BeaconRootVerify.Summary.next_block_continues_chain
+#print axioms Eip4788BeaconRootVerify.Summary.accepted_block_continues_chain
 #print axioms Eip4788BeaconRootVerify.Summary.chain_from_history
 #print axioms Eip4788BeaconRootVerify.Summary.mid_transaction
 #print axioms Eip4788BeaconRootVerify.Summary.mid_transaction_correct_answer
--- a/docs/FINDINGS.md
+++ b/docs/FINDINGS.md
@@ -12,11 +12,11 @@
 
 What this rests on:
 
-- **Proofs.** `Summary.lean` exports 55 theorems: the 18 obligations, the exact behavior and gas of both paths at every gas value, the theorems behind the findings, and results about whole transactions and blocks. These include lookups that a contract makes in the middle of a transaction. Only `[WEIRD-4]` and two cases of `[WEIRD-1]` have no theorem: a lookup behind a wrapper, and one whose value the caller cannot pay. All 55 depend only on `propext`, `Classical.choice` and `Quot.sound`.
+- **Proofs.** `Summary.lean` exports 56 theorems: the 18 obligations, the exact behavior and gas of both paths at every gas value, the theorems behind the findings, and results about whole transactions and blocks. These include lookups that a contract makes in the middle of a transaction. Only `[WEIRD-4]` and two cases of `[WEIRD-1]` have no theorem: a lookup behind a wrapper, and one whose value the caller cannot pay. All 56 depend only on `propext`, `Classical.choice` and `Quot.sound`.
 - **The right code.** The pinned bytes equal the code that EthLib transcribes from EIP-4788 (`pinned_code_is_eip_code`). So EthLib's own theorem about chains of accepted blocks, `BeaconRoots.Opening.response_of_written`, is about this code too. It was proved independently of this package and gives the same answers.
 - **Testing.** The proofs are about EthLib's model of the EVM. To check that model, 58,893 calls were run on EthLib's interpreter and on a small EVM written separately from it. Outcome, output, gas, refund and storage agree on all of them. The calls are 3,702 edge-case and random ones, and 55,191 for the inputs named in section 2.
   - The accessed storage keys were compared in the first 3,702 calls only, and they differ in 387. All 387 ran out of gas: the small EVM records the key of an `SLOAD` that the frame cannot pay for, and EthLib does not. No caller can see this, because a failed call discards its accessed keys.
-- **Assumptions.** Section 2 of `docs/SPEC_DEVIATIONS.md` lists every hypothesis of the theorems, and what goes wrong without it. It also names three that the locked chain statements make without saying so. Theorems now cover all three, except for two facts that it names: that EthLib's blocks have no further steps, and that only F-1 calls had written the storage with which Fusaka started. The assumptions about the rest of the system can all hold: one concrete block meets them from its first system call to its last, with a user's lookup in between (`witness_whole_block`). They also hold for a transaction in which another contract makes the lookup (`witness_nested_lookup`).
+- **Assumptions.** Section 2 of `docs/SPEC_DEVIATIONS.md` lists every hypothesis of the theorems, and what goes wrong without it. It also names three that the locked chain statements make without saying so. Theorems now cover all three, except for one fact that it names: that only F-1 calls had written the storage with which Fusaka started. The assumptions about the rest of the system can all hold: one concrete block meets them from its first system call to its last, with a user's lookup in between (`witness_whole_block`). They also hold for a transaction in which another contract makes the lookup (`witness_nested_lookup`).
 
 ### Counts by Category & Severity
 
@@ -242,13 +242,13 @@
 
 - **Target**: `eip4788-beacon-root` / `Spec/System.lean::end_to_end_storage`, `end_to_end_correct_answer`, `end_to_end_available`
 - **Why it matters**: This is the property that integrators rely on. It fails if the per-call results do not combine.
-- **Required Hypotheses**: Those of `[CHECK-6]` for every step of the chain. The locked statements make three more assumptions. Theorems now cover them, except for the two facts in italics:
-  - Between its calls and transactions, a block leaves the contract alone. This holds for the withdrawals, the rewards and the start of the next block (`withdrawals_continue_chain`, `rewards_continue_chain`, `next_block_continues_chain`). *That a block has no other such step is read from EthLib's source.*
+- **Required Hypotheses**: Those of `[CHECK-6]` for every step of the chain. The locked statements make three more assumptions. Theorems now cover them, except for the fact in italics:
+  - Between its calls and transactions, a block leaves the contract alone. This holds for every Fusaka block that EthLib accepts (`accepted_block_continues_chain`).
   - A lookup sees the storage that the contract had before the transaction. This holds for every call that a contract makes to it in the middle of a user transaction (`mid_transaction`). Such a lookup returns the right root (`mid_transaction_correct_answer`), and a recent root can be read with 4,320 gas (`mid_transaction_available`). A transaction that calls the contract directly sees that storage too (`direct_transaction`), and returns the right root if it succeeds (`direct_transaction_correct_answer`).
   - The chain starts at empty storage. It may also start from any storage that F-1 calls wrote (`chain_from_history`). *That Fusaka started from such a storage is assumed.*
 
   The two theorems about whole lookup transactions need a few more hypotheses, such as the checks that a block makes before it includes a transaction. `docs/SPEC_DEVIATIONS.md` lists them.
-- **Status**: `Lean-proved (System_end_to_end_storage, System_end_to_end_correct_answer, System_end_to_end_available, withdrawals_continue_chain, rewards_continue_chain, next_block_continues_chain, chain_from_history, mid_transaction, mid_transaction_correct_answer, mid_transaction_available, direct_transaction, direct_transaction_correct_answer, lookup_transaction_returns_root, root_readable_in_its_block)`
+- **Status**: `Lean-proved (System_end_to_end_storage, System_end_to_end_correct_answer, System_end_to_end_available, withdrawals_continue_chain, rewards_continue_chain, next_block_continues_chain, accepted_block_continues_chain, chain_from_history, mid_transaction, mid_transaction_correct_answer, mid_transaction_available, direct_transaction, direct_transaction_correct_answer, lookup_transaction_returns_root, root_readable_in_its_block)`
 
 ### `[CHECK-8]` (Low) — Exact gas floors: 4,320 for a read, 44,251 for a write
 
--- a/docs/PLAN.md
+++ b/docs/PLAN.md
@@ -45,6 +45,7 @@
 | `Proofs/System/Chain.lean` | End-to-end statements, and the steps of a block that call no contract |
 | `Proofs/System/MidTransaction.lean` | Lookups in the middle of a transaction |
 | `Proofs/System/NestedLookup.lean` | One transaction in which another contract makes the lookup |
+| `Proofs/System/BlockBody.lean` | Every Fusaka block that EthLib accepts is one step of the chain |
 | `Proofs/System/Witness.lean` | `non_vacuous` |
 | `Proofs/KeepsOutput.lean`, `Proofs/OneFrame.lean` | General facts about code that sends no message |
 | `Proofs/Eip4788BeaconRoot/NoCalls.lean` | No external call; the pinned code is the code of the EIP |
--- a/docs/SPEC_DEVIATIONS.md
+++ b/docs/SPEC_DEVIATIONS.md
@@ -57,18 +57,15 @@
 
 ### What the chain statements take for granted
 
-Three assumptions of the locked chain statements are easy to miss. Theorems about EthLib now cover all three, except for two facts:
-
-- **In the first row**, that a block has no other such step is read from EthLib's source, not proved. See "A whole block in one theorem" below.
-- **In the third row**, it stays assumed that only F-1 calls had written the storage with which Fusaka started (`written`). See "The blocks before Fusaka" below.
+Three assumptions of the locked chain statements are easy to miss. Theorems about EthLib now cover all three, except for one fact. In the third row, it stays assumed that only F-1 calls had written the storage with which Fusaka started (`written`). See "The blocks before Fusaka" below.
 
 | Assumption | Where it is | Proved by |
 |---|---|---|
-| The rest of a block, outside its system calls and transactions, keeps the contract's code and storage. | `ChainRun.other` accepts any change that does so. | `withdrawals_continue_chain`, `rewards_continue_chain` and `next_block_continues_chain`. EthLib's blocks have no other such step at Fusaka. |
+| The rest of a block, outside its system calls and transactions, keeps the contract's code and storage. | `ChainRun.other` accepts any change that does so. | `accepted_block_continues_chain`, for every Fusaka block that EthLib accepts. `withdrawals_continue_chain`, `rewards_continue_chain` and `next_block_continues_chain` are about single steps. |
 | In the middle of a transaction, the contract still has its code and the storage from before the transaction. | `SystemDeployed now` and `SameStorage (.ofBlock state) now`, in `end_to_end_correct_answer`, `end_to_end_available` and `inaccuracy_2_expires_when_overwritten` | `mid_transaction`, for every call that a contract makes to it during a user transaction, at any depth, and `direct_transaction`, for the transaction's own call. `mid_transaction_correct_answer`, `mid_transaction_available` and `direct_transaction_correct_answer` say what such a lookup returns. |
 | The chain starts at empty storage, and every block runs at Fusaka. The real contract is older than Fusaka. | `ChainRun.deployed`, and the type of `blocks` | `chain_from_history`. Any storage that F-1 calls wrote is the storage of a chain whose blocks made these calls. That F-1 calls wrote it is the assumption `written`. |
 
-Two locked comments say more than the statements beside them. `Spec/System.lean:191` says that `ChainRun` covers every real chain, and `Spec/System.lean:308–310` gives `user_transaction_cannot_write` as the reason why a lookup may come at any point of a transaction. That theorem is only about the state after the transaction. The theorems in the table fill the second gap. They fill the first one up to the two facts above.
+Two locked comments say more than the statements beside them. `Spec/System.lean:191` says that `ChainRun` covers every real chain, and `Spec/System.lean:308–310` gives `user_transaction_cannot_write` as the reason why a lookup may come at any point of a transaction. That theorem is only about the state after the transaction. The theorems in the table fill the second gap. They fill the first one up to the fact above.
 
 ### In the extra theorems
 
@@ -83,6 +80,7 @@
 | `apart`, in `witness_direct_call` | No stored word has the Keccak-256 hash of `CODE` | `noCollision` is about the output of every frame, even of one that deploys no code. The output of a lookup is a stored word. |
 | `msg.shouldTransferValue = true`, in `quirk_4_value_stays` | The message moves its value, as every kind of call but `DELEGATECALL` does | `DELEGATECALL` reports a value but moves none. |
 | `written`, in `chain_from_history` | The storage at the start is what a list of F-1 calls wrote | Junk in the storage could pass as a stored pair. |
+| `UsersOnly`, in `accepted_block_continues_chain` | `UserTransaction` holds of each transaction of the block, on the state on which it runs | As for `notSystem` and `noCollision` |
 | `sender.running = true`, in the `mid_transaction` theorems | The frame that makes the call has not halted | EthLib never steps a halted frame, so this leaves out no real call. |
 
 ### Can the hypotheses hold?
@@ -104,7 +102,6 @@
 - **The blocks before Fusaka.** `chain_from_history` asks that F-1 calls wrote the storage with which Fusaka started (`written`). This package does not prove that for the blocks of Dencun and Pectra.
   - EthLib's `BeaconRoots.opening_of_chainRunTo` covers those forks. It is about the same code, and it also assumes that no other call takes the write path and that no code collides under Keccak-256.
   - It starts from a state that already holds the code, and gives the storage relative to that state. So one more thing stays assumed: the storage was empty when Dencun started. I-2 starts from empty storage too, and `docs/SPEC.md` puts the deployment transaction out of scope.
-- **A whole block in one theorem.** The steps named above were read from EthLib's block body and from the start of the next one (`EthLib/Execution/Blocks/Transition.lean:349–392` and `:565–567`). The body has one more step, the DAO transfer, which does nothing from Paris on (`daoTransfer_of_paris_le`). EthLib's `applyBody_steps` lists the same steps. No theorem in this package puts them together for every block that EthLib accepts.
 
 ---
 
```

---

VERDICT: VERIFIED
