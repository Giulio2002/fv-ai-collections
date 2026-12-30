# Spec & Intent Alignment Review: `eip4788-beacon-root`, round 3

Reviewed on 2026-12-30 against `docs/SPEC.md` and `docs/THREAT_MODEL.md`.

**Paths:** `docs/` is in `workspace/`, and `rounds/` is beside it. `Spec/`, `Proofs/`, `Test/` and `Summary.lean` are in `workspace/Eip4788BeaconRootVerify/`. A number after a name is its line number. "The audit" is `rounds/round-03/audit.md`.

---

## 1. Executive Summary

**Verdict: `ALIGNED`. Spec defects: 0 critical (P0), 0 major (P1), 5 minor (P2).**

- **Coverage.** Every requirement (F-1, F-2, I-1 to I-5) and every threat (T-1 to T-5) is stated in `Spec/` as the two documents mean it, and is proved in `Summary.lean` for the pinned 97 bytes.
- **Integrity.** I looked for statements bent to fit the bytecode, hypotheses that leave out an input an attacker could use, statements whose hypotheses can never hold, and exported theorems weaker than the spec. I found none.
- **Deviations.** Where the documents and the bytecode differ, `docs/FINDINGS.md` says so, in `[INACCURACY-1]` to `[INACCURACY-3]` and `[WEIRD-1]` to `[WEIRD-3]`.
- **Minor findings.** All five are in documents and comments. None needs a change to a theorem or a proof.

**One judgement you should check.** The locked statement of I-5 looks only at storage keys that a call *newly* accesses (`Spec/Eip4788BeaconRoot.lean:622`). Anyone can have a key accessed before the call, by naming it in the transaction's access list. The comment beside the statement explains this limit, but `docs/FINDINGS.md` does not mention it. I count it as minor because the statement as a whole still covers every case, for the reasons in P2-1. If you want every such limit in `docs/FINDINGS.md` before the contract is marked `VERIFIED`, treat P2-1 as blocking. One new table row and one added clause fix it.

---

## 2. Intent Traceability Matrix

Definitions are in `Spec/Eip4788BeaconRoot.lean`, or in `Spec/System.lean` where the cell says "System". No row is `MISSING_OR_WEAKENED`.

### Requirements of `docs/SPEC.md`

| Requirement | `Spec/` definition | `Summary.lean` theorem | Status | Notes |
|---|---|---|---|---|
| **F-1** Set (`:30`) | `f1_set` 375, `f1_set_atomic` 397; System: `protocol_call_stores_root` 116 | `Eip4788BeaconRoot_f1_set` 26, `Eip4788BeaconRoot_f1_set_atomic` 29, `System_protocol_call_stores_root` 59 | `PROVED` | Any calldata and any value. A call that is static or runs out of gas fails and stores nothing. The protocol's own call always succeeds. |
| **F-2** Get (`:31`) | `lookup` 95, `f2_get_returns` 422, `f2_get_reverts` 437, `f2_get_sound` 457 | `Eip4788BeaconRoot_f2_get_returns` 32, `Eip4788BeaconRoot_f2_get_reverts` 35, `Eip4788BeaconRoot_f2_get_sound` 38 | `PROVED` | One part is `DEVIATION_DOCUMENTED`: running out of gas is a third outcome that F-2 does not name (`[WEIRD-1]`). |
| **I-1** Write authority (`:35`) | `i1_write_authority` 478; System: `user_transaction_cannot_write` 164, `other_system_call_cannot_write` 176 | `Eip4788BeaconRoot_i1_write_authority` 41, `System_user_transaction_cannot_write` 62, `System_other_system_call_cannot_write` 65 | `PROVED` | At every gas, and for calldata of any size. The System statements cover everything a transaction can do, at any call depth. |
| **I-2** Pairing (`:36`) | `Paired` 136, `i2_pairing` 536; System: `end_to_end_storage` 300 | `Eip4788BeaconRoot_i2_pairing` 44, `System_end_to_end_storage` 68 | `PROVED` | One part is `DEVIATION_DOCUMENTED`: "the latest F-1 call" is read as the latest *completed* one (`recordCall` 495, `[INACCURACY-3]`). Read literally, I-2 would be false, because a failed call stores nothing. |
| **I-3** Correct answer (`:37`) | `i3_correct_answer` 548; System: `end_to_end_correct_answer` 316 | `Eip4788BeaconRoot_i3_correct_answer` 47, `System_end_to_end_correct_answer` 71 | `PROVED` | Same reading of "latest". Also proved for lookups in the middle of a transaction (`mid_transaction_correct_answer` 479) and for direct transactions (`direct_transaction_correct_answer` 532). |
| **I-4** Zero is never valid (`:38`) | `i4_zero_never_valid` 586 | `Eip4788BeaconRoot_i4_zero_never_valid` 53 | `PROVED` | For any storage and at every gas. |
| **I-5** Slot range (`:39`) | `i5_slot_range` 615 | `Eip4788BeaconRoot_i5_slot_range` 56 | `PROVED` | Its first part says that the two buffers share no slot. See P2-1. |
| Arithmetic (`:43`) | `toNat_tsSlot` 151, `toNat_rootSlot` 156, `lookup` 95 | `Eip4788BeaconRoot_f1_set` 26, `Eip4788BeaconRoot_f2_get_sound` 38, `Eip4788BeaconRoot_i5_slot_range` 56 | `PROVED` | `+ N` does not overflow, and the comparison uses all 256 bits. |
| No external calls (`:17`) | EthLib's `Spec`, in every frame statement (explained at 46–47) | `no_external_call` 146 | `PROVED` | |
| Size and hash (`:11`) | None needed | `all_pinned_code_sizes` 23, `pinned_code_is_eip_code` 154 | `PROVED` | The hash is checked by running `Test/Hash.lean`, not by a theorem. |
| Appendix A (`:54–61`) | None. The spec follows F-1, F-2 and Q-5 instead. | `inaccuracy_1_abi_call_reverts` 160, `inaccuracy_1_system_accepts_any_calldata` 171 | `DEVIATION_DOCUMENTED` | The appendix describes a Solidity contract. This code has no selectors (`[INACCURACY-1]`). |

A-1 and A-2 are assumptions, so they are in section 3.

### Threats, severities and quirks of `docs/THREAT_MODEL.md`

| Item | `Spec/` definition | `Summary.lean` theorem | Status | Notes |
|---|---|---|---|---|
| **T-1** Forged root (`:23`) | `i1_write_authority` 478; System: `user_transaction_cannot_write` 164 | `Eip4788BeaconRoot_i1_write_authority` 41, `System_user_transaction_cannot_write` 62 | `PROVED` | |
| **T-2** Zero-timestamp lookup (`:24`) | `i4_zero_never_valid` 586, `f2_get_reverts` 437 | `Eip4788BeaconRoot_i4_zero_never_valid` 53, `Eip4788BeaconRoot_f2_get_reverts` 35 | `PROVED` | |
| **T-3** Stale root after wraparound (`:25`) | `f2_get_reverts` 437, `i2_pairing` 536, `i3_correct_answer` 548; System: `end_to_end_correct_answer` 316 | `Eip4788BeaconRoot_f2_get_reverts` 35, `Eip4788BeaconRoot_i2_pairing` 44, `Eip4788BeaconRoot_i3_correct_answer` 47, `System_end_to_end_correct_answer` 71 | `PROVED` | `System_non_vacuous` 77 also shows the revert at `t + 8191` on a concrete chain. |
| **T-4** Buffer overlap (`:26`) | `i2_pairing` 536, `i5_slot_range` 615 | `Eip4788BeaconRoot_i2_pairing` 44, `Eip4788BeaconRoot_i5_slot_range` 56 | `PROVED` | |
| **T-5** Malformed calldata (`:27`) | `f2_get_reverts` 437, `f2_get_sound` 457 | `Eip4788BeaconRoot_f2_get_reverts` 35, `Eip4788BeaconRoot_f2_get_sound` 38 | `PROVED` | Every length other than 32 is rejected, including empty calldata. |
| **High** severity: a stored, unexpired root cannot be read (`:32`) | `i3_available` 565; System: `end_to_end_available` 334 | `Eip4788BeaconRoot_i3_available` 50, `System_end_to_end_available` 74 | `PROVED` | One part is `DEVIATION_DOCUMENTED`: the documents do not define "unexpired", and the spec reads it as "not yet overwritten" (`[INACCURACY-2]`). This includes the last 8,191 slots of 12 seconds (`recent_within_window`, System 280). |
| **Q-1** Parent root (`:38`) | System: `parentRoot` 64 | `block_start_stores_root` 365, `root_readable_in_its_block` 399 | `PROVED` | |
| **Q-2** Missed slots (`:39`) | `f2_get_reverts` 437 | `Eip4788BeaconRoot_f2_get_reverts` 35, `read_message_exact` 131 | `PROVED` | |
| **Q-3** Retention (`:40`) | System: `Recent` 240, `recent_within_window` 280 | `inaccuracy_2_expires_when_overwritten` 183, `inaccuracy_2_old_root_still_readable` 196 | `DEVIATION_DOCUMENTED` | A root expires when it is overwritten, not after a fixed time (`[INACCURACY-2]`). |
| **Q-4** Value is not checked (`:41`) | The value is arbitrary in `f1_set` 375 and `f2_get_returns` 422 | `quirk_4_value_stays` 266, `no_external_call` 146 | `PROVED` | |
| **Q-5** Any set calldata (`:42`) | The calldata is arbitrary in `f1_set` 375 | `Eip4788BeaconRoot_f1_set` 26, `inaccuracy_1_system_accepts_any_calldata` 171 | `PROVED` | |

---

## 3. Every hypothesis of the 18 obligations

None of these leaves out an input that an attacker could use against the contract.

| Hypothesis | If it does not hold | Documented in |
|---|---|---|
| The caller is `SYSTEM_ADDRESS`, or is not | The other path runs, and it has its own statements. Together they cover every caller. | `docs/SPEC_DEVIATIONS.md:37` |
| The code runs at its own address (`RunsAtContract` 312) | Another account has borrowed the code, and the code uses that account's storage. This contract's storage stays as it is: `System_user_transaction_cannot_write` covers such transactions too. | `docs/FINDINGS.md:161–169`, `docs/SPEC_DEVIATIONS.md:48` |
| The contract is deployed (`HoldsCode`, `SystemDeployed`) | There is nothing to run. No user transaction can remove the code (`System_user_transaction_cannot_write`). | `docs/FINDINGS.md:208` |
| Enough gas | The call runs out of gas, returns no data and stores nothing. `f2_get_sound` and `f1_set_atomic` hold at every gas. | `docs/FINDINGS.md:129–159` |
| `gas < 2 ^ 256`, `calldata.size < 2 ^ 256` | No real call reaches either size. No proof uses the first one, and `i1_write_authority` needs neither. | `docs/FINDINGS.md:201`, `docs/SPEC_DEVIATIONS.md:50`, `:98` |
| The call is not static, for a write | The write fails and stores nothing (`f1_set_atomic`). | `docs/FINDINGS.md:208` |
| The caller can pay the value (`ValuePaid` 330) | The call never starts. | `docs/FINDINGS.md:158`, `docs/SPEC_DEVIATIONS.md:51` |
| `t ≠ 0`, for availability (part of A-2) | The lookup has to revert (I-4). No statement assumes that timestamps increase. | `docs/FINDINGS.md:229` |
| The root is unexpired (`Unexpired` 124; System: `Recent` 240) | A later block has overwritten it, and the lookup reverts. Only the protocol can cause that. | `docs/FINDINGS.md:92–103` |
| EthLib returns a result (`= .ok …`) | There is no state and no answer to speak about. | `docs/SPEC_DEVIATIONS.md:54` |
| The storage is empty at the start | I-2 itself starts "from empty storage". | `docs/FINDINGS.md:229`, `:248` |
| Other steps of a block, and the earlier part of a transaction, keep the contract's code and storage | This is proved for the steps and calls that EthLib runs (`Summary.lean:419–440`, `:463`, `:512`). That a block has no further step is read from EthLib's source. | `docs/FINDINGS.md:246–247` |
| `notSystem` (System 141) | This is A-1. Someone other than the protocol would have to call as `SYSTEM_ADDRESS`. | `docs/FINDINGS.md:236` |
| `noCollision` (System 145) | Someone would have to deploy other code with the same Keccak-256 hash. `docs/SPEC.md` does not list this assumption. | `docs/FINDINGS.md:236` |
| The key was not accessed before the call, in `i5_slot_range` (622) | The access is not counted for that call. | Not in `docs/`: see P2-1 |

The theorems that are not obligations use a few more hypotheses. `docs/SPEC_DEVIATIONS.md:73–86` lists them, except the one in P2-2.

---

## 4. Spec-Integrity Findings

### P0 (critical)

None.

### P1 (major)

None.

### P2 (minor)

**P2-1. I-5 counts only newly accessed keys, and the findings do not say so.** *New: the audit does not mention it.*

- **Where:** the clause `¬Accessed sub address key` at `Spec/Eip4788BeaconRoot.lean:622`. The comment at `:611–612` and the specifier's report (`rounds/specifier.md:151–153`) explain it. Two places in `docs/` leave it out:
  - `docs/FINDINGS.md:208`, which lists what this theorem needs;
  - section 2 of `docs/SPEC_DEVIATIONS.md`, which `docs/FINDINGS.md:19` calls a list of every hypothesis.
- **What it means:** if a key was accessed before the call, the theorem says nothing about that key for that call. An access list can do this for any key (`startAccessedStorageKeys` in EthLib, `Execution/Transactions/Process.lean:104`).
- **Why nothing is hidden:**
  - The theorem holds for every set of earlier accesses, so it also covers the same call with none and with enough gas. There every access is new and is counted. This code takes the same path both times: earlier accesses change only the gas price, and the code has no `GAS` opcode and makes no call.
  - An access outside the range could not change an answer or the storage. `f2_get_sound` 457 and `f1_set_atomic` 397 have no such clause. They say what a read returns and what a write stores, for every set of earlier accesses, and neither depends on a slot above 16381.
  - I proved the version without the clause: in every run of this code, each `SLOAD` and `SSTORE` uses a slot of at most 16381, whatever was accessed before. The proof uses only the three allowed axioms. It is my own check, in `/tmp/specrev/chk/StrongI5.lean`, and not part of the package.
- **Fix:** name the clause at `docs/FINDINGS.md:208`, and add this row to section 2 of `docs/SPEC_DEVIATIONS.md`. Exporting the stronger theorem would be a further improvement, but it is optional.

  ```markdown
  | `¬Accessed sub address key`, in `i5_slot_range` | Only keys that the call newly accesses are counted | A key that was accessed before the call leaves no new record. The theorem holds for every earlier record, so the same call with an empty one shows every access. |
  ```

**P2-2. The list of hypotheses leaves out the field `least`.** *Also in the audit, as P2-3.*

- **Where:** `Proofs/System/Transactions.lean:293`, missing from `docs/SPEC_DEVIATIONS.md:82`.
- **What it means:** the gas limit covers the minimum gas of the transaction. Only `lookup_transaction_returns_root` 389 and `root_readable_in_its_block` 399 use it, and neither is an obligation.
- **Why nothing is hidden:** for every transaction that passes EthLib's inclusion checks, it follows from the gas condition that is listed. I proved this in `/tmp/specrev/chk/Least.lean`.
- **Fix:** add it to that row.

**P2-3. Two witness transactions are not signed, and no document says so.** *Also in the audit, as P2-2.*

- **Where:** `Proofs/System/WholeBlock.lean:206–210` and `Proofs/System/NestedLookup.lean:751–755`. Both transactions have `v = r = s = 0`. The comments beside them say "What the inclusion checks give for the transaction", but EthLib rejects a signature with `r = 0` unless it is told the sender (`Execution/Transactions/Signature.lean:209`).
- **Why nothing is hidden:** these witnesses show that the assumptions about a user transaction can hold, and those assumptions say nothing about signatures (`UserTransaction`, `Spec/System.lean:136`). `witness_direct_call` 312 covers direct calls from any ordinary sender that set no delegation, signed or not.
- **Fix:** say it in both comments and in `docs/SPEC_DEVIATIONS.md:88–94`.

**P2-4. A test is said to use nine callers, but it used eight.** *Also in the audit, as P2-1.*

- **Where:** `docs/FINDINGS.md:66`. The list in `rounds/prover-scratch/fuzz/gen2.py:17` has nine entries, but `SYS^1` and `SYS+1` are the same address.
- **Why nothing is hidden:** `Eip4788BeaconRoot_i3_available` 50 covers every caller other than `SYSTEM_ADDRESS`.
- **Fix:** write "eight".

**P2-5. Two locked comments claim more than the statements beside them.** *Already documented at `docs/SPEC_DEVIATIONS.md:71`.*

- **Where:**
  - `Spec/System.lean:191` says that `ChainRun` "covers every real chain".
  - `Spec/System.lean:308–310` gives `user_transaction_cannot_write` as the reason why a lookup may come at any point of a transaction. That theorem is only about the state after the transaction.
- **Why nothing is hidden:** `mid_transaction` 463 and `direct_transaction` 512 fill the second gap. Section 6 of `Summary.lean` fills the first one, except for the two facts listed under "Limits" below.
- **Fix:** yours to make, since the files are locked. Correct the comments the next time the spec is unlocked.

---

## 5. What I checked

| Point of the task | Result |
|---|---|
| **1. Reverse-engineered spec** | The constants in `Spec/` are 8191, 16381, the 12-second slot, the addresses, and EthLib's gas limits for a system call and for a transaction. All come from the intent documents or from the protocol. There are no program counters, exact gas costs or stack layouts. Exact figures such as 4,320 gas appear only in extra theorems of `Summary.lean`, which are not obligations. I also disassembled the 97 bytes by hand and compared them with the statements. |
| **2. Hypotheses** | See section 3. |
| **3. Vacuity** | `System_non_vacuous` 77 is proved on a concrete world, with one write, one successful lookup and one revert. `witness_eip2935_call` 304, `witness_direct_call` 312, `witness_whole_block` 323 and `witness_nested_lookup` 346 show that the assumptions about other calls can hold. The contract calls nothing, so there are no external boundary specs. |
| **4. Summary against spec** | A Lean script confirmed that each of the 18 obligations is declared in `Spec/` and is the exact type of one exported theorem. Some extra theorems use definitions from `Proofs/`, but none of these replaces a definition of the spec. The gates `spec_lock` and `spec_proof_separation` pass. I hashed the 13 locked files again, and all match the manifest. |
| **5. Coverage** | All seven F and I numbers have at least one obligation, and `excluded` is empty. |
| **Build and axioms** | I compiled all 33 modules from source in a separate folder, with warnings as errors, and there were none. The 55 theorems use only `propext`, `Classical.choice` and `Quot.sound`. The hash test prints the expected hash. |

**Not repeated.** The mutation test, the comparison of 86,556 calls with a second EVM, the two independent proof checkers, the runs with signed blocks and the two patches are the auditor's work. The verdict does not depend on them.

**Limits.** The theorems are about EthLib's model of the EVM at Fusaka. The chain statements also take two facts for granted, and `docs/SPEC_DEVIATIONS.md:62–63` names both:

- An EthLib block has no steps other than the ones covered. This was read from the source, not proved in the package. The audit offers a proof as its patch B, which I did not check.
- Only F-1 calls had written the storage with which Fusaka started. This is assumed.

**Side effects.** The workspace is unchanged, and my scratch files are in `/tmp/specrev`. One `git status` that I ran in the shared EthLib checkout (`/opt/template/.lake/packages/EthLib`) rewrote its index file, which caches file times. The status was clean, and no source file changed. I discarded its error output, so I cannot say whether it also tried to reach GitHub, as the specifier's did (`rounds/specifier.md:212–213`).

SPEC_VERDICT: ALIGNED
