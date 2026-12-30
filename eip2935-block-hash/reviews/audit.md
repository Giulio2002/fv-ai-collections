# Audit Report: `eip2935-block-hash`, round 3

**Result: `VERIFIED`.** I found no bug in the bytecode, and no inaccuracy or weird behavior that `docs/FINDINGS.md` leaves out. All 17 locked obligations are proved as written, all mechanical gates pass, and the four findings of round 2 are fixed.

Two things remain that the Prover cannot change. Both are already documented:

- The proofs are for the `fusaka` fork, which the harness sets. In EthLib's schedule, mainnet left it on 2025-12-09.
- `docs/SPEC.md` and `docs/THREAT_MODEL.md` still contain the three wrong sentences that `docs/FINDINGS.md` corrects, because those files are locked.

Paths are relative to the workspace. Short Lean paths such as `Summary.lean` and `Spec/System.lean` are inside `Eip2935BlockHashVerify/`. "My EVM" is a small one that I wrote for this audit, to the rules of the Yellow Paper and the EIPs.

## 1. Bugs, Inaccuracies & Weird Behaviors Summary

### Bugs

None. I traced all 49 instructions by hand against `docs/SPEC.md`. I then ran the pinned bytes on my EVM against my own model of the spec: 259,543 calls, no mismatch, every instruction reached. To test the comparison itself, I changed the code in all 664 one-bit ways and in 10 deliberate ways. It caught every one.

### Missed until now

None. One lead looked like an inaccuracy, but is not:

- **T-4, `docs/THREAT_MODEL.md:26`, says that a huge `n` wraps into the window.** At mainnet's height this cannot happen, even without the upper bound check at `0x21–0x2b`: from height 8,191 on, `NUMBER - n` wraps to a value above 8,191.
- **At lower heights it can happen.** I ran a copy of the code without that check. At height 1 it accepts 8,190 huge inputs, and at height 8,190 still one.
- **So the row is right**, because the spec covers every height from 1 up (A-2). The pinned code rejects all of these inputs, and `Eip2935BlockHash_f2_rejected_reverts` (`Summary.lean:50`) proves it.

### Documented by the Prover, and confirmed

| Entry | What I found |
|---|---|
| `[INACCURACY-1]` | Correct. If blocks 2 to 8192 submit and block 8193 does not, a read of 8192 in block 8193 returns the hash of block 1 |
| `[INACCURACY-2]` | Correct now. With the deployment in block 100 and the first call in block 12,100, some accepted read returns zero in 20,190 blocks, 100 to 20,289. With the contract in genesis and the call from block 1, none does. All three bullets of the card also follow in Lean from the exported theorems and the locked spec |
| `[INACCURACY-3]` | Correct. `0x00–0x19` checks only `CALLER`, so code at `SYSTEM_ADDRESS` would pass |
| `[WEIRD-1]` | Correct. If block 9000 misses its call, reads of block 8999 return the hash of block 808 in 8,191 blocks, 9000 to 17,190. After `g` missed calls, the newest `min(g, 8191)` numbers are wrong, for every `g` that I tried from 1 to 10,000 |
| `[WEIRD-2]` | Correct. Calldata of 36 bytes reverts after 47 gas, and no failure returns data |
| `[WEIRD-3]` | Correct. In block 0, reads accept exactly 0 and the last 8,191 words, and a submission writes slot 511 |
| `[WEIRD-4]` | Correct. Every gas figure is exact, including the 2,344 gas that a submission needs when it changes nothing |
| `[WEIRD-5]` | Correct. In a block run by EthLib, a contract that used `DELEGATECALL` got its own stored value, 424242 |
| `[WEIRD-6]` | Correct. In block 20,000, the slot of block 5,000 holds the hash of block 13,191, and a call for 5,000 reverts |

### Hypotheses examined

I had Lean print the premises of the 23 theorems that are not locked obligations, and read the 17 locked statements in full. All match what `docs/FINDINGS.md` (section 5) and `docs/SPEC_DEVIATIONS.md` (sections 3 and 4) say. None hides a flaw. These are the ones that limit a claim:

| Hypothesis | Used by | Assessment |
|---|---|---|
| `1 <= m`, `1 <= b` | `fill_length` (`Summary.lean:108`) | `1 <= m` is necessary: without it, the claim is false in block 1. The claim also holds for `b = 0`, but `Accepted` does not describe the bytecode there, so `1 <= b` is right to keep. `[WEIRD-3]` covers block 0 |
| `n >= m` | I-2, I-3, `correct_answers_on_chain` | Necessary (`[INACCURACY-1]`), and disclosed |
| `History`, step `elsewhere` | Nine theorems | Disclosed. `correct_answers_on_chain` replaces it with weaker conditions on EthLib's own state transition |
| `HistoryOk`, `HistoryBlock` | `correct_answers_on_chain` (`Summary.lean:260`) | Disclosed in full, and can be met (section 2.5) |
| A-1, and no Keccak-256 collision | Claims about transactions | Disclosed. `no_system_caller` (`Summary.lean:198`) reduces A-1 to two facts |
| No value sent | `f2_external_read`, `direct_call_answers` | Disclosed. My sweep includes reads that send value, and they behave the same |
| At least 21,000 or 30,000,000 gas | Claims of success or a clean revert | Disclosed. `[WEIRD-4]` gives the exact minimum |
| `NUMBER >= 1` | Most claims | Justified by A-2 |
| The fork is `fusaka` | Every claim about a run | Disclosed. With only that constant changed, the package also builds for Pectra, BPO1 to BPO5 and Dencun |

## 2. Checklist results

### 2.1 Bugs, inaccuracies and weird behavior: PASS

| Check | Result | Evidence |
|---|---|---|
| Caller check, `0x00–0x19` | PASS | Compares the full `CALLER` word. The only `SSTORE`, at `0x51`, is behind that jump. All 160 one-bit variants of `SYSTEM_ADDRESS` take the read path |
| F-1, `0x46–0x52` | PASS | Matches `docs/SPEC.md:25`. Tested on all 8,191 slots, and with short and long calldata |
| F-2, `0x1a–0x45` | PASS | Matches `docs/SPEC.md:26`: size at `0x1a–0x20`, upper bound at `0x21–0x2b`, window at `0x2c–0x35`, answer at `0x36–0x41`, revert at `0x42–0x45`. The subtraction at `0x31` cannot wrap |
| Submission in a static frame, `0x51` | PASS | Fails at every gas limit tested, uses all gas and writes nothing, as `[CHECK-3]` says |
| `docs/disasm.txt`, `docs/disasm/`, `docs/LAYOUT.md` | PASS | Both listings equal my own disassembly. The layout's stack notes, gas totals and jump targets are right |
| Counts table, index and cards | PASS | 3, 6 and 7 entries, and all three agree. Every card has the fields of the template |
| `Verification Status` fields | PASS | Each named theorem exists and supports its card. I reproduced every `EVM-reproduced` claim |
| References in the documents | PASS | Every cited line and PC exists. The dates match `EthLib/Base/ChainConfig/Networks.lean:82-86` |
| The Prover's own scripts | PASS | They reproduce the results in the handoff: 77,790 and 26,803 cases, and 529,230 runs on each of two EVMs, all without a mismatch |

### 2.2 Counterexample: not applicable

There is no `[BUG]` entry and no `docs/COUNTEREXAMPLE.md`. I found no reason for either.

### 2.3 Bytecode, spec lock and separation: PASS

| Check | Result | Evidence |
|---|---|---|
| `bytecode_pin`, `hash_test` | PASS | 83 bytes. My own Keccak-256 gives `0x6e49…0a5d`. `Test/Hash.lean` passes in a fresh build |
| `immutable_files`, `spec_lock` | PASS | All 13 files with a hash in `harness_manifest.json` match, and `spec_locked` is `true` |
| `spec_proof_separation` | PASS | Neither file in `Spec/` imports anything from this package's `Proofs/` |
| Exact locked predicates | PASS | The type of each of the 17 exports is the locked constant itself (`Summary.lean:38-86`) |
| `Proofs/System.lean` | PASS | Only one contract is enrolled, and it calls nobody. The file covers the calls into it, through EthLib's `systemCall` (`Proofs/System.lean:57`), `processMessage` (`Proofs/System.lean:86`) and `processTransaction` (`Proofs/System.lean:151`), and the step from block to block (`Proofs/System.lean:188`) |

### 2.4 Kernel soundness, axioms and coverage: PASS

| Check | Result | Evidence |
|---|---|---|
| `lake_build` | PASS | `lake build --wfail` on a copy without old build output: exit 0, 5,240 jobs, no warnings |
| `forbidden_tokens` | PASS | None in the 23 Lean files, ignoring comments |
| `axioms_audit` | PASS | All 42 entries stay within `propext`, `Classical.choice` and `Quot.sound`. Those are also the only axioms among all 40,049 constants that the exported theorems use, directly or not |
| `summary_coverage` | PASS | All 40 theorems of `Summary.lean` have a line in `Test/Axioms.lean` |
| `spec_obligations` | PASS | 17 of 17 |
| Kernel replay of the package | PASS | `leanchecker` accepts all 18 modules |
| Kernel re-check of the dependencies | PASS | The kernel accepted again every EthLib and workspace constant that the theorems use: 5,349 theorems, 3,854 definitions, and 871 inductive types, constructors and recursors. None depends on itself. The same check refuses a false proof |
| Dependencies | PASS | All 14 packages are at their pinned revisions, with no changed source file |

### 2.5 Vacuity and completeness: PASS

Every requirement of `docs/SPEC.md` has proved obligations. Names are shortened: the first nine exports start with `Eip2935BlockHash_`, the others with `System_`.

| Requirement | Obligations | `Summary.lean` lines |
|---|---|---|
| F-1 | `f1_submit_effect`, `f1_submit_succeeds`, `f1_protocol_call` | 38, 41, 65 |
| F-2 | `f2_read_sound`, `f2_accepted_returns`, `f2_rejected_reverts`, `f2_read_only`, `f2_external_read` | 44, 47, 50, 53, 68 |
| I-1 | `i1_write_authority`, `i1_write_slot`, `i1_transactions_cannot_write`, `f2_read_only` | 56, 59, 71, 53 |
| I-2 | `i2_ring_buffer`, `i2_correct_answer`, `i2_window_available`, `i2_not_vacuous` | 74, 77, 80, 83 |
| I-3 | `i3_no_stale_answer`, `i2_not_vacuous` | 86, 83 |
| I-4 | `i4_slot_range` | 62 |

| Check | Result | Evidence |
|---|---|---|
| Every way a run can end | PASS | `read_ends` (`Proofs/Eip2935BlockHash/Read.lean:97`) and `submit_ends` (`Proofs/Eip2935BlockHash/Submit.lean:44`) cover every path at any gas, including out of gas and static frames |
| Link to real execution | PASS | `Ends` (`Spec/Eip2935BlockHash.lean:93`) is EthLib's `Spec`, which speaks about `runFrame`. The chain claims go through `systemCall`, `processMessage`, `processTransaction` and `stateTransition` |
| EthLib's interpreter | PASS | On 7,351 calls, `processMessage` and my EVM agree on the outcome, output, gas left and storage writes. For calls that did not fail, they also agree on accessed slots and refund. With one byte of the code changed, they no longer agree |
| Premises can be met | PASS | `i2_not_vacuous` (`Summary.lean:83`), `user_reads_submitted_hash` (`:233`), `contractFrame_exists` (`Spec/Eip2935BlockHash.lean:231`). Appendix C of the round 2 audit still compiles. It covers the theorems about every call in a transaction |
| Premises of `correct_answers_on_chain` | PASS, by evaluation | See below |
| Assumptions about callees | None needed | The code has no call opcode |

**The example for `correct_answers_on_chain`.** Lean has none, as `[CHECK-7]` says, so I ran EthLib's `stateTransition` on 15 sealed `fusaka` blocks:

- **Chains.** One chain grows from genesis to block 6. The other grows from block 8186 to 8195, across the wrap-around at 8191. Both states hold EthLib's copies of the other three system contracts.
- **Premises.** The recent blocks were linked as `HistoryOk` asks. In each block, only the opening call reached the contract as `SYSTEM_ADDRESS`. No frame returned or deployed other bytes with the hash of the pinned code.
- **Answers.** Signed transactions called the contract 150 times, directly or through a contract that uses `STATICCALL`. All 57 successful reads that the theorem covers returned the hash of the right block header.
- **Controls.** EthLib refused each block with a wrong parent hash or state root. With one byte of the contract changed, the check reported wrong answers.

### 2.6 Findings of round 2: all fixed

| Finding | Fix | Checked |
|---|---|---|
| `P1-1` wrong period in `[INACCURACY-2]` | `fill_length` now assumes `1 <= b` instead of `m + 1 <= b` (`Summary.lean:108`). Rewritten: the card (`docs/FINDINGS.md:83-94`), the summary (`docs/FINDINGS.md:13`), `docs/SPEC_DEVIATIONS.md:20` and `docs/PLAN.md:100`. Callers are told to reject a zero word (`docs/FINDINGS.md:131`, `:181`) | Block by block on my EVM, and in Lean |
| `P2-1` overstated claim | `docs/FINDINGS.md:18` limits it to block `m` or later | Against the Lean statement |
| `P2-2` incomplete hypotheses | `docs/FINDINGS.md:193`, `:235`, `:236` and `docs/SPEC_DEVIATIONS.md:44-45` | Against the printed premises and EthLib's definitions |
| `P2-3` wrong sentence in the layout | `docs/LAYOUT.md:129` also names A-1 | Read |

`fill_length` and its proof are the only Lean code that changed in round 3. Everything else that changed in the Lean files is comments.

## 3. Actionable findings

- **P0:** none.
- **P1:** none.
- **P2:** none for the Prover.

Two follow-ups are for whoever owns the input documents and the harness. Neither affects the verdict.

| Follow-up | Where | Next step |
|---|---|---|
| Correct I-3, A-1 and Q-1 | `docs/SPEC.md:32`, `docs/SPEC.md:41`, `docs/THREAT_MODEL.md:39` | Use the replacement texts at `docs/FINDINGS.md:81`, `:104` and `:94`. The locked Lean specs need no change |
| Move the fork to the one that mainnet runs | `TARGET_FORK`, `Evm/Contract.lean:23` | Set it to BPO2 and rerun the harness. The package already builds that way. Glamsterdam, on 2027-01-26 in EthLib's schedule, reprices `SSTORE`. The submission proofs then fail at `Proofs/Eip2935BlockHash/Submit.lean:39`, `:105` and `:110` |

## 4. Limits of this audit

- **EthLib is the model of the EVM.** I compared it with my EVM on this code, but not with official test vectors or a real client. I made no network requests, so I did not check the code at the mainnet address.
- **The kernel re-check covers EthLib and this workspace.** Mathlib, `Std` and Lean's own library are trusted as installed.
- **The example for `correct_answers_on_chain` is evaluated, not proved.**
- **The builds for other forks were scratch copies.** The harness has not checked them.
- **Side effect outside the workspace.** Building my copy refreshed git's file-status cache (`.git/index`) in the shared packages under `/opt/template/.lake/packages`. No source or build file there changed. In the workspace, all 41 files have the same hashes as before the audit.
- **Scripts.** They are in `/tmp/audit3/` on this machine, and are not part of this report.

VERDICT: VERIFIED
