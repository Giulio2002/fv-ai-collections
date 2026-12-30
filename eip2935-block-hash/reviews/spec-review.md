# Spec Review: `eip2935-block-hash`, round 3

## Executive Summary

**Verdict: `ALIGNED`.** The locked specification says what `docs/SPEC.md` and `docs/THREAT_MODEL.md` ask for, and `Summary.lean` proves exactly those locked statements about the pinned bytecode. I found no clause bent to fit the bytecode, no premise that hides a case an attacker can reach, no empty claim and no missing requirement.

| Severity | Count |
|---|---:|
| Critical (P0) | 0 |
| Major (P1) | 0 |
| Minor (P2) | 5 |

None of the five minor points changes what is proved. Two of them need action from whoever owns the harness and the input documents:

- **Fork (P2-3).** The proofs are for `fusaka`, which mainnet has left according to EthLib's schedule. With only the fork setting changed, they also check for the current fork, BPO2. They do not check for Glamsterdam, which is scheduled for 2027-01-26.
- **Input documents (P2-4).** `docs/SPEC.md` and `docs/THREAT_MODEL.md` still contain three wrong sentences. Those files are locked, and `docs/FINDINGS.md` corrects all three.

Two checks carry most of the weight of this verdict:

- **My own version of the requirements.** I wrote F-1, F-2, I-1, I-2 and I-3 in Lean from the documents, I-3 with the two conditions of `[INACCURACY-1]`. My statements use my own copy of the 83 bytes and of both addresses, and no definition from the workspace. All of them follow from the exported theorems, for messages with or without ETH.
- **Broken bytecode.** I made 28 altered versions of the code, each breaking a requirement: 12 for the threats T-1 to T-6, and 16 for the rest. The unchanged locked spec is false for every one of them. On the pinned bytes, the same 208 test calls violate nothing.

Paths are relative to the workspace. `Spec/`, `Proofs/`, `Evm/`, `Test/` and `Summary.lean` are in `Eip2935BlockHashVerify/`. In the tables, `Eip2935BlockHash.lean` and `System.lean` are the files in `Spec/`. Numbers in the theorem column are lines of `Summary.lean`, and theorem names are given without their `Eip2935BlockHash_` or `System_` prefix.

## Intent Traceability Matrix

### `docs/SPEC.md`

| Requirement | `Spec/` definition | `Summary.lean` theorem | Status | Notes |
|---|---|---|---|---|
| Enrolled code and address (`:11`) | `SystemDeployed` (`System.lean:44`), `deployedAddress_eq` (`System.lean:53`) | `all_pinned_code_sizes` (35) | `PROVED` | The build also checks the code hash (`Test/Hash.lean:30`). My own Keccak-256 of the 83 bytes agrees |
| No external calls, and `CALLER` alone selects the path (`:17`) | `Ends` (`Eip2935BlockHash.lean:93`), and the caller premises of the F-1 and F-2 obligations | 38, 41, 44, 47, 50, 53 | `PROVED` | A run that sends a message cannot satisfy `Ends`. A copy of the code with an added call fails the spec |
| State model (`:21`) | `afterSubmit` (`Eip2935BlockHash.lean:57`), `ring` (`System.lean:130`), `i2_ring_buffer` (`System.lean:184`) | `i2_ring_buffer` (74) | `PROVED` | The document adds that freshness depends only on the window check. It also needs A-1, as `[WEIRD-1]` says |
| F-1 Submit (`:25`) | `Submitted` (`Eip2935BlockHash.lean:112`), `f1_submit_effect` (`:127`), `f1_submit_succeeds` (`:136`), `f1_protocol_call` (`System.lean:66`) | `f1_submit_effect` (38), `f1_submit_succeeds` (41), `f1_protocol_call` (65) | `PROVED` | Any calldata size and value, empty return data, no log. With enough gas it fails only in a static frame (`static_submit_fails`, 366, `[CHECK-3]`) |
| F-2 Read (`:26`) | `Accepted` (`Eip2935BlockHash.lean:69`), `Rejected` (`:73`), `f2_read_sound` (`:151`), `f2_accepted_returns` (`:162`), `f2_rejected_reverts` (`:170`), `f2_read_only` (`:178`), `f2_external_read` (`System.lean:91`) | `f2_read_sound` (44), `f2_accepted_returns` (47), `f2_rejected_reverts` (50), `f2_read_only` (53), `f2_external_read` (68) | `PROVED` | The document describes the window twice, by what is rejected and by what is accepted. Both are formalized and proved equal (`Eip2935BlockHash.lean:259`) |
| I-1 Write authority (`:30`) | `i1_write_authority` (`Eip2935BlockHash.lean:187`), `i1_write_slot` (`:197`), `i1_transactions_cannot_write` (`System.lean:118`) | `i1_write_authority` (56), `i1_write_slot` (59), `i1_transactions_cannot_write` (71), `f2_read_only` (53) | `PROVED` | Holds however a run ends, and for whole user transactions |
| I-2 Correct answer (`:31`) | `History` (`System.lean:144`), `i2_ring_buffer` (`:184`), `i2_correct_answer` (`:192`), `i2_window_available` (`:202`), `i2_not_vacuous` (`:215`) | `i2_ring_buffer` (74), `i2_correct_answer` (77), `i2_window_available` (80), `i2_not_vacuous` (83) | `PROVED` | `correct_answers_in_transaction` (184) and `correct_answers_on_chain` (260) go further than the document asks |
| I-3 No stale answers (`:32`) | `i3_no_stale_answer` (`System.lean:231`) | `i3_no_stale_answer` (86), `i2_not_vacuous` (83) | `DEVIATION_DOCUMENTED` | `[INACCURACY-1]`. The obligation adds `n >= m`, and that the two hashes differ. Read literally, the sentence is false, which is also proved (`i3_as_written_is_false`, 94) |
| I-4 Slot range (`:33`) | `Accessed` (`Eip2935BlockHash.lean:211`), `i4_slot_range` (`:218`) | `i4_slot_range` (62) | `PROVED` | See P2-1 |
| Arithmetic (`:37`) | `queried` (`Eip2935BlockHash.lean:61`), `Accepted` (`:69`), `Rejected` (`:73`) | `f2_read_sound` (44), `f2_rejected_reverts` (50) | `PROVED` | The spec uses natural numbers, so nothing in it can wrap |
| A-1 Protocol call (`:41`) | `History` (`System.lean:144`), second condition of `UserTransaction` (`System.lean:109`) | `f1_protocol_call` (65), `no_system_caller` (198) | `DEVIATION_DOCUMENTED` | `[INACCURACY-3]`. Used as an assumption, as intended. The theorem reduces it to two facts: `SYSTEM_ADDRESS` sends no transaction, and no code runs there |
| A-2 `NUMBER >= 1` (`:42`) | Premise `1 ≤ msg.blockEnv.number` | `block0_accepts` (282), `block0_submits` (289) | `PROVED` | An assumption, left out where it is not needed. The two theorems describe block 0 itself (`[WEIRD-3]`) |

### `docs/THREAT_MODEL.md`

| Requirement | `Spec/` definition | `Summary.lean` theorem | Status | Notes |
|---|---|---|---|---|
| Integrity: untrusted callers cannot write, or get a wrong hash (`:5`, `:12`) | `i1_transactions_cannot_write` (`System.lean:118`), `i2_correct_answer` (`System.lean:192`) | 71, 77 | `PROVED` | For any calldata, value and gas |
| Availability of the whole window (`:6`) | `f2_accepted_returns` (`Eip2935BlockHash.lean:162`), `i2_window_available` (`System.lean:202`) | 47, 80 | `PROVED` | From 21,000 gas up. The exact need is at most 2,225 (`gas_read_accepted`, 297). A window one block shorter fails the spec |
| `SYSTEM_ADDRESS` writes one slot per block (`:13`) | `i1_write_slot` (`Eip2935BlockHash.lean:197`) | 59 | `PROVED` | |
| T-1 Forged hash (`:23`) | `i1_write_authority` (`Eip2935BlockHash.lean:187`), `i1_transactions_cannot_write` (`System.lean:118`) | 56, 71 | `PROVED` | Caught: comparing only the last byte of the address, reversed byte order, testing `ORIGIN` |
| T-2 Stale hash (`:24`) | `f2_read_sound` (`Eip2935BlockHash.lean:151`), `rejected_of_just_expired` (`:265`), `i3_no_stale_answer` (`System.lean:231`) | 44, 50, 86 | `PROVED` | Caught: a window of 8,192 blocks |
| T-3 Future or current block (`:25`) | `f2_read_sound` (`Eip2935BlockHash.lean:151`), `rejected_of_not_past` (`:271`), `i2_correct_answer` (`System.lean:192`) | 44, 50, 77, 86 | `PROVED` | Caught: accepting `n = NUMBER` |
| T-4 Huge input wraps (`:26`) | `f2_read_sound` (`Eip2935BlockHash.lean:151`), `rejected_of_not_past` (`:271`) | 44, 50 | `PROVED` | Caught: a signed comparison, and no upper bound check |
| T-5 Modulus mismatch (`:27`) | One `slotOf` for both paths (`Eip2935BlockHash.lean:50`), `i2_ring_buffer` (`System.lean:184`), `i4_slot_range` (`Eip2935BlockHash.lean:218`) | 38, 44, 62, 74 | `PROVED` | Caught: modulus 8192 on the write path, on the read path, and on both |
| T-6 Malformed calldata (`:28`) | `rejected_of_size_ne` (`Eip2935BlockHash.lean:277`), `f2_read_sound` (`:151`) | 44, 50 | `PROVED` | Caught: accepting longer input, and accepting shorter input |
| Q-1 Unwritten slots read as zero (`:39`) | `answer` (`Eip2935BlockHash.lean:146`), `ring_of_unsubmitted` (`System.lean:271`) | `read_of_unsubmitted` (115), `fill_length` (108) | `DEVIATION_DOCUMENTED` | `[INACCURACY-2]`. The behavior is right, but the period that the document gives is wrong |
| Q-2 No value check (`:40`) | The value is unrestricted in every obligation about a run | 41, 47, `run_keeps_accounts` (358) | `PROVED` | The last theorem shows that the code never moves ETH out |
| Q-3 Any calldata length on submit (`:41`) | `f1_submit_succeeds` (`Eip2935BlockHash.lean:136`) | 41 | `PROVED` | |
| Q-4 Window of 8,191 blocks (`:42`) | `N` (`Eip2935BlockHash.lean:44`), `accepted_queryBytes` (`:289`) | 47 | `PROVED` | |

## Spec-Integrity Findings

### P0

None.

### P1

None.

### P2

**P2-1. The I-4 obligation does not cover storage keys that were already warm.** `Spec/Eip2935BlockHash.lean:218-223` limits only the keys that a run *adds* to the EVM's access record. If a key above 8190 were in that record before the run, for example from an access list, this statement would not flag its use. The locked comment says so (`:214-217`). `[CHECK-6]` (`docs/FINDINGS.md:249-254`) and `docs/SPEC_DEVIATIONS.md` do not.

- **Why it hides nothing:** The statement holds for every starting record, including an empty one, where the run adds every key it uses. I also proved the claim without this gap, using a second record in EthLib that takes warm and cold keys alike and starts empty in each transaction. Whatever was warm before, every key that a run loads or stores is one of the slots 0 to 8190. So what is missing is a sentence in the documents, not a part of the proof.
- **Next step:** Add that sentence to `[CHECK-6]`. Exporting the stronger theorem is optional.

**P2-2. Two descriptions of premises are inexact.**

- `Spec/System.lean:107-108` says that the collision condition is about code that a transaction deploys or delegates to. The condition itself (`:114`) also covers the data that every frame returns. `docs/FINDINGS.md:193` has it right.
- `docs/FINDINGS.md:234` lists "contract deployed" as a premise of `correct_answers_in_transaction` (`Summary.lean:184`). The theorem has no such premise, because its history already implies it.
- **Why they hide nothing:** Breaking the collision condition takes other bytes with the Keccak-256 hash of the pinned code. The second sentence asks for more than the theorem needs.
- **Next step:** Correct `docs/FINDINGS.md`, and the locked comment when the spec is next unlocked.

**P2-3. The proofs are for a fork that mainnet has left.** `Evm/Contract.lean:23` sets `fusaka`. In EthLib's schedule it ended on 2025-12-09, and BPO2 is active now. This is disclosed in `docs/FINDINGS.md:14` and `docs/SPEC_DEVIATIONS.md:7-13`.

- **Why it hides nothing:** I changed only that constant and rebuilt. Everything checks for Pectra, BPO1 to BPO5 and Dencun. For Glamsterdam the submission proofs fail, as documented (`Proofs/Eip2935BlockHash/Submit.lean:39`, `:105` and `:110`).
- **Next step, for the harness owner:** Move the harness to BPO2 and rerun it. The submission proofs need new work before Glamsterdam.

**P2-4. Three sentences in the input documents are still wrong.** They are `docs/SPEC.md:32` (I-3), `docs/SPEC.md:41` (A-1) and `docs/THREAT_MODEL.md:39` (Q-1). A fourth, on freshness (`docs/SPEC.md:21`), is true only together with A-1.

- **Why it hides nothing:** `docs/FINDINGS.md:73-104` explains and corrects the three, and `:119` covers the fourth.
- **Next step, for the owner of the documents:** Adopt the replacement texts at `docs/FINDINGS.md:81`, `:104` and `:94`. The locked Lean spec needs no change.

**P2-5. One extra theorem has no proved example.** `correct_answers_on_chain` (`Summary.lean:260`) assumes that the block's other system calls never write to this contract as `SYSTEM_ADDRESS`. The checklist asks for a proved witness for assumptions about other contracts, and Lean has none for this one. `docs/FINDINGS.md:259` says so.

- **Why it hides nothing:** The theorem is not a locked obligation, and no status in the matrix depends on it. Its premises can also be met. I built a small chain that holds this contract and EthLib's copies of the other three system contracts. EthLib's `stateTransition` accepts its blocks 2 to 5, the premises hold in each, and all 20 reads that the theorem covers return the right header hash. This was evaluated, not proved.
- **Next step:** Proving such an example is optional.

## Premises, seen from an attacker

These are the premises that limit a locked obligation. All of them are in `docs/FINDINGS.md`, at the lines given. I also compared the documented premises of the 22 extra theorems with their Lean statements. They match, apart from the one in P2-2.

| Premise | Can an attacker break it? | What covers that case | Documented |
|---|---|---|---|
| `NUMBER >= 1` | No (A-2) | `block0_accepts` (282), `block0_submits` (289) | `:133-141` |
| `NUMBER`, calldata size and gas below `2^256` | No. EthLib's types lack these bounds, but any real chain meets them | Not needed | `:191-192` |
| At least 21,000 gas, for "succeeds" and "reverts" | Yes, by sending less | `f2_read_sound` (44) holds at any gas, and a failed read returns no data. The figure is the base price of a transaction, not a number taken from the bytecode | `:143-161`, `:213` |
| No ETH sent, in `f2_external_read` | Yes, by sending some | The obligations about runs allow any value. I also proved the same answers for every whole message that EthLib completes, with any value | `:244` |
| No precompile moved, and code taken from the contract's own address, in `f2_external_read` | No. Only a simulation moves precompiles, and every `CALL` or `STATICCALL` to the contract takes its code from there | Not needed | `:244` |
| A-1 at every call depth | Only with the key of `SYSTEM_ADDRESS`, or with code there | `no_system_caller` (198) | `:96-104`, `:193` |
| No Keccak-256 collision with the pinned code | Only by finding one | Nothing. It is a cryptographic assumption | `:193` |
| `n >= m`, and in I-3 two hashes that differ | Only by asking for a block whose hash was never submitted, while it is in the window | `read_of_unsubmitted` (115) and `fresh_contract_answers` (137): the read returns the old word of the slot, or zero if the contract started empty | `:73-81`, `:233` |
| Other protocol steps leave the contract alone (`System.lean:165`) | No, users do not run those steps | `correct_answers_on_chain` (260) replaces it with weaker conditions | `:194`, `:231` |
| A read starts from the storage that the block left (`System.lean:172`) | No | `calls_in_transaction_are_reads` (174) proves it for user transactions | `:195`, `:230` |
| 30,000,000 gas and a frame that is not static, for a submission | No, the protocol makes that call | `f1_protocol_call` (65) has neither premise | `:221-222` |
| The code runs at its own address, in an account that exists | Yes, by delegating to the code from another account | This affects only the delegating account: `delegated_read` (342), `delegated_read_only` (352) | `:163-171`, `:191` |

## Checklist results

| Check | Result | Evidence |
|---|---|---|
| 1. Reverse-engineered spec | PASS | My own version of the requirements follows from the exports. `Spec/` contains no jump target and no gas figure taken from the bytecode. Its two Lean files are identical to the copies that the Mapper made before the Prover started |
| 2. Hidden premises | PASS | See the section above |
| 3. Vacuity | PASS | The premises can be met for one run, with any caller, calldata, value and static flag (`Eip2935BlockHash.lean:231`), and for histories (`i2_not_vacuous`, 83). `user_reads_submitted_hash` (233) is a full example with a signed transaction. No obligation assumes anything about the code of another contract. See P2-5 for the one extra theorem that needs such an assumption |
| 4. `Summary.lean` proves the locked statements | PASS | Each of the 17 locked predicates is itself the type of exactly one exported theorem (38 to 86). None of the 40 statements uses a definition from `Proofs/`. The `spec_proof_separation` and `spec_lock` gates pass (`../rounds/round-03/gate-report.md:5-6`), and I recomputed all 13 hashes in the manifest |
| 5. Obligations | PASS | Each of the 17 predicates says what its `requirements` say, subject to P2-1 for I-4 and `[INACCURACY-1]` for I-3. `excluded` is empty (`Spec/obligations.json:21`) |
| 6. Coverage | PASS | 25 rows in the matrix: 22 `PROVED`, 3 `DEVIATION_DOCUMENTED`, 0 `MISSING_OR_WEAKENED` |
| Build and kernel | PASS | A fresh `lake build --wfail` in a copy exits 0 with no warnings. All 42 axiom entries stay within the three allowed axioms. `leanchecker` accepts all 22 modules, and rejects a false proof that I planted as a control |

## Limits of this review

- **EthLib is the model of the EVM.** I traced the bytecode by hand against F-1 and F-2, but did not compare EthLib with a real client, or the pinned bytes with the code at the mainnet address.
- **Fork dates come from EthLib's schedule.** I did not check them elsewhere.
- **Two checks were evaluated, not proved:** the 28 altered versions and the chain in P2-5. Lean does prove that a reported violation makes the locked statement false, but the runs themselves used Lean's interpreter.
- **My version of the requirements uses a little of the package's own proof code.** Besides the exported theorems, its proofs use three helper lemmas from `Proofs/System.lean`, which the kernel has also checked.
- **Side effect outside the workspace.** Building my copy refreshed git's file-status cache (`.git/index`) in the 14 shared packages under `/opt/template/.lake/packages`. All 14 are still at their pinned revisions, with no changed files. In the workspace, all 41 files have the same hashes as before the review.
- **Scripts.** They are in `/tmp/specreview/` on this machine, and are not part of this report.

SPEC_VERDICT: ALIGNED
