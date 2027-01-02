# Audit Report, Round 6: `aave-v3-ethereum`

**I found no security bug, no new inaccuracy and no gap in the proofs. All ten gates pass, all 97 locked statements are proved, and none of them is vacuous. The verdict is `VERIFIED`.**

What was open after round 5 (SR-1 to SR-4 and AUD-24) is settled. I have one optional suggestion, AUD-25 (P2). Two facts are not yet proved in the package: that a real run can meet the premise `NoCollision`, and that for each of the 69 functions some call meets all premises. I proved both in Lean, and the proofs build in a copy of the package (section 3).

I tested the claims on the pinned bytes, with an EVM of my own and a model of the Pool that I wrote from the text of `docs/SPEC.md` and its listed corrections. I also built the Lean package from scratch in a copy, and had Lean's kernel check every module a second time.

Words used here:

- **The Pool** is the proxy `aave_pool_eth` with the implementation `aave_pool_eth_impl` behind it.
- **The admin** is the admin of the proxy: the addresses provider `0x2f39…4e9e`.
- **`G`** is the reentrancy flag, in the transient slot `0x9b779b17…5f00`. 27 functions set it while they run. `flashLoan`, `flashLoanSimple` and `rescueTokens` only look at it. Together these are **the 30 functions**.

The specification is no longer purely blind: it was tested on the bytecode and corrected twice before the proofs (`docs/SPEC_AMENDMENTS.md`).

## What is left to do

| Who | What |
|---|---|
| Prover (optional) | Add the two proofs of AUD-25 to the package. A tested patch is ready |
| Whoever holds the lock on `docs/SPEC.md` and `docs/THREAT_MODEL.md` | Take over the 14 corrections in `docs/SPEC_DEVIATIONS.md`, section 1.1. I checked them against the bytes; they are right |
| Somebody with the code of the five libraries | Check that they never write `G` (assumption A-1, `[CHECK-13]`) |
| Somebody with access to the chain | Read the few storage bytes that `[CHECK-13]` names as not read |

## 1. Bugs, Inaccuracies & Weird Behaviors Summary

**Bugs**: none. There is no `[BUG]` card and no `docs/COUNTEREXAMPLE.md`, and nothing I ran calls for one.

**New inaccuracies or quirks**: none.

**Points from round 5**: all settled.

| # | What changed | What I saw |
|---|---|---|
| SR-1 | New theorem `extra_premises_hold_together` (`Summary.lean:330`) | It gives every premise of `flag_stays_set`, `flag_held_during_calls`, `flag_balanced`, `pool_call` and `pool_call_complete`. `rounds/round-06/tools/Applies.lean` applies these five to it word for word, and Lean accepts it. It also covers `Modest` and `ModestInAll`, as the review asked. On my EVM, its transaction takes 1,039 steps and 5 calls. The library's call back into the Pool is refused with `0x3ee5aeb5`, and the whole transaction reverts |
| SR-2 | Text about the logs of a failed call (`docs/FINDINGS.md:29`, `docs/SPEC_DEVIATIONS.md:225`) | Right. In the failing batch there is one log while the implementation runs, and none after the call |
| SR-3 | `extra_revision_never_falls` is exported (`Summary.lean:335`) | Right, and `[CHECK-8]` states its limits correctly. `revision_slot.py` gives the recorded result again |
| SR-4, AUD-24 | One sentence of `[WEIRD-17]` (`docs/FINDINGS.md:440`) | Corrected |

**Documented quirks**: I ran the cases of the 13 `[INACCURACY]` and 17 `[WEIRD]` cards again. Each card says what the bytes do. `[INACCURACY-4]`, `[INACCURACY-5]`, `[INACCURACY-7]` and `[INACCURACY-8]` are about documents or Lean definitions, so I checked those partly by reading.

**Hypotheses**: none hides a bug. I also ran the code outside of each premise. It either reverts and changes nothing, or does what a document already says:

| Outside of the premise | What the bytecode does | Where | Covered or recorded in |
|---|---|---|---|
| An address, `bool` or small number with one bit too many, for each of the 89 such arguments | Reverts without data, before any call | `0x3fef`, `0x400c`, `0x4081`, `0x4091`, `0x413a`, `0x49ac` | `malformed_rejected` |
| An address in a list, with one bit too many | `mintToTreasury` reverts. `flashLoan` drops the extra bits and goes on | `0x3fef`; `AND` `0x526f` | `mint_to_treasury_checks_assets`; `[INACCURACY-1]` |
| Calldata one byte too short, or of 0 to 3 bytes | Reverts without data | The length check of each decoder, such as `0x4606` for `withdraw`; `0x3f8` | `malformed_rejected` |
| Ether, for each of the 69 functions | Reverts without data | `0x000e` | `nonpayable` |
| A relative offset of 2^255 or more | Passes a signed check, and may point back or give an empty label | `SLT` `0x4f12`, `SGT` `0x4f3e` | `[WEIRD-3]`, `[WEIRD-14]` |
| `G` is neither 0 nor 1 | Counts as set, in all 30 functions | `0x3af3`, `0x2bd8`, `0x1851`, `0x3506` | `docs/SPEC_DEVIATIONS.md:149` |
| A static call of a guarded function | Halts | `0x3e5a` | `guarded_functions_need_writes` |
| A callee without code, one that fails, an answer of 31 bytes or with dirty bits (55 calls, 5 cases each) | Each as in the tables of 3.4. Only a failing `permit` is ignored, also one that runs out of gas | `0x4ae0`, `0x4de6`, `0x50f0`, `0x548a`, and the code checks before the call | `docs/LAYOUT.md`, 3.4; `[INACCURACY-2]`; `i10_failed_permit_changes_nothing` |
| Any amount of gas | Fails and changes nothing, or does what it does with plenty of gas. A costly `permit` can run out of gas on the way (see the row above) | | `docs/SPEC_DEVIATIONS.md:127` |
| Overflow: too much interest, or a list of 65,535 reserves | Reverts: without data, or with `Panic(0x11)` | `0x3e89`, `0x510f` | `[INACCURACY-10]`; `f21_init_reserve` |
| A reserve that was updated after the block | Both interest views revert with `Panic(0x11)` | `0x510f` | `docs/SPEC_DEVIATIONS.md`, 2.2 |
| A stored label whose length is broken | Reverts with `Panic(0x22)` | `0x4cb2` | `docs/LAYOUT.md:380` |
| `initialize(address)` on an account without code, or during an initialisation | Succeeds | The refusal at `0x3454` is not reached | `[INACCURACY-3]` |
| The proxy has no implementation, or one without code | A call succeeds and does nothing | `0x482` | `docs/LAYOUT.md:98`, `[INACCURACY-13]` |
| The implementation slot holds only high bits | Anyone can run the proxy's own `initialize` | `SSTORE` `0x591` | `[INACCURACY-12]` |
| The sender is the admin | The fallback refuses | `0x56e` | F-2, `[INACCURACY-6]` |

Equal arguments, such as a transfer to oneself, are no special case. My model has no rule for them and agreed in every run. My random runs draw their addresses from a small set, so equal ones are common.

## 2. Checklist results

| # | Check | Result | Evidence |
|---|---|---|---|
| 1a | Every hypothesis of every theorem in `Summary.lean` | PASS | The table above. A mechanical list of the premises of all 97 statements agrees with the 47 rows of `docs/SPEC_DEVIATIONS.md`, section 2 |
| 1b | Bytecode against `SPEC.md`, `LAYOUT.md` and the disassembly | PASS | See "How I compared the bytes". `docs/disasm.txt` and both files in `docs/disasm/` match the bytes in all 15,433 lines. All 145 places where a document names an opcode with its program counter are right |
| 1c | Everything recorded in `FINDINGS.md` | PASS | Dashboard (`docs/FINDINGS.md:39`), index (`:51`) and cards follow the template: 46 cards and 46 rows, in the same order, with the same severity and status. The counts 0, 13, 17 and 16 match. I know of no quirk that is not recorded |
| 1d | Reentrancy | PASS | See "Reentrancy" |
| 2 | Counterexamples | nothing to check | No `[BUG]` card, no `docs/COUNTEREXAMPLE.md`, no theorem `counterexample_*` |
| 3a | `bytecode_pin`, `immutable_files`, `spec_proof_separation`, `spec_lock`, `hash_test` | PASS | `rounds/round-06/gate-report.md:3`–`6`, `:9`. Recomputed by me: 2,400 and 21,814 bytes, both Keccak-256 hashes, 13 immutable and 9 locked files, no import of `Proofs/` in `Spec/`. `Test/Hash.lean` prints `CODE OK` twice. The project hash `0xe4ed5938…e5b2` is not a Keccak-256 hash, as the task calls it, but a SHA-256 hash of the two code hashes (`docs/PLAN.md:412`). I get the same value |
| 3b | The Prover proved exactly the locked statements | PASS | For each of the 97 names in `Spec/obligations.json`, Lean accepts a theorem of `Summary.lean` at exactly that type. `excluded` is empty |
| 3c | `Proofs/System.lean` ties the two contracts together | PASS | `pool_call` (`Spec/System.lean:87`) covers the `DELEGATECALL` of the proxy (`0x472`) and the run of the implementation in one statement. `pool_writers`, `pool_code` and the three statements about `G` cover whole runs at any depth. `Applies.lean` and AUD-25 apply 7 of the 11 system statements to one concrete transaction |
| 4a | `forbidden_tokens`, `lake_build`, `axioms_audit`, `summary_coverage`, `spec_obligations` | PASS | `gate-report.md:7`, `:8`, `:10`–`:12`. My clean build: 5,702 jobs, exit 0, no warning. All 102 theorems of `Summary.lean` are among the 186 in `Test/Axioms.lean` |
| 4b | Only the three allowed axioms, checked by the kernel | PASS | 183 of the 186 theorems use the three, the others only `propext`. `leanchecker` accepts all 158 modules that contain anything; the root file has only imports |
| 5a | No contradictory premises | PASS | For each of the 69 functions, I proved in Lean that some transaction to the Pool calls it, succeeds, and meets all premises of `pool_call`, `pool_call_complete` and the statements F-4 to F-28 (AUD-25). `extra_premises_hold_together` shows that the premises of the three statements about `G` hold in one transaction, and AUD-25 shows it for `code_never_changes` and `pool_code`. The other statements ask for simple things, such as ether, a bad encoding, a static call, `G` set or a callee that fails. My test runs contain all of these |
| 5b | A witness for every assumption about callees | PASS | `NonVacuousWitnesses` (`Spec/System.lean:457`): 14 runs in pairs, such as a library that accepts and one that refuses. `LibrariesKeepFlag`, `Affordable`, `Modest` and `ModestInAll` hold in the transaction of `extra_premises_hold_together` |
| 5c | The theorems are about EthLib's real execution | PASS | `Completed` (`Spec/Run.lean:49`) is `processMessage`. `path_of_runFrame` (`:109`) and `runs_of_completed` (`:138`) get the steps and calls of a run from `runFrame` |
| 5d | The whole of `SPEC.md` is covered | PASS | Each of F-1 to F-28 and I-1 to I-10 is named by at least one of the 97 statements. F-20 belongs to `f21_init_reserve`, `f22_configuration`, `f23_configurator_calls` and `i4_role_gating`. I-6 belongs to `f6_position_managers`, `i5_user_consents`, `i8_direct_write_set` and `pool_writers` |

### How I compared the bytes

- **The implementation against my model**: 666,000 random runs, no deviation. Each of the 69 functions succeeded in some of them. Together they executed 14,353 of the 14,442 instructions; the other 89 are exactly the dead ones in `docs/LAYOUT.md`, 3.9. My first batch of 660,000 showed 33 deviations. All came from a mistake in my test program. With that fixed, the same runs show none.
- **The proxy and the whole system**: 126,917 random runs, no deviation. Of the 981 instructions of the proxy, 956 ran; the other 25 are the dead ones in `docs/LAYOUT.md:79`.
- **EthLib's EVM against mine**: 62,110 cases with the same outcome, answer, gas, steps, storage, logs and calls. I left out calls to precompiles.
- **Gas**: 48,199 runs of all 69 functions, from 0 to 40 million gas, with callees that use gas themselves.
- **Limits of the decoders**: 6,800 calls with unknown selectors, 14,019 different calldata at the limits, 4,752 short answers and 4,000 labels, all as expected.
- **Planted errors**: I changed a single instruction, 3,407 times. The tests noticed 3,061 of the changes. I judged the other 346 by reading, in groups: dead code, checks that are made twice, masks on values that are always clean, and constants or pointers that nobody uses afterwards. I found none that changes anything observable.
- **Writes**: one `SSTORE` in the proxy (`0x591`) and 21 in the implementation. The only `TSTORE` is `0x3e5a`.
- **Calls**: 3 in the proxy (`0x205`, `0x3b1`, `0x472`) and 38 in the implementation (19 `STATICCALL`, 17 `DELEGATECALL`, 2 `CALL`). Neither contract has a `CREATE`, `CREATE2`, `CALLCODE` or `SELFDESTRUCT`.

### Reentrancy

**Every outgoing call, entered again in every way.** In one normal call each, the 69 functions make 55 calls to other contracts. I tested each of the 55 alone and inside of a batch. At each one, a hostile callee tried 107 entries: the 69 functions, each of the 30 functions inside of a batch, a batch in a batch, the five functions of the proxy, empty calldata and an unknown selector. It entered by `CALL`, directly and through a second contract, on the Pool and on the bare implementation. It also entered the Pool directly by `STATICCALL`, and a library entered both codes by `DELEGATECALL`. That makes 69,122 runs.

**Result**: every run ended as my model says. 21,350 entries reached one of the 30 functions while `G` was set, and all were refused: with `0x3ee5aeb5`, or by the proxy if the callee was its admin. As a control, I called the 30 functions from outside, as each of ten callers. They succeed while `G` is clear and are refused while it is set. In the random runs of the whole system, 4,814 more such entries were refused.

**Covered by these theorems**:

| Runs | Theorems |
|---|---|
| An entry while `G` is set: direct, through a second contract, or by a library that acts as the Pool | `i7_reentry_rejected` and `i7_flag_held_at_calls` (`Spec/AavePoolEthImpl.lean:317`, `:329`). For whole runs at any depth: `flag_stays_set`, `flag_held_during_calls` and `flag_balanced` (`Spec/System.lean:288`, `:299`, `:313`), if the libraries leave `G` alone (A-1) |
| An entry from `flashLoan`, `flashLoanSimple` or `rescueTokens`, which call out with `G` clear | `i7_flag_clear_at_flash_loans` and `i7_no_write_before_a_call` (`Spec/AavePoolEthImpl.lean:339`, `:351`). The Pool can be entered again here, as Q-2 in `docs/SPEC_DEVIATIONS.md`, 1.1, says |
| An entry from `getUserAccountData` or `getReserveData`, which do not look at `G` | `i7_no_write_before_a_call` (`Spec/AavePoolEthImpl.lean:351`), and `[WEIRD-1]` |
| The batch function `multicall`, which calls only the Pool itself | `pool_batch` (`Spec/System.lean:147`): each element is a message of the same caller |
| The other 36 functions | `quiet_functions_never_call` (`Spec/AavePoolEthImpl.lean:363`): they never call out |
| The calls of the proxy to a new implementation (`0x205`, `0x3b1`) | `i1_upgrade_authority`: only the admin. `f3_initialize_rejected`: only while there is no implementation |

## 3. Actionable findings

**P0**: none. **P1**: none.

### AUD-25 (P2, optional): add two proofs that premises can hold

- **Where**: `docs/FINDINGS.md:561` and `:562` (`[CHECK-15]`), and `docs/PLAN.md:331`.
- **What is open**: two facts are not proved in the package. The documents say so openly.
  1. **A real run can meet `NoCollision`.** This is a premise of `code_never_changes` and `pool_code` (`Spec/System.lean:191`, `:241`). It says that no frame of the run puts out other bytes with the Keccak-256 hash of one of the two codes. So far this was only tested.
  2. **For each of the 69 functions, some call meets all premises.** The auditors of rounds 4 and 5 proved this, but outside of the package. So I had to prove it once more.
- **Next step**:
  1. In the root of the workspace: `patch -p1 < /tmp/audit/lean/aud25.patch` (SHA-256 `fd7ff3780ecfa25b82b4a72e144e15240ac181ae9a07f2a5932678cac6031f37`). It adds `OutputStays`, `Outputs`, `OutputHashes`, `NoCollisionHolds` and the folder `Samples/` to `Proofs/Both/`. To `Summary.lean` and `Test/Axioms.lean` it adds `extra_whole_run_premises_hold`, `extra_no_collision_in_witnesses` and `extra_every_function_has_a_sample`. It also adds two imports to `Proofs/System.lean` and a comment to `Proofs/Both/PremisesHold.lean`. None of these files is immutable or locked.
  2. Update the documents, which the patch does not touch: `docs/FINDINGS.md:559`–`564`, `docs/SPEC_DEVIATIONS.md:72` and `:167`, `docs/PLAN.md:249` and `:331`, and the table in `docs/PLAN.md`, 2.4.
- **Tested in a copy**: with the patch, `lake build --wfail` passes (5,734 jobs, no warning). All 189 theorems use only the three allowed axioms, the new files have no forbidden token, and `leanchecker` accepts them.

**The first proof.** The transaction of `extra_premises_hold_together` meets all premises of `code_never_changes` and `pool_code` at once:

```lean
def WholeRunPremisesHold : Prop :=
  ∃ (start : BurnStart F Nat) (evm caller : Frame) (message : Msg) (resume : Frame → Except EvmError Frame),
    AsSent start ∧ Live start.state ∧ SystemDeployed start.state ∧
    NoCollision Code.AavePoolEth.CODE start ∧ NoCollision Code.AavePoolEthImpl.CODE start ∧
    RunReaches F Nat start evm ∧ evm.running = true ∧ step F evm = .ok (.child caller message resume) ∧
    message.currentTarget = POOL ∧ OnPool Code.AavePoolEth.CODE evm
```

An `example` behind it applies both statements to this run word for word. A second theorem shows `NoCollision`, for both codes, in all 14 runs of `NonVacuousWitnesses`. The proof works like this:

1. A step leaves the output of a frame alone, or the frame ends (`resultStays_step`). So only the outputs of the frames that end matter (`outputs_of_runs`).
2. The package already replays such runs in the kernel (`Proofs/Both/Replay.lean`). I do the same and test the output of every frame that ends (`tested_sound`).
3. The test computes the Keccak-256 hash of the output and compares it with the hashes of the two codes (`clean_sound`).

As a control, a test that refuses the output of one inner frame makes the replay fail, as it should. The hash test notices the two codes themselves.

**The second proof.** For each of the 69 functions, `every_function_has_a_sample` gives a transaction to the Pool that calls it and succeeds. It has 16 million gas; for `initialize`, the stored revision is 11. It meets all premises of `pool_call` and `pool_call_complete`. The run of the implementation in it meets all premises of `Implements n`, `Completes n` and `CompletesInAll n`, which are the statements F-4 to F-28. I applied the exported theorems to these runs word for word, and no premise was left over. Small test contracts stand in for the callees, as in the 14 witnesses.

- For 65 functions, the kernel replays the run of the implementation. The replay also counts the bytes of the replies, and so gives `Modest` and `ModestInAll` (`light_sound`).
- The other four use `MCOPY` or `TIMESTAMP`, which the replay does not support. They never call out (`quiet_functions_never_call`), and their script finishes (`sample_of_script`).

As a control, I ran the replay with another configurator, another umbrella, `initialize` at revision 12, an unknown selector and too short calldata. Each time it ended in the expected error.

**Why this does not lead to `FIX`**: that verdict asks for an open lead, a hypothesis that hides something, a missing or vacuous proof, or a failed gate. The premises can hold, as the two proofs show, so these statements are not vacuous. The documents already say what was only tested and what was proved elsewhere, so none of them is wrong.

## 4. What I did not check

- **Facts about the chain** (`[CHECK-13]`): I had no network. That the live Pool meets `Live` rests on what the operator read.
- **Code that is not enrolled**: the five libraries, the provider, the ACL manager and the tokens. Simple stand-ins took their place in my runs. That the libraries leave `G` alone is an assumption (A-1).
- **EthLib**: its EVM is the definition of the EVM here. I compared it with mine, but not for precompiles. I checked that it is at the pinned commit, and used its prebuilt files instead of building it again.
- **The text of most proofs**: I read all statements and the files that tie them to the run, and left the rest to the kernel.
- **All inputs**: my runs are random or chosen. For every input there are only the Lean proofs.

## 5. State of the workspace

**Unchanged.** The 13 immutable and 9 locked files match `harness_manifest.json`, and every file of the workspace outside of `.lake` is the same as in the copy that I made at the start. Only this report is new. My scripts, Lean files and the patch are in `/tmp/audit`, not in the repository.

VERDICT: VERIFIED
