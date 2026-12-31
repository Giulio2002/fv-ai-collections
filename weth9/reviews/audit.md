# Audit: `weth9`, round 11

**Result: `VERIFIED`.** I found no bug, no inaccuracy and no weird behavior that `docs/FINDINGS.md` does not already describe. All ten mechanical gates pass, and I repeated each check on a copy with my own commands. Nothing blocks. Section 3 lists six improvements, all P2.

- **What was audited:** the pinned runtime of WETH9 (3,124 bytes, Keccak-256 `0xd0a06b12…b25e23`), the locked specs, the 48 exported theorems and the docs, under the rules of Fusaka.
- **How:** from scratch, with my own disassembler, my own EVM and a second proof checker. All builds and tests ran on copies in `/tmp`. The 69 files of the workspace have the same SHA-256 as before the audit, and this report is the only new file in `rounds/`.

`Spec/`, `Proofs/`, `Evm/`, `Test/` and `Summary.lean` are below `Weth9Verify/`. PCs are hexadecimal. Terms used below:

| Term | Meaning |
|---|---|
| `S` | The sum of all WETH balances |
| `B` | The ETH that WETH9 holds. Solvency is `S <= B`. |
| Run | One message with all its nested calls |
| Takes effect | A call succeeds, and no failure around it rolls it back |

## 1. Bugs, Inaccuracies & Weird Behaviors Summary

### 1.1 Bugs

**None.** The points where WETH9 could lose money, checked by hand on the opcodes and by random testing:

| Attack | Why it fails | PCs |
|---|---|---|
| Withdraw the same balance twice | The debit is stored before the only `CALL`. No path writes storage after it. | `SSTORE 0a73`, `CALL 0aa4` |
| Keep going after a failed payment | The result of the `CALL` is tested, and zero reverts | `0aaa`–`0ab3` |
| Mint by sending to oneself | The balance of `dst` is read after the debit of `src` is stored | `SSTORE 091b`, `SLOAD 0961` |
| Spend without an allowance | The allowance that is checked is the one that is debited. The check is skipped only if `src` is the caller, or if the allowance is exactly 2^256-1. | `EQ 070b`, `EQ 07b2`, `LT 0838`, `SSTORE 08cd` |
| Hide something in the code | I enumerated all paths: 30 feasible ones, 11 selectors plus the fallback, and only constant jump targets and memory offsets | whole runtime |

### 1.2 Inaccuracies

`docs/FINDINGS.md` lists 15. I repeated their figures and found no new one.

| State | Entries |
|---|---|
| Wrong statements in `docs/SPEC.md` or `docs/THREAT_MODEL.md`, each with a correction | INACCURACY-1 to -7, and -9 |
| Resolved gaps between the locked spec and the intent | INACCURACY-8, -11, -12, -13, -15 |
| Still open, documented, no effect on the contract | INACCURACY-10 (fork), INACCURACY-14 (exact flow) |

The two open ones do not block:

- **INACCURACY-10: the theorems are about Fusaka, and mainnet has left that fork.** The manifest sets this fork, so the task is met. I also rebuilt everything with the fork set to BPO2, which is in force now: `lake build --wfail` exits 0.
- **INACCURACY-14: the exported I-2 is exact only if no SELFDESTRUCT in the run names WETH9.** The exact form for every run is proved in `rounds/round-09/evidence/ExactFlow.lean:472`. I compiled it against the current sources. It uses only the three standard axioms and implies the locked theorem. The operator chose not to export it.

### 1.3 Weird behaviors

`docs/FINDINGS.md` lists 10, and all of them are real. I also started from the oddities that are known for WETH9 and looked each one up. None is missing:

| Known oddity | Documented in |
|---|---|
| `permit` and `decreaseAllowance` "succeed" and do nothing | WEIRD-4 |
| Anyone can log a `Transfer` of zero from any account | WEIRD-1 |
| Short calldata multiplies the amount | WEIRD-2 |
| Deposits and withdrawals log no `Transfer` | WEIRD-3 |
| A plain `transfer` or `send` of ETH to WETH9 fails | WEIRD-5 |
| `totalSupply()` counts ETH that was forced in | WEIRD-8 |
| WETH sent to WETH9 itself or to the zero address is lost | Q-5 of the threat model, confirmed at `docs/FINDINGS.md:496` |
| Unknown selectors fail under STATICCALL and burn the gas | INACCURACY-1 |
| Contracts and EIP-7702 accounts can fail to withdraw | INACCURACY-4 |

### 1.4 Suspicious hypotheses

I read every hypothesis of the 48 exported theorems. None excludes dirty address bits, short calldata, transfers to oneself, amounts near 2^256, or low gas in the theorems about effects. These do leave something out, and each is documented:

| Hypothesis | What it leaves out | Judgement |
|---|---|---|
| `TARGET_FORK` (`Evm/Contract.lean:23`) | Every fork but Fusaka | INACCURACY-10 |
| `SlotsApart` (`Spec/System.lean:104`), `NoCollision`, `TransactionApart` | Collisions of Keccak-256 | Unavoidable. `approve_mints_of_collision` shows what one would do (INACCURACY-9). |
| `isStatic = false` | STATICCALL, in the claims that a call succeeds | INACCURACY-1 |
| `ForcesEther` (`Spec/System.lean:355`) | The equality of I-2, after a SELFDESTRUCT that names WETH9 | INACCURACY-14 |
| `AcceptsPayment` (`Spec/System.lean:589`) | Recipients that accept only if something is warm | Two more theorems cover them (INACCURACY-11) |
| `MetadataIntact`, `FreshlyDeployed` | Other values in slots 0 to 2 | The constructor is out of scope (INACCURACY-6) |
| `Solvent` at the start of a run | Insolvent states | Proved for every reachable state. For the live contract it needs a check on chain (P2-2). |
| `HasCodes` | States that do not know the code of an account | True of a full node |
| `Runnable` (`Spec/Weth9.lean:359`) | Too little gas, in the claims that a call succeeds or reverts | The gas is at most 8,388,608, half of what a transaction may use |

**One point that the docs do not make.** I-3, I-4 and I-7 begin with "there is a list `calls`". They would be weak if a run could have several such lists. It cannot: I proved that each run has exactly one. The spec review of round 10 has the same result in its appendix D. This is no defect, but the exported theorems do not show it (P2-4).

## 2. Checklist results

### 2.1 Bugs, inaccuracies and weird behaviors: PASS

| Check | Result |
|---|---|
| Disassembly against `docs/disasm/weth9.disasm.txt` | Same 1,555 instructions |
| `docs/LAYOUT.md` | All 11 rows of the selector table and all 44 pairs of opcode and PC are right. So are the 30 paths, the 71 unreachable instructions (`0548`–`0572`, `0b9b`–`0bc5`, `0c08`), the stack depth of 18 and the 64 jump targets. |
| PCs in `docs/FINDINGS.md` | All right |
| Gas and behavior figures in `docs/FINDINGS.md` and `docs/LAYOUT.md` §11 | Repeated on my EVM without a difference, including the receipt examples. The Glamsterdam column was repeated on EthLib. |
| Text that round 11 changed | Read line by line, no wrong sentence found |
| Format of the 34 cards | Matches `docs/FINDINGS_TEMPLATE.md` |
| Points left open by the round-10 spec review (S-1 to S-6) | S-1 and S-3 to S-6 are closed. S-2 is INACCURACY-14. |

**Random tests**, each with a control in which I planted faults:

| Test | Calls | Differences | Planted faults noticed |
|---|---:|---:|---|
| WETH9 on my EVM against F-1 to F-7 and `S <= B`, with callees that reenter up to 8 levels deep with almost unlimited gas | about 374,000 | 0 | 12 of 12 |
| EthLib against my EVM: result, gas, output, storage, ETH, logs and refunds | 29,000 | 0 | 6 of 6 |

The second test matters because every proof relies on EthLib's model of the EVM. EthLib has no `extern`, `implemented_by` or `csimp`, so the code that ran comes from the same definitions that the theorems use.

### 2.2 Counterexample validation: not applicable

There is no `[BUG]` entry and no `docs/COUNTEREXAMPLE.md`, and I found no reason for one.

### 2.3 Bytecode authenticity, spec lock and separation: PASS

| Gate | Result | Evidence |
|---|---|---|
| `bytecode_pin`, `hash_test` | PASS | Size and hash recomputed with my own Keccak-256. Also proved in Lean: `System_i1_documented_runtime` (`Summary.lean:143`). |
| `immutable_files`, `spec_lock` | PASS | All 10 pinned and 3 locked files match the manifest |
| `spec_proof_separation` | PASS | No import from `Proofs/` in `Spec/`. No exported statement uses a definition from `Proofs/`. |
| Exact predicates | PASS | The type of each of the 39 obligations is exactly the locked constant |
| Proofs depend on the bytes | PASS | With one opcode changed (`0a92` or `07b2`), `exec_eq_tree` (`Proofs/Exec/Tree.lean:135`) fails. With one byte of the metadata changed, the hash theorem fails (`Proofs/Exec/Runtime.lean:44`). |
| Call boundaries | PASS | WETH9 is the only contract. `Proofs/System.lean` and `Proofs/Exec/` cover arbitrary other code around it and inside `CALL 0aa4`. |

### 2.4 Kernel soundness, axioms and coverage: PASS

| Gate | Result | Evidence |
|---|---|---|
| `lake_build` | PASS | From scratch: exit 0, 2,170 jobs, no warning |
| `forbidden_tokens` | PASS | None, and no option that weakens the kernel |
| `axioms_audit` | PASS | 61 entries, only `propext`, `Classical.choice` and `Quot.sound` |
| `summary_coverage`, `spec_obligations` | PASS | 48 of 48 theorems have an axiom entry, and 39 of 39 obligations are proved |
| Second opinion on the proofs | PASS | `leanchecker` accepts all 49 modules. nanoda, a separate checker, accepts the 48 exported theorems. |

### 2.5 Anti-vacuity and completeness: PASS

- **The premises can hold together.** `NonVacuousWitnesses` (`Spec/System.lean:651`) gives a withdrawal that is accepted and one that is rejected. `i5_premises_have_a_witness` (`Summary.lean:385`) does the same for I-5. For the two transaction theorems, two signed transactions were run on EthLib, and I repeated that run.
- **The new theorems are tight.** Lean rejects nine wrong versions of them (`rounds/round-11/evidence/run.sh`, exit 0 on my copy).
- **The proofs are about the real EVM model.** The statements use EthLib's `processMessage`, `processCreateMessage`, `processTransaction` and, for I-5, `runFrame`.

**Every item of `docs/SPEC.md` is covered:**

| Item | Locked statements | Key PCs |
|---|---|---|
| Common rules | `Spec/Weth9.lean:412`, `:420` | 10 value guards, `00c3` to `03de` |
| F-1 `deposit` | `Spec/Weth9.lean:431`, `:435` | `ADD 0486`, `SSTORE 048c`, `LOG2 04db` |
| F-2 fallback | `Spec/Weth9.lean:439`, `:443` | `00af` |
| F-3 `withdraw` | `Spec/Weth9.lean:502`, `:517`, `:528` | `LT 0a1b`, `SSTORE 0a73`, `CALL 0aa4`, `LOG2 0b02` |
| F-4 `approve` | `Spec/Weth9.lean:548`, `:554` | `SSTORE 05fd`, `LOG3 0663` |
| F-5 `transferFrom` | `Spec/Weth9.lean:565`, `:574`, `:579` | `068c`–`09d8` |
| F-6 `transfer` | `Spec/Weth9.lean:587`, `:595`, `:600` | `0bce`–`0be2`, then `068c` |
| F-7 getters | `Spec/Weth9.lean:625`, `:634`, `:639` | `04dd`, `066d`, `0b05`, `0b18`, `0b30`, `0be3` |
| I-1 solvency | `Spec/System.lean:287`, `:291`, `:297`, `:305`, `:347` | |
| I-2 exact flow | `Spec/System.lean:363`, `:377` | Limit: INACCURACY-14 |
| I-3 no unauthorised debit | `Spec/System.lean:409`, `:416` | |
| I-4 allowance integrity | `Spec/System.lean:416`, `:435`, `:461` | |
| I-5 reentrancy | `Spec/System.lean:498`, `:515`, `:537` | `SSTORE 0a73` before `CALL 0aa4` |
| I-6 no overflow | `Spec/System.lean:567` | `ADD 0486`, `ADD 0962` |
| I-7 redeemability | `Spec/System.lean:602`, `:610`, `:620` | `09d9`–`0b04` |

### 2.6 What this audit does not show

- **Nothing was checked on chain.** I had no network access. That slots 0 to 2 hold the documented values comes from the operator's note.
- **I did not read every proof by hand.** I read the locked specs, `Summary.lean` and the modules that round 11 added. For most of the other proof modules I rely on the three checkers (Lean's kernel, `leanchecker` and nanoda).
- **The comparison of EthLib with my EVM is a test, not a proof.** In it, a payee gets at most 2,300 gas, as in reality. Payees with more gas ran only on my EVM.

## 3. Actionable findings

**P0:** none. **P1:** none.

**P2, optional.** Only the operator can do P2-1, P2-2, P2-3 and P2-6, because they need locked files or access to the chain.

| ID | What | Next step |
|---|---|---|
| P2-1 | The theorems are not about the rules in force today (INACCURACY-10) | Change `.fusaka` to `.bpo2` at `Weth9Verify/Evm/Contract.lean:23`, and update the fork and the hash of that file in `harness_manifest.json`. No proof has to change. Glamsterdam is due on 26 January 2027. Before then, let F-1 and F-2 (`Spec/Weth9.lean:431`, `:439`) allow the extra log of the system address, and give `gas_bound` (`Summary.lean:402`) a new number. |
| P2-2 | `S <= B` was never checked for the live contract | At one block since Fusaka, check the code hash, slots 0 to 2 and `S <= B`. For `S`, take all non-zero storage slots of WETH9 and add up those that belong to accounts in its `Deposit` and `Transfer` logs. Every other non-zero slot should be an allowance or one of slots 0 to 2. |
| P2-3 | The exact I-2 is proved but not exported (INACCURACY-14) | Add `Brings` (`rounds/round-09/evidence/ExactFlow.lean:26`) to `Spec/System.lean`. Export `exact_flow_of_every_run` (`:472`), with an entry in `Test/Axioms.lean`. |
| P2-4 | No exported theorem says that `calls` in I-3, I-4 and I-7 is the only such list | Move `list_unique` (`rounds/round-10/spec-review.md:1395`) into `Proofs/Exec/Effective.lean` and export it next to `ledger_is_trace` (`Summary.lean:250`), with an entry in `Test/Axioms.lean`. Add one sentence to CHECK-5 (`docs/FINDINGS.md:532`). |
| P2-5 | The premises of `transaction_is_one_run` and `transaction_keeps_the_invariants` were shown to hold together only by running two transactions | Prove in Lean that one concrete transaction meets them. `docs/PLAN.md` already lists this. |
| P2-6 | Eight wrong statements are still in `docs/SPEC.md` and `docs/THREAT_MODEL.md`, so whoever reads only those files is misled | When these files are next unlocked, apply the wording that INACCURACY-1 to -7 and -9 recommend |

VERDICT: VERIFIED
