# Spec & Intent Alignment Review: `weth9`, round 11

`Weth9.lean` and `System.lean` are the two locked files in `Weth9Verify/Spec/`, `Summary.lean` is in `Weth9Verify/`, and `FINDINGS.md` is in `docs/`. A *run* is one message with all its nested calls. A call *takes effect* if it succeeds and no failure around it rolls it back. `S` is the sum of all WETH balances, and `B` is the ETH that WETH9 holds.

## 1. Executive Summary

**Verdict: aligned.** The locked specs and the exported theorems say what `docs/SPEC.md` and `docs/THREAT_MODEL.md` ask for. I found no requirement that was bent to fit the bytecode, no contradictory premise, and no undocumented premise that leaves out something an attacker can do.

| Severity | Count | Findings |
|---|---:|---|
| P0, critical | 0 | |
| P1, major | 0 | |
| P2, minor | 5 | S-1 to S-5 |

**The gap that blocked round 10 is closed.** I-3, I-4 and I-7 now count only calls that take effect, so a stranger can no longer switch them off with a call that is rolled back. I then looked for the same weakness in the calls that still count. A stranger can make a contract send a transfer that does take effect, for example with a flash loan, and the locked I-3 and `i7_no_lockout` then say little about that contract. Other exported theorems cover this case, and I proved that no protection is lost (S-2 and the appendix).

**One gap is still open, and it is documented (S-1).** For a whole run, I-2 is exact only if no SELFDESTRUCT names WETH9 as its beneficiary, and even one that fails counts. The half that protects the money has no such condition: in no run is WETH created without ETH, or ETH taken out without burning WETH.

**What this verdict does not cover.** These limits are documented and are not defects of the spec:

- **The rules on mainnet today.** All theorems about calls are about Fusaka, which the harness sets at `Weth9Verify/Evm/Contract.lean:23`. Mainnet has used BPO2 since 7 January 2026 (INACCURACY-10). I built everything for BPO2 on a copy, and all proofs pass unchanged, so I recommend that the operator change that setting. The proofs do not build for Glamsterdam, which is due on 26 January 2027.
- **The state of the live contract.** The theorems on I-1 to I-7 start from a fresh deployment, or from a state in which WETH9 is solvent. Whether `S <= B` holds for the live contract has not been checked on chain (`FINDINGS.md:275`).
- **Collisions of Keccak-256** among the accounts that take part (INACCURACY-9). Solvency cannot be proved without this assumption: `approve_mints_of_collision` (`Summary.lean:414`) shows that a collision would create WETH without ETH.

## 2. Intent Traceability Matrix

The three limits above apply to almost every row, so the notes repeat them only where they change the status. Line numbers in the first column refer to the document in the heading, and those in the third column to `Summary.lean`.

### `docs/SPEC.md`

| Requirement | `Spec/` definition | `Summary.lean` theorem | Status | Notes |
|---|---|---|---|---|
| Immutable, no privileged role (`:5`) | `i1_solvency_preserved` (`System.lean:297`) | `System_i1_solvency_preserved` (`:151`) | PROVED | The code stays in every run. F-1 to F-7 hold for every caller. |
| Enrolled contract (`:11`) | `i1_documented_runtime` (`System.lean:287`) | `System_i1_documented_runtime` (`:143`) | PROVED | Size and Keccak-256 hash |
| One kind of external call (`:17`) | `i5_debits_before_paying` (`System.lean:498`), `payment` (`Weth9.lean:472`) | `System_i5_debits_before_paying` (`:197`) | PROVED | To the caller, with empty calldata. WETH9 sends no other message. |
| Slots 0 to 2 (`:25-27`) | `MetadataIntact`, `FreshlyDeployed` (`System.lean:68`, `:79`) | `System_i1_solvency_reachable` (`:161`) | DEVIATION_DOCUMENTED | Assumed at deployment, then proved to stay (INACCURACY-6) |
| Slots 3 and 4 (`:28-29`) | `balanceSlot`, `allowanceSlot` (`Weth9.lean:246`, `:249`) | All of F-1 to F-7 | PROVED | |
| `S` over all addresses (`:31`) | `totalBalance`, `CoversLedger` (`System.lean:113`, `:122`) | `System_i1_solvency_reachable` (`:161`) | DEVIATION_DOCUMENTED | The sum is over the accounts that take part. Every other slot is proved to be zero (INACCURACY-9). |
| A failed call changes nothing (`:35`) | `common_failure_changes_nothing` (`Weth9.lean:412`) | `Weth9_common_failure_changes_nothing` (`:39`) | PROVED | |
| All functions but `deposit` and the fallback reject ETH (`:35`) | `common_rejects_value` (`Weth9.lean:420`) | `Weth9_common_rejects_value` (`:43`) | PROVED | |
| Missing bytes are zero, upper 12 bytes are ignored (`:35`) | `wordArg`, `addressArg`, `decode` (`Weth9.lean:182`, `:185`, `:188`) | All of F-1 to F-7 | PROVED | |
| F-1 `deposit` (`:37`) | `f1_deposit_effect`, `f1_deposit_succeeds` (`Weth9.lean:431`, `:435`) | `Weth9_f1_*` (`:48`, `:52`) | PROVED | |
| F-2 fallback (`:38`) | `f2_fallback_effect`, `f2_fallback_succeeds` (`Weth9.lean:439`, `:443`) | `Weth9_f2_*` (`:56`, `:60`) | DEVIATION_DOCUMENTED | It fails under STATICCALL (INACCURACY-1) |
| F-3 `withdraw` (`:39`) | `f3_withdraw_effect`, `f3_withdraw_rejects`, `f3_withdraw_follows_payment` (`Weth9.lean:502`, `:517`, `:528`) | `Weth9_f3_*` (`:65`, `:69`, `:74`) | DEVIATION_DOCUMENTED | Only for `wad = 0`, where the callee can get less than 2,300 gas (INACCURACY-3) |
| F-4 `approve` (`:40`) | `f4_approve_effect`, `f4_approve_succeeds` (`Weth9.lean:548`, `:554`) | `Weth9_f4_*` (`:78`, `:82`) | PROVED | |
| F-5 `transferFrom` (`:41`) | `f5_transferFrom_effect`, `f5_transferFrom_rejects`, `f5_transferFrom_succeeds` (`Weth9.lean:565`, `:574`, `:579`) | `Weth9_f5_*` (`:87`, `:91`, `:95`) | PROVED | The sentence on `src == dst` assumes that two slots differ (`FINDINGS.md:580`) |
| F-6 `transfer` (`:42`) | `f6_transfer_effect`, `f6_transfer_rejects`, `f6_transfer_succeeds` (`Weth9.lean:587`, `:595`, `:600`) | `Weth9_f6_*` (`:99`, `:103`, `:107`) | PROVED | |
| F-7 getters (`:43`) | `f7_words_effect`, `f7_strings_effect`, `f7_getters_succeed` (`Weth9.lean:625`, `:634`, `:639`) | `Weth9_f7_*` (`:112`, `:117`, `:122`) | PROVED | `name` and `symbol` need the right strings in slots 0 and 1, as in every reachable state |
| I-1 solvency (`:47`) | `i1_base_case`, `i1_solvency_preserved`, `i1_solvency_during_run`, `i1_solvency_reachable` (`System.lean:291`, `:297`, `:305`, `:347`) | `System_i1_*` (`:147`, `:151`, `:156`, `:161`), `transaction_keeps_the_invariants` (`:333`) | PROVED | Also while the payment runs |
| I-2 exact flow (`:48`) | `i2_exact_flow`, `i2_flow_by_function` (`System.lean:363`, `:377`) | `System_i2_*` (`:167`, `:173`), `transaction_keeps_the_invariants` (`:333`) | DEVIATION_DOCUMENTED | Not exact if a SELFDESTRUCT names WETH9 (INACCURACY-14, S-1). Equal changes instead of `-wad` if calls nest (INACCURACY-5). |
| I-3 no unauthorised debit (`:49`) | `i3_no_unauthorised_debit`, `i3_storage_confined` (`System.lean:409`, `:416`) | `System_i3_*` (`:178`, `:183`), `ledger_is_trace` (`:250`) | PROVED | `ledger_is_trace` gives the amounts (S-2) |
| I-4 allowance integrity (`:50`) | `i4_allowance_integrity`, `i4_allowance_by_function` (`System.lean:435`, `:461`) | `System_i4_*` (`:188`, `:193`), `ledger_is_trace` (`:250`) | PROVED | The same |
| I-5 reentrancy (`:51`) | `i5_debits_before_paying`, `i5_writes_nothing_after_paying`, `i5_solvent_with_any_callee` (`System.lean:498`, `:515`, `:537`) | `System_i5_*` (`:197`, `:201`, `:205`), `i5_premises_have_a_witness` (`:385`) | PROVED | For any callee, without using the 2,300-gas limit |
| I-6 no overflow (`:52`), proved and not assumed (`:57`) | `i6_no_overflow` (`System.lean:567`) | `System_i6_no_overflow` (`:209`) | PROVED | No theorem on a function assumes it |
| I-7 redeemability (`:53`) | `i7_redeemable`, `i7_plain_account_redeems`, `i7_no_lockout` (`System.lean:602`, `:610`, `:620`) | `System_i7_*` (`:215`, `:219`, `:225`), `i7_redeemable_actual` (`:260`), `i7_no_lockout_actual` (`:281`) | PROVED | The last two cover recipients that accept only if something is warm (INACCURACY-11) |
| A-1 arbitrary recipient, two witnesses (`:61`) | `NonVacuousWitnesses` (`System.lean:651`) | `System_NonVacuousWitnesses` (`:230`) | PROVED | One recipient accepts, one reverts |
| Selectors and events (`:76-95`) | `SEL_ALLOWANCE` to `TOPIC_WITHDRAWAL` (`Weth9.lean:75`, `:125`) | All of F-1 to F-7 | PROVED | Compared by script (section 5) |

A-2 (`:62`) is an assumption, not a requirement. It appears only in `Runnable` (section 4).

### `docs/THREAT_MODEL.md`

For T-1 to T-5, the notes name the bug that would make the first locked statement of the row false.

| Requirement | `Spec/` definition | `Summary.lean` theorem | Status | Notes |
|---|---|---|---|---|
| No WETH without ETH, no ETH without burning WETH (`:13`) | `i2_exact_flow`, first half (`System.lean:363`) | `System_i2_exact_flow` (`:167`) | PROVED | In every run, whatever SELFDESTRUCTs it has |
| A spender cannot exceed a finite allowance or touch another owner (`:14`) | `f5_transferFrom_rejects` (`Weth9.lean:574`), `i3_no_unauthorised_debit` (`System.lean:409`) | `Weth9_f5_transferFrom_rejects` (`:91`), `System_i3_no_unauthorised_debit` (`:178`), `ledger_is_trace` (`:250`) | PROVED | |
| Forced ETH only raises `B` (`:15`): SELFDESTRUCT, fees | `i2_exact_flow` (`System.lean:363`) | `System_i2_exact_flow` (`:167`), `ledger_is_trace` (`:250`), `transaction_is_one_run` (`:307`) | PROVED | It changes no balance |
| The same for block rewards (`:15`) | `ProtocolStep` (`System.lean:314`) | `System_i1_solvency_reachable` (`:161`) | DEVIATION_DOCUMENTED | Assumed for what happens between transactions (`FINDINGS.md:587`) |
| A-2 is the only environmental assumption (`:21`) | See section 4 | None | DEVIATION_DOCUMENTED | Keccak-256 is needed too (INACCURACY-9) |
| T-1 double withdrawal (`:27`) | `i5_debits_before_paying`, `i5_writes_nothing_after_paying`, `i5_solvent_with_any_callee` (`System.lean:498`, `:515`, `:537`) | `System_i5_*` (`:197`, `:201`, `:205`), `System_i1_solvency_during_run` (`:156`) | PROVED | The payment comes before the debit |
| T-2 unbacked minting (`:28`) | `f5_transferFrom_effect` (`Weth9.lean:565`), `i6_no_overflow` (`System.lean:567`) | `Weth9_f5_transferFrom_effect` (`:87`), `System_i6_no_overflow` (`:209`), `System_i2_exact_flow` (`:167`) | PROVED | A self-transfer credits a stale balance |
| T-3 unauthorised transfer (`:29`) | `f5_transferFrom_rejects` (`Weth9.lean:574`), `i3_no_unauthorised_debit` (`System.lean:409`) | `Weth9_f5_transferFrom_rejects` (`:91`), `System_i3_no_unauthorised_debit` (`:178`), `ledger_is_trace` (`:250`) | PROVED | The check is skipped, or it reads the wrong pair |
| T-4 ignored transfer failure (`:30`) | `f3_withdraw_effect`, `f3_withdraw_follows_payment` (`Weth9.lean:502`, `:528`) | `Weth9_f3_withdraw_effect` (`:65`), `Weth9_f3_withdraw_follows_payment` (`:74`) | PROVED | A failed payment is ignored. S-1 does not affect these two. |
| T-5 unlimited allowance (`:31`) | `f5_transferFrom_effect` (`Weth9.lean:565`), `i4_allowance_integrity` (`System.lean:435`) | `Weth9_f5_transferFrom_effect` (`:87`), `System_i4_allowance_integrity` (`:188`) | PROVED | 2^256-1 is reduced, or another value is not |
| T-6 storage collision (`:32`) | `addressArg` (`Weth9.lean:185`), `i3_storage_confined` (`System.lean:416`) | `System_i3_storage_confined` (`:183`) | DEVIATION_DOCUMENTED | Dirty address bits are proved to be harmless. Collisions of Keccak-256 are assumed away (INACCURACY-9). |
| T-7 withdrawal lockout (`:33`) | `i7_redeemable`, `i7_no_lockout` (`System.lean:602`, `:620`) | `System_i7_redeemable` (`:215`), `System_i7_no_lockout` (`:225`), `i7_redeemable_actual` (`:260`), `i7_no_lockout_actual` (`:281`) | PROVED | What the first assumes about WETH9 holds in every reachable state. So nobody can bring about one in which a holder that accepts the payment is locked out. |
| T-8 accidental value loss (`:34`) | `common_rejects_value` (`Weth9.lean:420`) | `Weth9_common_rejects_value` (`:43`) | PROVED | S-1 does not affect it |

## 3. Spec-Integrity Findings

There is no P0 and no P1.

### S-1 (P2, open): I-2 is not exact if a SELFDESTRUCT in the run names WETH9

**Where:** `ForcesEther` (`System.lean:355`), a premise of the equality in `i2_exact_flow` (`System.lean:363`) and of the `-wad` in `i2_flow_by_function` (`System.lean:377`). `transaction_keeps_the_invariants` has it too (`Summary.lean:352`).

`docs/SPEC.md:48` leaves out only ETH that is really forced in. The locked premise also excludes a run with a SELFDESTRUCT that fails, and any code that is called can try one. The theorem then says only that `B - S` does not fall.

I do not block on this, for four reasons:

- **It is not hidden.** The docs describe the gap and who can cause it (INACCURACY-14; `FINDINGS.md:34`, `:592`), and so do the comments in `Summary.lean:164-166` and `:170-172`.
- **It hides no bug.** What the equality adds is that no WETH is burned without payment and no ETH is accepted without credit. `f1_deposit_effect`, `f2_fallback_effect`, `f3_withdraw_effect` and `common_rejects_value` say this for every single call, without this premise.
- **The exact form is proved.** `exact_flow_of_every_run` (`rounds/round-09/evidence/ExactFlow.lean:472`) covers every run. I compiled it against the current sources.
- **The operator chose to leave it** (`rounds/round-10/audit.md`, operator note, point 6).

**Next step:** when `Spec/` is next changed, add the definition `Brings` (`rounds/round-09/evidence/ExactFlow.lean:26`) and export that theorem.

### S-2 (P2): parts of the intent rest on theorems that are not locked

**Where:** `Spec/obligations.json`, and six theorems in `Summary.lean` (`:250`, `:260`, `:281`, `:307`, `:333`, `:385`).

The 39 locked obligations alone leave three things open. Theorems that are exported but not locked close them:

1. **Runs in which an entitled call takes effect.** A stranger can cause one: a contract that gives flash loans sends a `transfer`, which takes effect, and gets the WETH back. For this contract, the locked I-3 is then true however much it lost, and `i7_no_lockout` does not apply. `ledger_is_trace` closes this with the exact amounts.
2. **I-7 for recipients that accept only if something is warm.** `i7_redeemable_actual` and `i7_no_lockout_actual` close this.
3. **Whole transactions**, for I-2 to I-4, I-6 and I-7, and for I-1 while a payment runs. `transaction_is_one_run` and `transaction_keeps_the_invariants` close this.

The sixth theorem, `i5_premises_have_a_witness`, shows that the premises of `i5_solvent_with_any_callee` can hold.

I read all six statements, and each says what the docs claim. For the first point, I also proved two consequences (see the appendix). In every run, a balance falls by at most what entitled calls asked for. After every run, a holder that accepts the payment can withdraw all that it then has.

So nothing is missing today. But according to the gate report, only the 39 obligations are compared with a locked statement (`rounds/round-11/gate-report.md:12`). A later round could weaken one of these six theorems and still pass.

**Next step:** when `Spec/` is next changed, lock these six statements as well. Until then, one sentence is missing after "But the call counts only if it takes effect (INACCURACY-13)." in `FINDINGS.md:554`: "A stranger can also cause one that takes effect, for example with a flash loan; `System_i7_redeemable` then still covers all that the holder has left."

### S-3 (P2): no exported theorem says that the list `calls` is the only one

**Where:** `i3_no_unauthorised_debit` (`System.lean:409`), `i4_allowance_integrity` (`System.lean:435`), `i7_no_lockout` (`System.lean:620`).

All three say that there is a list `calls` of the calls that take effect. If a run could have several such lists, a theorem might speak only of a convenient one. It cannot: I proved that each run has exactly one, as the review of round 10 and the audit of this round did before me. But neither the exported theorems nor the docs say so.

**Next step:** as in P2-4 of the audit, move `list_unique` (`rounds/round-10/spec-review.md:1395`) into `Proofs/Exec/Effective.lean` and export it.

### S-4 (P2): for whole transactions, the premises were only tested together

**Where:** the case `transaction` of `Reachable` (`System.lean:330`), and `transaction_is_one_run` and `transaction_keeps_the_invariants` (`Summary.lean:307`, `:333`).

That all premises can hold at once was shown by running two signed transactions on EthLib (`FINDINGS.md:604`). I repeated that run and got the documented output, so I do not consider these theorems vacuous. But it is a test, and no gate repeats it. The assumptions about external contracts do have proved witnesses (`Summary.lean:230`, `:385`).

**Next step:** optional, as in P2-5 of the audit: prove in Lean that one concrete transaction meets the premises.

### S-5 (P2): a comment in the locked spec still calls it blind

**Where:** `System.lean:8`, "blind to the bytecode".

This has not been true since the first amendment. `FINDINGS.md:7` and `docs/SPEC_AMENDMENTS.md:9` say so, but the list of inexact comments in `docs/SPEC_DEVIATIONS.md:70-80` leaves this one out.

I compared all versions of the two locked files that are kept in `rounds/`. `Weth9.lean` has never changed. In `System.lean`, the three amendments changed only what `docs/SPEC_AMENDMENTS.md` names. The first excludes only creations that EthLib never builds, and the other two make statements stronger. So none of them bends the spec towards the bytecode.

**Next step:** add this comment to the list in `docs/SPEC_DEVIATIONS.md`.

## 4. Every hypothesis

| Hypothesis | Used in | Judgement |
|---|---|---|
| `CallsWeth`, `Deployed` (`Weth9.lean:340`, `:321`) | F-1 to F-7, I-5 | Fine. They say what the theorems are about: ordinary calls to WETH9 with the pinned code, from any caller, with any calldata, value and gas. |
| The call succeeds: `OnSuccess` (`Weth9.lean:370`) | Effects of F-1 to F-7 | Fine. Other theorems say when a call succeeds and when it reverts. |
| Enough gas, a funded sender, A-2: `Runnable` (`Weth9.lean:359`) | Theorems that promise success or a revert | Fine. I-7 and A-2 ask for it. The gas is at most 8,388,608, half of what a transaction may use. |
| No STATICCALL | Theorems that promise success, except for getters | Unavoidable: a STATICCALL forbids every write (INACCURACY-1) |
| `msg.value = 0` | Functions that are not payable | Fine. `common_rejects_value` covers the other case. |
| `HasCodes` | Theorems on whether a withdrawal succeeds, and `gas_bound` | Boundary of the model: the state knows the code of every account (`FINDINGS.md:588`) |
| `SlotsApart` (`System.lean:104`), and two different slots in `f5_transferFrom_effect` | I-1 to I-7, self-transfers | Unavoidable, rests on Keccak-256 (INACCURACY-9, `FINDINGS.md:580`) |
| `NoCollision` (`System.lean:197`), `TransactionApart` (`System.lean:336`) | Runs, transactions | Unavoidable, rests on Keccak-256 (`FINDINGS.md:582`) |
| `users` names every account that takes part (`System.lean:195`) | Runs, transactions | No restriction, since every run has such a list (`FINDINGS.md:583`) |
| WETH9 is deployed and solvent at the start | Runs, I-7 | Proved for every reachable state (`Summary.lean:161`) |
| `FromOutside` (`System.lean:167`) | Runs | Excludes only messages that WETH9 would have to send, or that the EVM never builds. `transaction_is_one_run` derives it for every transaction that a block may include. |
| `ProtocolStep` (`System.lean:314`) | `i1_solvency_reachable` | Documented assumption about what happens between transactions (`FINDINGS.md:587`) |
| `KeepsSolvency` (`System.lean:525`) | `i5_solvent_with_any_callee` | Fine. It has a proved witness (`Summary.lean:385`), and I-1 does not need it. |
| `AcceptsPayment` (`System.lean:589`) | `i7_redeemable`, `i7_no_lockout` | Stricter than I-7. The two `_actual` theorems do without it (INACCURACY-11, S-2). |
| No other call enters WETH9 (`System.lean:384`) | `-wad` in `i2_flow_by_function` | Only the recipient, or code that it calls, can make it false. `i2_exact_flow` covers these withdrawals (INACCURACY-5). |
| No SELFDESTRUCT names WETH9: `ForcesEther` (`System.lean:355`) | Exact half of I-2 | **An attacker can make it false.** Documented and avoidable (S-1). |
| No entitled debit of the holder takes effect: `MayDebit` (`System.lean:399`) | `i7_no_lockout`, `i7_no_lockout_actual` | **A stranger can make it false with a flash loan.** Nothing is lost (S-2). |
| No `approve` by the owner takes effect, and for the last clause no `transferFrom` by the spender: `Approves`, `Spends` (`System.lean:422`, `:426`) | `i4_allowance_integrity` | **A stranger can make it false** if the owner or the spender is a contract that does this on request. `ledger_is_trace` gives the exact allowance (S-2). |
| WETH9 is not the fee recipient (`Summary.lean:352`) | Exact half of I-2 for transactions | Documented (`FINDINGS.md:592`). Only the block producer can make it false. |
| EthLib's run gives a result | All theorems about what a call or transaction does | Documented (`FINDINGS.md:598`) |

## 5. What I checked

All builds and tests ran on copies in `/tmp`.

| Check | Result |
|---|---|
| The ten gates | All PASS in `gate-report.md`, including `spec_lock` and `spec_proof_separation`. I repeated each check with my own commands, with the same result. |
| `Summary.lean` against `Spec/` | 39 of 39 exported obligations are exactly the locked statements. None of the 48 statements uses a definition from `Proofs/`. |
| `obligations.json` | Each predicate says what its requirement says, except that I-2 is weaker (S-1). `excluded` is empty. |
| Selectors, event topics, code size and hash | `docs/SPEC.md`, `Spec/` and my own Keccak-256 agree |
| The ledger model in `Weth9.lean` | I wrote a second model from the text of `docs/SPEC.md` and compared the two on 6,000 random calls. Among them are dirty address bits, cut-off calldata, self-transfers and amounts at the limits. There was no difference, and the test noticed 12 of 12 planted faults. |
| `rounds/round-11/evidence/run.sh` | Exit 0 |
| Other forks | `lake build --wfail` passes for BPO2, Pectra and Dencun, and fails for Glamsterdam, as INACCURACY-10 says |
| Constants taken from the bytecode | Only the 82,278 gas of `gas_bound` (`Summary.lean:402`), which is not an obligation and weakens no requirement |

The SHA-256 of all 69 workspace files, the 393 build files and the 2,621 files that were in `rounds/` is the same as before my review. This report is the only new file.

**Not checked:** anything on chain, the auditor's own EVM, the gas tables in `FINDINGS.md`, and the gate script itself. I did not read every proof by hand and rely on Lean's kernel for them. The scripts for my tests are not part of this report.

## Appendix: no protection is lost when an entitled call takes effect

For S-2. The two theorems at the end follow from exported theorems and two lemmas in `Weth9Verify/Proofs/Exec/` (`Effective.enters` and `hasCodes_of_endsIn`). To check them, save the code as `ExactDebit.lean` and run `lake env lean ExactDebit.lean` in a built copy of the workspace. Lean uses only the three allowed axioms, and it rejects four wrong versions that I tried, for example one that leaves out `transferFrom`.

```lean
import Weth9Verify.Summary

/-! Written for the round-11 spec review. A stranger can make a contract start a debit that takes effect, such as a
flash loan. For such a run, the locked I-3 and `i7_no_lockout` alone say little about that contract. The two theorems
at the end close the case: a balance falls by at most what entitled calls asked for, and after every run a holder that
accepts the payment can withdraw all that it has. -/

set_option autoImplicit false

open EthLib.Base (Address U256)
open EthLib.Execution.Evm
open EthLib.Execution.Transactions (HasCodes)
open Weth9Verify.Evm Weth9Verify.Spec.Weth9 Weth9Verify.Spec.System

namespace Review11

/-- What the call asks to take from the balance of `owner`, in wei. -/
def asked (owner : Address) (evm : Frame) : Nat :=
  match decode evm.message.calldata with
  | .withdraw wad | .transfer _ wad => if evm.message.caller = owner then wad.toNat else 0
  | .transferFrom src _ wad => if src = owner then wad.toNat else 0
  | _ => 0

variable {users : List Address} {owner : Address}

theorem apart_balance (apart : SlotsApart users) {a b : Address} (ha : a ∈ users) (hb : b ∈ users) (ne : a ≠ b) :
    balanceSlot a ≠ balanceSlot b := fun same =>
  ne (by simpa using apart.distinct (.balance a) (.balance b) ha hb same)

theorem apart_allowance (apart : SlotsApart users) {a o s : Address} (ha : a ∈ users) (ho : o ∈ users) (hs : s ∈ users) :
    balanceSlot a ≠ allowanceSlot o s := fun same =>
  nomatch apart.distinct (.balance a) (.allowance o s) ha ⟨ho, hs⟩ same

/-- A credit that does not wrap lowers no slot. -/
theorem le_credit {store : Store} {dst : Address} {wad slot : U256}
    (fits : (store (balanceSlot dst)).toNat + wad.toNat < 2 ^ 256) :
    (store slot).toNat ≤ (credit dst wad store slot).toNat := by
  unfold credit Store.set
  split
  · next h => subst h; rw [BitVec.toNat_add, Nat.mod_eq_of_lt fits]; omega
  · exact Nat.le_refl _

/-- A covered debit of `src` lowers the balance of `owner` by `wad` if that is the same account, and else not at all. -/
theorem le_debit (apart : SlotsApart users) {store : Store} {src : Address} {wad : U256} (mem : owner ∈ users)
    (known : src ∈ users) (covered : wad ≤ store (balanceSlot src)) : (store (balanceSlot owner)).toNat ≤
      (debit src wad store (balanceSlot owner)).toNat + if src = owner then wad.toNat else 0 := by
  unfold debit Store.set
  by_cases same : src = owner
  · subst same
    have : wad.toNat ≤ (store (balanceSlot src)).toNat := covered
    simp only [ite_true, BitVec.toNat_sub_of_le covered]; omega
  · simp [apart_balance apart mem known (Ne.symm same), same]

theorem spend_keeps (apart : SlotsApart users) {store : Store} {caller src : Address} {wad : U256} {a : Address}
    (mem : a ∈ users) (hs : src ∈ users) (hc : caller ∈ users) :
    spendAllowance caller src wad store (balanceSlot a) = store (balanceSlot a) := by
  unfold spendAllowance Store.set
  split
  · simp [apart_allowance apart mem hs hc]
  · rfl

theorem chain_debits (apart : SlotsApart users) (mem : owner ∈ users) : ∀ (calls : List Frame) (before after : Store),
    Chain calls before after → (∀ evm ∈ calls, Involves users evm.message ∧ AddsWithoutWrap evm) →
      (before (balanceSlot owner)).toNat ≤ (after (balanceSlot owner)).toNat + (calls.map (asked owner)).sum ∧
      ∀ evm ∈ calls, asked owner evm ≠ 0 → MayDebit owner evm := by
  intro calls
  induction calls with
  | nil => intro before after chain _; cases chain; simp
  | cons evm rest ih =>
    intro before after ⟨store, next, tail, does⟩ known
    obtain ⟨⟨caller, others⟩, adds⟩ := known evm List.mem_cons_self
    obtain ⟨total, entitled⟩ := ih next after tail fun e he => known e (List.mem_cons_of_mem _ he)
    suffices one : (before (balanceSlot owner)).toNat ≤ (next (balanceSlot owner)).toNat + asked owner evm ∧
        (asked owner evm ≠ 0 → MayDebit owner evm) by
      refine ⟨by rw [List.map_cons, List.sum_cons]; omega, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact one.2
      · exact entitled e he
    obtain ⟨deposits, froms, transfers⟩ := adds
    unfold asked MayDebit
    rw [store] at deposits froms transfers
    cases action : decode evm.message.calldata with
    | deposit =>
      rw [action] at does; simp only at does; subst does
      exact ⟨le_credit (deposits action), by simp⟩
    | withdraw wad =>
      rw [action] at does; obtain ⟨-, covered, rfl⟩ := does
      exact ⟨le_debit apart mem caller covered, fun h => .inl (by
        by_cases c : evm.message.caller = owner
        · exact ⟨c, .inl ⟨wad, by rintro rfl; simp at h, rfl⟩⟩
        · simp [c] at h)⟩
    | approve guy wad =>
      rw [action] at does others; obtain ⟨-, rfl⟩ := does
      have : balanceSlot owner ≠ allowanceSlot evm.message.caller guy :=
        apart_allowance apart mem caller (others guy (by simp [affected]))
      exact ⟨by simp [setAllowance, Store.set, this], by simp⟩
    | transferFrom src dst wad =>
      rw [action] at does others; obtain ⟨-, free, rfl⟩ := does
      have hs : src ∈ users := others src (by simp [affected])
      have fits := froms src dst wad action free
      simp only [TransferBlocked, not_or, not_and, BitVec.not_lt] at free
      have covered : wad ≤ spendAllowance evm.message.caller src wad before (balanceSlot src) := by
        rw [spend_keeps apart hs hs caller]; exact free.1
      have down := le_debit apart mem hs covered
      rw [spend_keeps apart mem hs caller] at down
      have up := le_credit (slot := balanceSlot owner) fits
      refine ⟨by unfold transferEffect; simp only; omega, fun h => .inr ?_⟩
      by_cases c : src = owner
      · subst c
        refine ⟨dst, wad, by rintro rfl; simp at h, rfl, ?_⟩
        by_cases self : src = evm.message.caller
        · exact .inl self.symm
        · unfold allowance; rw [store]
          by_cases unlimited : before (allowanceSlot src evm.message.caller) = UNLIMITED
          · exact .inr (.inl unlimited)
          · exact .inr (.inr (free.2 self unlimited))
      · simp [c] at h
    | transfer dst wad =>
      rw [action] at does; obtain ⟨-, covered, rfl⟩ := does
      have down := le_debit apart mem caller covered
      have up := le_credit (slot := balanceSlot owner) (transfers dst wad action covered)
      refine ⟨by simp only; omega, fun h => .inl ?_⟩
      by_cases c : evm.message.caller = owner
      · exact ⟨c, .inr ⟨dst, wad, by rintro rfl; simp at h, rfl⟩⟩
      · simp [c] at h
    | _ => rw [action] at does; obtain ⟨-, rfl⟩ := does; simp

/-- I-3 with amounts, for every admissible run: the balance of `owner` falls by at most what the calls that take effect
asked to take from it, and each of those was entitled to. -/
theorem balance_falls_only_by_entitled_amounts {run : Launch} {ended : Frame} (adm : Admissible users run)
    (ends : run.EndsIn ended) (mem : owner ∈ users) : ∃ calls, Effective run.start ended calls ∧
      (balanceOf run.before owner).toNat ≤ (balanceOf ended.state owner).toNat + (calls.map (asked owner)).sum ∧
      ∀ evm ∈ calls, asked owner evm ≠ 0 → MayDebit owner evm := by
  obtain ⟨calls, list, chain⟩ := Weth9Verify.Summary.ledger_is_trace adm ends
  exact ⟨calls, list, chain_debits adm.2.2.2.1 mem calls _ _ chain fun evm he =>
    have enters : run.EntersWeth evm := list.enters evm he
    ⟨adm.2.2.2.2.users evm enters.1 enters.2.1, Weth9Verify.Summary.System_i6_no_overflow users run evm adm enters⟩⟩

/-- I-7 without the premise that no debit of the holder takes effect: after every admissible run, a holder that
accepts the payment can withdraw any part of what it then has. -/
theorem redeemable_after_every_run : ∃ minGas, minGas ≤ AFFORDABLE_GAS ∧
    ∀ users run ended owner wad, Admissible users run → run.EndsIn ended → HasCodes run.before →
      owner ∈ users → wad ≤ balanceOf ended.state owner →
      CanRedeem minGas owner wad ended.state (AcceptsPayment wad ended.state) := by
  obtain ⟨gas, small, all⟩ := Weth9Verify.Summary.System_i7_redeemable
  refine ⟨gas, small, fun users run ended owner wad adm ends codes mem covered => ?_⟩
  obtain ⟨deployed, solvent⟩ := Weth9Verify.Summary.System_i1_solvency_preserved users run ended adm ends
  exact all users ended.state owner wad adm.2.2.2.1 deployed (Weth9Verify.Proofs.Exec.hasCodes_of_endsIn ends codes)
    solvent mem covered

end Review11

#print axioms Review11.balance_falls_only_by_entitled_amounts
#print axioms Review11.redeemable_after_every_run
```

SPEC_VERDICT: ALIGNED
