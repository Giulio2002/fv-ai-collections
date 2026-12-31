# Changes to the locked spec

## 1. 2026-12-30, after round 1: `FromOutside` gets one field

**What:** `creation : msg.target = none → msg.codeAddress = none` in `Spec/System.lean`. Approved by the operator. Nothing else in `Spec/` changed, including `obligations.json`.

**Why:** the first version admitted a contract creation that names an account whose code runs. The EVM never builds such a message: EthLib sets `codeAddress := none` for every creation. For that impossible message, `i1_solvency_preserved` and `i1_solvency_reachable` could not be proved. The Mapper found this, and the Auditor of round 1 confirmed it independently and returned `SPEC_MISMATCH`.

**Effect on the claims:** none for any message the EVM can send. The change was made after the bytecode had been analysed, so the spec is no longer purely blind. Reports must say so.

## 2. 2026-12-30, after round 6: `MayDebit` counts only amounts above zero

**What:** `wad ≠ 0` in the three cases of `MayDebit` in `Spec/System.lean`. Approved by the operator. Nothing else in `Spec/` changed, including `obligations.json`.

**Why:** the final spec review of round 6 returned `SPEC_DEFECT`. `transferFrom(holder, x, 0)` needs no approval and moves nothing, but the spec counted it as a call that may debit the holder. So any stranger could make `i3_no_unauthorised_debit` trivially true and `i7_no_lockout` inapplicable for a whole run. `docs/SPEC.md:53` says that no other account can prevent a withdrawal.

**Effect on the claims:** both guarantees are stronger than before. No other guarantee changed. All 39 were proved again after the change, with one proof file (`Proofs/Exec/Flow.lean`) adapted. This change, too, was made after the bytecode had been analysed.

## 3. 2026-12-31, after round 10: I-3, I-4 and I-7 for a run count only calls that take effect

**What:** two new definitions in `Spec/System.lean`, `Effective` and `Chain`. `i3_no_unauthorised_debit`, `i4_allowance_integrity` and `i7_no_lockout` now speak of the calls to WETH9 that succeed and are not rolled back, instead of every call that starts. Approved by the operator. Nothing else in `Spec/` changed, including `obligations.json`.

**Why:** the final spec review of round 10 returned `SPEC_DEFECT` (S-1). A stranger can make a contract that holds WETH, or that a holder has approved, start a call that is then rolled back. Nothing changes in WETH9, but such a call switched the three statements off for that run.

**Effect on the claims:** all three guarantees are stronger than before; Lean proves that each implies its old form. No other guarantee changed. All 39 were proved again after the change, with the new proof file `Proofs/Exec/Effective.lean`. `ledger_is_trace` is now exact. This change, too, was made after the bytecode had been analysed.
