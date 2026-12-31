# Spec Deviations: `weth9`

A deviation is a locked obligation of `Weth9Verify/Spec/obligations.json` that cannot be proved as it is written.

**There is no open deviation.** All 39 obligations are proved with exactly their locked statements, as `Weth9Verify.Summary.Weth9_<name>` and `Weth9Verify.Summary.System_<name>`.

One deviation was open in round 01. It is closed, and this file keeps its history. Two later amendments of the spec closed no deviation: all obligations were proved before them and after them. The one after round 06 made two obligations stronger (`INACCURACY-12` in `docs/FINDINGS.md`), and the one after round 10 made three stronger (`INACCURACY-13`).

---

## `[SPEC-DEVIATION-1]` — closed: an impossible creation (INACCURACY-8)

| Field | Value |
|---|---|
| **Obligations** | `Weth9Verify.Spec.System.i1_solvency_preserved`, `Weth9Verify.Spec.System.i1_solvency_reachable` |
| **Requirement** | I-1, solvency `S <= B`: the step, and every reachable state |
| **Status** | Closed in round 02 by an amendment of the spec, approved by the operator (`docs/SPEC_AMENDMENTS.md`) |
| **Cause** | `FromOutside` in `Weth9Verify/Spec/System.lean` admitted a message that the EVM never sends |
| **Bytecode affected?** | No |

### What was wrong

`FromOutside` did not restrict creations. So it admitted this message:

```
target      = none         -- a creation
codeAddress = some 0x…04   -- but the identity precompile runs as its code
calldata    = other        -- any bytes
```

The precompile returns `other`, and the creation deposits it as code. EthLib stores code by its Keccak-256 hash. If `other` has the hash of WETH9's code, it replaces WETH9's code in that table, and `SystemDeployed` is false at the end. The assumption `NoCollision` did not help, because no frame runs.

Both obligations were therefore **almost certainly false**, and not provable. If Keccak-256 behaves like a random function, about 2^196,352 valid codes have the hash of WETH9's code. The obligations could be refuted in principle, but no such code can feasibly be found.

*Correction:* round 01 called the obligations "logically independent" and "neither provable nor refutable". That was wrong, as the Auditor pointed out (A-2).

### How it was closed

The operator added one field to `FromOutside` and locked the spec again:

```lean
/-- A creation names no account whose code runs. -/
creation : msg.target = none → msg.codeAddress = none
```

- **It excludes no message that the EVM can send.** In EthLib, `CREATE` and `CREATE2` set `codeAddress := none` (`Evm/Call/Create.lean`), and so does a creation transaction (`Transactions/Process.lean`). System calls always have a target. The proofs use EthLib's own theorems on this: `step_eq_child_codeAddress` and `codeAddress_transactionMessage`.
- **The spec is no longer purely blind.** The change was made after the bytecode had been analysed.

### What became of the evidence

| Round 01 export | Now |
|---|---|
| `i1_solvency_preserved_of_named`, `i1_solvency_attainable` (both obligations, for every message that the EVM can send) | Replaced by the obligations themselves, `System_i1_solvency_preserved` and `System_i1_solvency_reachable` |
| `not_i1_solvency_preserved`, `not_i1_solvency_reachable` (both refuted, *if* a colliding code is given) | Removed, because they hold only for the old spec. The source is kept in `rounds/mapper-prototypes/Weth9Verify/Proofs/Exec/CreationGap.lean`. |

---

## Not deviations

The obligations rest on assumptions that are part of their locked statements, such as `SlotsApart` and `NoCollision`. They block nothing. `docs/FINDINGS.md` lists them in section 6.

Five entries in `docs/FINDINGS.md` concern the scope of obligations that are proved as locked:

- `INACCURACY-9`: the obligations on solvency bound the balances of the accounts that take part, not of all addresses.
- `INACCURACY-10`: every obligation about a call speaks only of the rules of Fusaka, a fork that mainnet left on 9 December 2025.
- `INACCURACY-11`: `i7_redeemable` and `i7_no_lockout` cover only recipients that accept the payment whichever accounts and slots are warm. `Weth9Verify.Summary.i7_redeemable_actual` and `Weth9Verify.Summary.i7_no_lockout_actual` cover every recipient.
- `INACCURACY-14`: for a whole run, `i2_exact_flow` is exact only if no SELFDESTRUCT in it has WETH9 as its beneficiary, and even one that fails counts. The `-wad` of `i2_flow_by_function` has the same premise.
- `INACCURACY-15`: only `i1_solvency_reachable` covers whole transactions. The other obligations about execution are about one message with all its nested calls, or about one call to WETH9. `Weth9Verify.Summary.transaction_is_one_run` and `Weth9Verify.Summary.transaction_keeps_the_invariants` cover whole transactions for I-1 to I-4, I-6 and I-7.

Some comments in the locked specs are too strong or leave something out. The locked statements do not claim this, and they are correct:

- `Spec/System.lean`, lines 20 and 21, say that `SlotsApart` fails only through a collision or a preimage of 0, 1 or 2. A preimage of 3 is enough too: if `keccak(o ‖ 4)` were 3, `allowance[o][s]` and `balanceOf[s]` would share a slot for every `s` (proved in `rounds/round-07/evidence/Audit06.lean`), so `o` could set any balance with `approve`. Every theorem that needs it assumes `SlotsApart` itself, so none is affected.
- `Spec/System.lean`, lines 22 and 23, 120 and 121, and 345, say that the sum over `users` is the sum over all addresses. That also needs the second sentence of A-3 (`INACCURACY-9`).
- `Spec/System.lean`, line 77, says that no balance and no allowance exists after the deployment. But slots 0 to 2 then hold the metadata, so a balance or an allowance with one of these slots would not be zero. Nobody knows such a key.
- `Spec/System.lean`, line 202, says that the premise `Solvent` is no restriction. That is so for states that are reachable under the rules of Fusaka. The live contract is older, so there it has to be checked on chain (`INACCURACY-10`).
- `Spec/System.lean`, lines 353, 359, 360 and 374, speak of ether that is forced in. The definition of `ForcesEther` only says that a SELFDESTRUCT with WETH9 as its beneficiary is about to run. It can still fail, be rolled back, or have no ether to send (`INACCURACY-14`).
- `Spec/System.lean`, lines 359, 414, 415 and 432 to 434, say that a run never lowers `B - S`, writes only certain slots, never raises an allowance, and never changes some allowances at all. The statements compare the state after the run with the state before it. In between, values can move and come back. During a withdrawal, for example, `B - S` rises by `wad` when the balance is debited, and falls by `wad` when the ETH is paid.
- `Spec/System.lean`, lines 394 to 398, describe `MayDebit` without saying that a call for zero wei does not count. The definition below them does say it, since the second amendment.
- `Spec/System.lean`, line 636, says that the two witnesses meet the hypotheses of all theorems. They meet those that `WithdrawalRun` lists. The second recipient rejects the payment on purpose. In the first run, the withdrawal takes effect, so it does not meet the premise of `i7_no_lockout` that no call that may debit the holder does.
- `Spec/Weth9.lean`, line 30, says that F-1 to F-7 need no assumption about collisions. One clause of `f5_transferFrom_effect`, about a transfer to oneself, does. It states that assumption itself.
