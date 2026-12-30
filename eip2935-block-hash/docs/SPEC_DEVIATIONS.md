# Spec Deviations: `eip2935-block-hash`

All 17 locked obligations are proved exactly as written. None was weakened, refuted or left out.

This file lists the places where the documents, the locked Lean specs and the bytecode do not say quite the same thing.

**Fork.** Every claim about a run is for `fusaka`, the fork that the harness sets (`TARGET_FORK` in `Evm/Contract.lean`). Mainnet has left that fork. In EthLib's mainnet schedule (`EthLib/Base/ChainConfig/Networks.lean:82-86`), it ran from 2025-12-03 to 2025-12-09. BPO1 followed, and BPO2 has been active since 2026-01-07. So no theorem covers a read on mainnet today (2026-12-30).

- **Why this hides no problem.** EthLib treats BPO1 to BPO5 as separate forks, but they change only blob parameters, which this contract does not use. The workspace was copied and only the fork constant was changed, in round 2 and again with the final Lean files of round 3. All 40 theorems of `Summary.lean` check that way for Pectra, where the calls began, and for BPO1 to BPO5. They use no axioms beyond the three allowed ones. The harness did not check those copies. Separately, the round 1 audit (`../rounds/round-01/audit.md`, Appendix B) proves F-1 and F-2 for the same forks.
- **Histories.** In the nine theorems with a `History` premise (section 3), every block of the history is a `fusaka` block too. `correct_answers_on_chain` asks this only of the block with the read. The blocks before it may be of any fork from Pectra up to, but not including, Glamsterdam.
- **Blocks before Pectra.** `[INACCURACY-2]` is also about mainnet blocks from before the first call. In EthLib's schedule, the fork just before Pectra was Dencun. A copy of the workspace set to Dencun builds as well, so `read_of_unsubmitted` holds there too. `correct_answers_on_chain` says nothing on Dencun, because it assumes Pectra or later.
- **What is left to do.** The Prover must not change the fork. Whoever runs the harness should consider moving it to BPO2.
- **What comes next.** The same schedule has Glamsterdam on 2027-01-26. It changes the price of `SSTORE`, and the proofs about submissions do not build for it as they stand.

## 1. Where the documents are wrong

| Document | It says | What is true | Finding |
|---|---|---|---|
| `docs/SPEC.md:32` (I-3) | A read in range never returns the hash of block `n - 8191` or `n + 8191` | It can, for a block whose hash was never submitted. The claim needs `n >= m`, and two hashes that differ | `[INACCURACY-1]` |
| `docs/THREAT_MODEL.md:39` (Q-1) | Zero answers affected only the first 8,191 blocks after activation | They affected every block from the contract's deployment up to 8,189 blocks after the first block that made the call | `[INACCURACY-2]` |
| `docs/SPEC.md:41` (A-1) | No user transaction can have the caller `SYSTEM_ADDRESS`, because no key for it is known | That is half of the reason. Code at that address could also make the call, so A-1 needs that no code runs there | `[INACCURACY-3]` |

## 2. Cases that the documents leave out

| Case | What the bytecode does | Finding or theorem |
|---|---|---|
| A start-of-block call is missed | A read of the missing block returns the old content of its slot. So freshness depends on A-1 as well as on the window check (`docs/SPEC.md:21`) | `[WEIRD-1]` |
| Block 0 | The upper bound wraps, and reads accept 8,192 inputs. A-2 excludes this | `[WEIRD-3]` |
| Too little gas | The call fails with no data and changes no storage | `[WEIRD-4]` |
| The code runs at another account | It uses that account's storage | `[WEIRD-5]` |
| A slot is read without calling the contract | The window check is skipped | `[WEIRD-6]` |
| F-1 in a static frame | The call fails, uses all its gas and changes no storage | `[CHECK-3]`, `static_submit_fails` |

## 3. Conditions that the Lean theorems add

`Summary.lean` has 17 locked obligations and 22 extra theorems. The names below are theorems there, without the `<Mod>_` prefix.

| Condition | Needed for | Does it hold on mainnet? |
|---|---|---|
| `NUMBER` and the calldata size are below `2^256`, and so is the gas where a claim says that a call succeeds or reverts | Almost every obligation. EthLib does not bound these in its types | Yes |
| At least 21,000 gas (`READ_GAS`) | The claims that a read succeeds or reverts cleanly. The documents give no figure, so the specifier chose this one | The caller decides. The exact need is at most 2,225 (`[WEIRD-4]`) |
| At least 30,000,000 gas, and a frame that is not static | The claim that a submission succeeds | Yes, the protocol's call meets both |
| `n >= m`, and two hashes that differ | I-3 | Yes, once 8,191 blocks have made the call, barring a hash collision |
| A-1 at every call depth: no call to the contract inside a user transaction comes from `SYSTEM_ADDRESS`. `correct_answers_on_chain` also asks this of the block's other system calls (beacon roots, withdrawal requests, consolidation requests), but it allows static calls | `i1_transactions_cannot_write`, `contract_unchanged_during_transaction`, `calls_in_transaction_are_reads`, `correct_answers_on_chain`, and the nine theorems with a `History` premise (two rows down) | Assumed, as in `docs/SPEC.md:41`. `no_system_caller` proves it for every transaction that `SYSTEM_ADDRESS` does not send and in which no code runs at that address. For the other system calls, the round 1 audit proves it if no code runs at that address (Appendix A, not exported) |
| No Keccak-256 collision with the pinned code: no frame of the transaction outputs, and no authorization sets, other bytes with its hash. For `correct_answers_on_chain`, this includes the frames of the block's system calls | The same theorems | Assumed. A counterexample would be a hash collision |
| Protocol steps other than the start-of-block call leave the contract alone (`History.elsewhere`) | Every theorem with a `History` premise: `i2_ring_buffer`, `i2_correct_answer`, `i2_window_available`, `i3_no_stale_answer`, `correct_answers_in_transaction`, `fresh_contract_answers`, `missed_call`, `read_of_unsubmitted`, `slot_holds_newest` | Assumed. `correct_answers_on_chain` needs only the two conditions above on the block's other system calls. Withdrawals need no assumption |
| A read starts from the storage that the block left (`ReadInBlock`) | `i2_correct_answer`, `i2_window_available`, `i3_no_stale_answer`, `fresh_contract_answers`, `missed_call`, `read_of_unsubmitted` | Yes. `calls_in_transaction_are_reads` proves it for every call inside a user transaction |
| The message has zero value and takes its code from the contract's own address, and no simulation moved a precompile (`ExternalRead`) | `f2_external_read` | Yes for every `STATICCALL` to the contract. For a call with value, the other F-2 obligations cover the run of the code, but not the transfer |

## 4. Premises of the other extra theorems

The `[CHECK]` cards in `docs/FINDINGS.md` give the premises of the 17 locked obligations and of 11 extra theorems. These are the other 11. "History" and "read in a block" are defined there, in section 5.

| Theorem | Premises |
|---|---|
| `i3_as_written_is_false` | None. It is a refutation with a concrete witness |
| `fill_length` | `m >= 1`, and a block `b` with `1 <= b < 2^256`, before or after the first call. It is about block numbers only, not about a run |
| `fresh_contract_answers` | A history that starts with empty storage, a read in its last block, any gas |
| `read_of_unsubmitted` | A history from block `m`, a read in its last block, `n` in range but below `m`, at least 21,000 gas. For a block before the first call, `m` is that block itself, and the history has no submission |
| `missed_call` | A history up to block `q >= m + 8191`, and a second one that starts in block `q + 1` from the storage the first one left. A read of block `q` in the last block, with `q` in range, at least 21,000 gas |
| `slot_holds_newest` | A history from block `m` up to block `b`, and `m <= n < b` |
| `block0_accepts` | Contract frame, `NUMBER = 0`, caller is not `SYSTEM_ADDRESS`, 32 bytes of calldata, at least 2,225 gas |
| `block0_submits` | Contract frame, `NUMBER = 0`, caller is `SYSTEM_ADDRESS`, any gas |
| `delegated_read` | The pinned code runs at any account, `1 <= NUMBER < 2^256`, calldata below `2^256` bytes, caller is not `SYSTEM_ADDRESS`, `n` in range, at least 21,000 gas |
| `delegated_read_only` | The pinned code runs at any account, `NUMBER < 2^256`, caller is not `SYSTEM_ADDRESS`, any gas |
| `run_keeps_accounts` | The pinned code runs at any account that exists, `NUMBER < 2^256`, any caller, any gas |
