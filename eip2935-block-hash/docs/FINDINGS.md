# Bytecode Audit & Verification Findings: `eip2935-block-hash`

> **Verdict / Current Phase**: `PROVER ROUND 3: no [BUG] found, all 17 locked obligations proved` | **Contracts**: `1` | **Fork**: `fusaka` | **Package**: `Eip2935BlockHashVerify`
>
> All findings below are derived strictly from the pinned EVM runtime bytecodes (`data/*.runtime.hex`, `docs/disasm/*.disasm.txt`), treating bytecode — never docs or Solidity source — as ground truth.

---

## 1. Executive Summary

- **No security bug found.** The bytecode implements F-1 and F-2 of `docs/SPEC.md` exactly, for every block number from 1 up. Invariants I-1 to I-4 hold too, once I-3 gets a missing condition.
- **Two behaviors to know about.** If a block's start-of-block call is missed, a read can return the hash of the wrong block instead of failing (`[WEIRD-1]`). On mainnet, assumption A-1 rules this out from Pectra on, when the calls began. Separately, anyone who reads the storage slots directly, for example through a storage proof, has to check the window themselves (`[WEIRD-6]`).
- **Three small documentation errors.** I-3 leaves out the condition `n >= m`. Q-1 gives the wrong period for zero answers: it leaves out every block between the contract's deployment and the first call. A-1 gives only part of the reason why it holds.
- **The proofs are for the `fusaka` fork, which mainnet has left.** The harness sets the fork, so read literally, no theorem covers a read on mainnet today (2026-12-30). In EthLib's mainnet schedule, `fusaka` ran from 2025-12-03 to 2025-12-09, and BPO2 has been active since 2026-01-07. This hides no problem: with only the fork constant changed, all 40 exported theorems also check for Pectra and for BPO1 to BPO5. Those checks were made in scratch copies, outside the harness (`docs/SPEC_DEVIATIONS.md`).

**How this was checked.** All 49 instructions were traced by hand. Two small EVMs, written separately for this review, then ran the pinned bytes against a model of the spec in 77,790 and 26,803 cases: no mismatch, and every instruction was reached. The auditors of rounds 1 and 2 each wrote another, and found none in 23,221 and 38,011 more. EthLib's interpreter confirmed the edge cases. In round 3, the two small EVMs also ran test chains through the whole period of `[INACCURACY-2]`, block by block from the deployment on.

**Proof state.** All 17 locked obligations are proved in Lean about the pinned bytes, and so is the main claim of every finding below. Another 22 theorems back the findings. The strongest is `correct_answers_on_chain`, about chains that EthLib's own state transition accepts. It covers every read made by a transaction, at any call depth, that asks for block `m` or a later one, where `m` is the last block of the starting chain. If such a read succeeds, it returns the hash of the block it asked for. The theorem still assumes something about each block, as `[CHECK-4]` lists. `Summary.lean` exports every theorem, and only the three allowed axioms appear.

### Counts by Category & Severity

| Category | Critical | High | Medium | Low | Info | Total |
|---|---:|---:|---:|---:|---:|---:|
| `[BUG]` Security / Soundness Vulnerability | 0 | 0 | 0 | 0 | 0 | **0** |
| `[INACCURACY]` Spec / Doc / ABI Mismatch | 0 | 0 | 0 | 3 | 0 | **3** |
| `[WEIRD]` Unexpected Bytecode Behavior / Quirk | 0 | 0 | 0 | 1 | 5 | **6** |
| `[CHECK]` Open Proof Obligation / Risky Boundary | 0 | 4 | 2 | 1 | 0 | **7** |

### Quick-Scan Index

| ID | Category | Severity | Contract(s) | Summary (1 line) | Proof Status |
|---|---|---|---|---|---|
| `[INACCURACY-1]` | `INACCURACY` | Low | `eip2935-block-hash` | I-3 is false as written: it leaves out `n >= m` | Lean-proved |
| `[INACCURACY-2]` | `INACCURACY` | Low | `eip2935-block-hash` | Q-1 gives the wrong period for zero answers | Lean-proved |
| `[INACCURACY-3]` | `INACCURACY` | Low | `eip2935-block-hash` | A-1 gives only part of the reason why users cannot call as `SYSTEM_ADDRESS` | Lean-proved |
| `[WEIRD-1]` | `WEIRD` | Low | `eip2935-block-hash` | A missed start-of-block call gives a wrong hash, not a failure | Lean-proved |
| `[WEIRD-2]` | `WEIRD` | Info | `eip2935-block-hash` | Every failure looks the same, and ABI-encoded calls always fail | Lean-proved |
| `[WEIRD-3]` | `WEIRD` | Info | `eip2935-block-hash` | In block 0, reads accept 8,192 inputs they should reject | Lean-proved |
| `[WEIRD-4]` | `WEIRD` | Info | `eip2935-block-hash` | A cold read fits a 2,300 gas stipend with only 75 to spare | Lean-proved |
| `[WEIRD-5]` | `WEIRD` | Info | `eip2935-block-hash` | The code uses the storage of whichever account runs it | Lean-proved |
| `[WEIRD-6]` | `WEIRD` | Info | `eip2935-block-hash` | A direct slot read skips the window check | Lean-proved |
| `[CHECK-1]` | `CHECK` | High | `eip2935-block-hash` | Only `SYSTEM_ADDRESS` can change storage | Lean-proved |
| `[CHECK-2]` | `CHECK` | High | `eip2935-block-hash` | A read answers only inside the window | Lean-proved |
| `[CHECK-3]` | `CHECK` | High | `eip2935-block-hash` | The start-of-block call cannot fail | Lean-proved |
| `[CHECK-4]` | `CHECK` | High | `eip2935-block-hash` | Over any history, a read returns the right block's hash | Lean-proved |
| `[CHECK-5]` | `CHECK` | Medium | `eip2935-block-hash` | Valid reads succeed, and callers see a clean result | Lean-proved |
| `[CHECK-6]` | `CHECK` | Medium | `eip2935-block-hash` | A submission changes one slot and nothing else | Lean-proved |
| `[CHECK-7]` | `CHECK` | Low | `eip2935-block-hash` | The premises can be met, and gas bounds are exact | Lean-proved |

---

## 2. Security Vulnerabilities (`[BUG]`)

**None found.** Each attack class in `docs/THREAT_MODEL.md` was checked and cleared, for `NUMBER >= 1` (assumption A-2):

| Threat | What blocks it in the bytecode | Evidence |
|---|---|---|
| T-1 Forged hash | `0x00–0x19` compares the full `CALLER` word with the 20-byte constant. The only `SSTORE` (`0x51`) is behind that jump. | All 160 one-bit variants of `SYSTEM_ADDRESS` take the read path |
| T-2 Stale hash accepted | `0x2c–0x35` reverts when `NUMBER - n > 8191` | `n = NUMBER - 8192` reverts; `n = NUMBER - 8191` is served |
| T-3 Future or current block accepted | `0x21–0x2b` reverts when `n > NUMBER - 1` | `n = NUMBER` reverts |
| T-4 Huge input wraps into the window | The `n > NUMBER - 1` check comes before the subtraction at `0x31`, so that subtraction cannot wrap | `n = 2^256 - 1` reverts |
| T-5 Modulus mismatch | Both paths use `MOD` with `0x1fff` (`0x36–0x3a`, `0x49–0x50`) | All 8,191 slots tested on both paths |
| T-6 Malformed calldata accepted | `0x1a–0x20` reverts unless `CALLDATASIZE = 32` | Sizes 0 to 129, and larger ones up to 65,536 |

The code has no external call, `DELEGATECALL`, `CREATE`, `SELFDESTRUCT`, transient storage or log. Reentrancy, upgrade and call-return bugs therefore cannot occur.

Quirks Q-1 to Q-4 behave as the threat model says, apart from the period that Q-1 gives (`[INACCURACY-2]`). For Q-2, `run_keeps_accounts` proves that no run of the code changes any account, so ETH sent to the contract cannot leave.

---

## 3. Spec, Documentation & ABI Inaccuracies (`[INACCURACY]`)

### `[INACCURACY-1]` (Low) — I-3 is false as written: it leaves out `n >= m`

- **TL;DR**: I-3 says a read in range never returns the hash from 8,191 blocks away. That is only true for blocks whose hash was submitted. For any other block in range, the read can return exactly that stale hash.
- **Where**: `eip2935-block-hash` · PCs `0x36–0x41` · `docs/SPEC.md:32`, compare `docs/SPEC.md:31`
- **Spec / Doc Claim**: "With `n` in range, F-2 never returns the hash of block `n - 8191` or `n + 8191`, under the same premise as I-2." I-2's premise is that F-1 ran in blocks `m + 1` to `NUMBER`. The condition `n >= m` appears only in I-2's conclusion.
- **Actual Bytecode**: Let blocks 2 to 8192 submit and block 8193 not. In block 8193, `n = 8192` is in range, and the read returns the hash of block 1. I-2's premise holds here with `m = 8193`, because it then asks no block to submit.
- **Impact**: Documentation and proofs only. Anyone who formalizes I-3 literally gets a false statement. Mainnet cannot reach this case while A-1 holds: if the contract started empty and never missed a call, an unsubmitted block reads as zero, never as an old hash (`fresh_contract_answers`, for a history as section 5 defines it).
- **Verification Status**: `EVM-reproduced` and `Lean-proved (Eip2935BlockHashVerify.Summary.i3_as_written_is_false)`, `Lean-proved (Eip2935BlockHashVerify.Summary.fresh_contract_answers)`
- **Recommendation**: Reword I-3 to: "Under the same premise as I-2, for every accepted `n >= m`, F-2 never returns the hash of block `n - 8191` or `n + 8191`, unless that hash equals the hash of block `n`." The locked `i3_no_stale_answer` already says this.

### `[INACCURACY-2]` (Low) — Q-1 gives the wrong period for zero answers

- **TL;DR**: A read of a block that was never submitted succeeds and returns zero. Q-1 says that this affected only the first 8,191 blocks after activation. It affected 8,190 blocks from activation on, and also every block between the contract's deployment and activation.
- **Where**: `eip2935-block-hash` · PCs `0x2c–0x41` · `docs/THREAT_MODEL.md:39`, see also `docs/SPEC.md:46`
- **Spec / Doc Claim**: "This affected only the first 8,191 blocks after activation." `docs/SPEC.md:46` sends readers to Q-1 for the blocks before activation, so they will conclude that those were not affected.
- **Actual Bytecode**: Let `D` be the block that deployed the contract, and `F` the first block whose call stored a hash. The code must be there before that call, so `D < F`.
  - From the deployment up to block `F - 1`, the storage is empty. Every accepted read returns zero, even one for the parent block.
  - From block `F` on, the newest block without a hash is `F - 2`. The window check accepts it up to block `F + 8189`, so this part lasts 8,190 blocks.
  - A chain that has the contract from genesis and makes the call from block 1 has no zero answers.
- **Impact**: None for a read on mainnet today. A query of older mainnet state, from `D` to `F + 8189`, can return zero and look like a success. So can a read on a chain that has the contract but has not started the calls. This review has no record of the mainnet block `D`, so it does not say how many blocks were affected before activation.
- **Verification Status**: `EVM-reproduced` and `Lean-proved (Eip2935BlockHashVerify.Summary.fill_length)`, `Lean-proved (Eip2935BlockHashVerify.Summary.read_of_unsubmitted)`
- **Recommendation**: In Q-1, write "This affects every block from the contract's deployment until 8,189 blocks after the first block whose system call stores a hash. If that is block 1, no block is affected." Callers should also reject a zero word.

### `[INACCURACY-3]` (Low) — A-1 gives only part of the reason why users cannot call as `SYSTEM_ADDRESS`

- **TL;DR**: A-1 says that no user transaction can have the caller `SYSTEM_ADDRESS`, because nobody knows its key. That rules out a signed transaction. It does not rule out code at that address, which could make the call too.
- **Where**: `eip2935-block-hash` · PCs `0x00–0x19` · `docs/SPEC.md:41`
- **Spec / Doc Claim**: "No user transaction can have this caller, because no key for the address is known."
- **Actual Bytecode**: The code only compares `CALLER` with `SYSTEM_ADDRESS`. A contract at that address would pass the check in anyone's transaction. A-1 therefore needs two facts: nobody has the key, and no code runs at the address. Lean proves that these two are enough.
- **Impact**: None in practice. Placing a contract at a chosen address takes about 2^160 hash attempts, and an EIP-7702 delegation needs the key. It matters because the protection against forged hashes (T-1) rests on A-1.
- **Verification Status**: `Opcode-traced` and `Lean-proved (Eip2935BlockHashVerify.Summary.no_system_caller)`
- **Recommendation**: Reword A-1 to: "No user transaction can have this caller, because no key for the address is known and no code can be deployed there."

---

## 4. Weird & Unexpected Bytecode Behaviors (`[WEIRD]`)

### `[WEIRD-1]` (Low) — A missed start-of-block call gives a wrong hash, not a failure

- **TL;DR**: The contract stores hashes without their block numbers, so it cannot tell that one is missing. A read of the missing block succeeds and returns the old content of its slot. That is normally the hash of the block 8,191 earlier, or zero if the slot was never written.
- **Where**: `eip2935-block-hash` · PCs `0x2c–0x3b` · opcodes `NUMBER`, `GT`, `MOD`, `SLOAD`
- **Trigger**: `NUMBER` advances but the system call does not run. Examples are a simulation that raises the block number and skips the call, or another chain that deploys this code without making the call. Mainnet itself was in this state between the deployment and the first call, with empty slots (`[INACCURACY-2]`).
- **Observed Behavior**:
  - One missed call: one block number gets a wrong answer, for 8,191 blocks in a row. Then it leaves the window.
  - No call in the last `g` blocks, the current one included: the newest `min(g, 8191)` block numbers get wrong answers.
  - The wrong answer looks normal: same success flag, 32 bytes, same gas.
- **Impact**: Fail-open, for anyone who relies on a read made outside normal block processing. Since Pectra, mainnet is safe as long as A-1 holds. The protocol ignores a failed call (EthLib `Blocks/SystemCall/Contracts.lean:72`), so nothing else would reveal the problem. That is why `[CHECK-3]` ranks High. It also means that `docs/SPEC.md:21` holds only together with A-1: freshness does not depend on the window check alone.
- **Verification Status**: `EVM-reproduced` and `Lean-proved (Eip2935BlockHashVerify.Summary.missed_call)`, `Lean-proved (Eip2935BlockHashVerify.Summary.read_of_unsubmitted)`
- **Recommendation**: Any tool that advances `NUMBER` should also run the system call. In proofs, treat "the call cannot fail" as a safety property.

### `[WEIRD-2]` (Info) — Every failure looks the same, and ABI-encoded calls always fail

- **TL;DR**: Wrong size, block out of range and too little gas all fail with no data. The input must be a bare 32-byte number, so a normal ABI call with a selector never works.
- **Where**: `eip2935-block-hash` · PCs `0x1a–0x20`, `0x42–0x45` · opcodes `CALLDATASIZE`, `REVERT`
- **Trigger**: Any rejected or underfunded read. For example, 36 bytes of calldata: a 4-byte selector and one word.
- **Observed Behavior**: The call returns 0 with empty return data. The 36-byte call reverts after 47 gas. By contrast, the `BLOCKHASH` opcode returns zero for a block it cannot serve.
- **Impact**: Fail-closed for callers that check success.
- **Verification Status**: `EVM-reproduced` and `Lean-proved (Eip2935BlockHashVerify.Summary.Eip2935BlockHash_f2_read_sound)`, `Lean-proved (Eip2935BlockHashVerify.Summary.Eip2935BlockHash_f2_rejected_reverts)`
- **Recommendation**: Send exactly 32 bytes, then require success and `RETURNDATASIZE = 32`, and reject a zero word. The size check also catches a chain where the contract is not deployed, because a call to an empty account succeeds with no data. A zero word means that the contract has no hash for that block (`[INACCURACY-2]`).

### `[WEIRD-3]` (Info) — In block 0, reads accept 8,192 inputs they should reject

- **TL;DR**: In block 0, `NUMBER - 1` wraps to `2^256 - 1`, so the upper bound check rejects nothing.
- **Where**: `eip2935-block-hash` · PCs `0x23–0x35`, `0x4c–0x51` · opcodes `NUMBER`, `SUB`, `GT`
- **Trigger**: `NUMBER = 0`, which assumption A-2 excludes.
- **Observed Behavior**: Reads succeed for `n = 0` and for every `n` from `2^256 - 8191` to `2^256 - 1`. A submission writes slot 511.
- **Impact**: None on mainnet. It can affect a test network or test suite that calls the contract in its genesis block.
- **Verification Status**: `EVM-reproduced` and `Lean-proved (Eip2935BlockHashVerify.Summary.block0_accepts)`, `Lean-proved (Eip2935BlockHashVerify.Summary.block0_submits)`
- **Recommendation**: Keep `1 <= NUMBER` as an explicit hypothesis. The locked specs already do this where it is needed.

### `[WEIRD-4]` (Info) — Two gas limits are tighter than they look

- **TL;DR**: A cold read uses 2,225 gas, so it fits a 2,300 gas stipend with only 75 to spare. A submission that changes nothing uses 2,243 gas but fails with less than 2,344.
- **Where**: `eip2935-block-hash` · PCs `0x3b`, `0x51` · opcodes `SLOAD`, `SSTORE`
- **Trigger**: A read with a small fixed gas limit, or a submission with very little gas.
- **Observed Behavior** (inside the contract, without the caller's own call cost):

  | Path | Gas used | Least gas that works |
  |---|---:|---:|
  | Read, cold / warm slot | 2,225 / 225 | same |
  | Reject: wrong size / not yet past / too old | 47 / 79 / 106 | same |
  | Submit to a cold slot: zero to nonzero | 22,143 | same |
  | Submit to a cold slot: nonzero to another value | 5,043 | same |
  | Submit to a cold slot: no change | 2,243 | **2,344** |

  The last row differs because `SSTORE` fails when 2,300 gas or less is left (EIP-2200).
- **Impact**: Fail-closed. The protocol supplies 30,000,000 gas, so real submissions are not affected. The submission figures will change with Glamsterdam, which reprices `SSTORE`. EthLib's mainnet schedule has it on 2027-01-26.
- **Verification Status**: `EVM-reproduced` and `Lean-proved (Eip2935BlockHashVerify.Summary.gas_read_accepted)`, `Lean-proved (Eip2935BlockHashVerify.Summary.gas_read_rejected)`, `Lean-proved (Eip2935BlockHashVerify.Summary.gas_submit)`
- **Recommendation**: Do not hard-code a 2,300 gas limit for reads. A cold `SLOAD` price above 2,175 would break it.

### `[WEIRD-5]` (Info) — The code uses the storage of whichever account runs it

- **TL;DR**: The code never checks its own address. An account that delegates to it reads its own slots, not the block hashes.
- **Where**: `eip2935-block-hash` · PCs `0x3b`, `0x51` · no `ADDRESS` opcode anywhere
- **Trigger**: Another account runs this code through `DELEGATECALL`, `CALLCODE` or an EIP-7702 delegation.
- **Observed Behavior**: With 424242 in slot 4164 of another account, a read there that maps to slot 4164 returned 424242.
- **Impact**: Only the delegating account is affected, and this gives nobody write access: writing still requires `CALLER = SYSTEM_ADDRESS`. The real contract is untouched.
- **Verification Status**: `EVM-reproduced` and `Lean-proved (Eip2935BlockHashVerify.Summary.delegated_read)`, `Lean-proved (Eip2935BlockHashVerify.Summary.delegated_read_only)`
- **Recommendation**: Read with `STATICCALL`. Any summary of the proofs should say that the locked obligations cover runs at the deployed address only.

### `[WEIRD-6]` (Info) — A direct slot read skips the window check

- **TL;DR**: The window check runs only when someone calls the contract. Anyone who reads a slot directly, through a storage proof or `eth_getStorageAt`, can take a newer block's hash for the one they wanted.
- **Where**: `eip2935-block-hash` · slots 0 to 8190 · skips the checks at PCs `0x21–0x35`
- **Trigger**: Reading slot `n mod 8191` directly when block `n` is older than the window.
- **Observed Behavior**: A slot holds the hash of the newest submitted block that maps to it. In block 20,000, the slot of block 5,000 holds the hash of block 13,191. A call to the contract for block 5,000 reverts instead.
- **Impact**: Fail-open for a verifier that leaves the check out. The threat model names bridges, light clients and proof systems as users of these hashes. Callers of the contract are not affected.
- **Verification Status**: `EVM-reproduced` and `Lean-proved (Eip2935BlockHashVerify.Summary.slot_holds_newest)`
- **Recommendation**: When reading the slot from the state of block `B`, first check that `B - 8191 <= n <= B - 1`, and reject a zero word (`[INACCURACY-2]`).

---

## 5. High-Priority Verification Checks (`[CHECK]`)

The checks run from highest risk to lowest. Together they cover all 17 locked obligations. Every claim about a run of the code is for the `fusaka` fork.

These terms recur in the hypotheses:

- **Contract frame** (`ContractFrame`): the pinned code runs at its own address, the account exists, and both `NUMBER` and the calldata size are below `2^256`.
- **Any gas**: the claim holds even when the run fails for lack of gas. A locked claim that names an amount of gas instead also takes it to be below `2^256`.
- **User transaction** (`UserTransaction`): a transaction that EthLib completes, with two assumptions. A-1 holds at every call depth: no call to the contract inside it comes from `SYSTEM_ADDRESS`. And there is no Keccak-256 collision: no frame outputs, and no authorization sets, other bytes with the hash of the pinned code. The output of a frame is the data that it returns or the code that it deploys.
- **History** (`History`): the contract is already there in block `m`, with any storage. Every block from `m + 1` on is a `fusaka` block that makes one submission, with any user transactions in between. Every other protocol step is assumed to leave the contract alone. Block `m` need not be the one that deployed the contract. Nine theorems have this premise, listed in `docs/SPEC_DEVIATIONS.md`, section 3.
- **Read in a block** (`ReadInBlock`): a contract frame in that block, which is block 1 or later. The caller is not `SYSTEM_ADDRESS`, and the storage is as the history left it.

`docs/SPEC_DEVIATIONS.md`, section 4, has the premises of the theorems that no card below lists.

### `[CHECK-1]` (High) — Only `SYSTEM_ADDRESS` can change storage

- **Target**: `Spec/Eip2935BlockHash.lean::i1_write_authority`, `::i1_write_slot`, `::f2_read_only` and `Spec/System.lean::i1_transactions_cannot_write`
- **Why it matters**: Rules out a forged hash (T-1), for one call and for a whole user transaction.
- **Required Hypotheses**:
  - Claims about one run: contract frame, any gas, any calldata and value. `i1_write_slot` also needs `NUMBER >= 1`, and `f2_read_only` a caller other than `SYSTEM_ADDRESS`.
  - `i1_transactions_cannot_write`: contract deployed, and a user transaction. That includes A-1 and no Keccak-256 collision with the pinned code.
  - `no_system_caller` proves that A-1 holds if `SYSTEM_ADDRESS` neither sends the transaction nor runs code in it.
- **Status**: `Lean-proved (Eip2935BlockHashVerify.Summary.Eip2935BlockHash_i1_write_authority)`, `Lean-proved (Eip2935BlockHashVerify.Summary.Eip2935BlockHash_i1_write_slot)`, `Lean-proved (Eip2935BlockHashVerify.Summary.Eip2935BlockHash_f2_read_only)`, `Lean-proved (Eip2935BlockHashVerify.Summary.System_i1_transactions_cannot_write)`, `Lean-proved (Eip2935BlockHashVerify.Summary.no_system_caller)`

### `[CHECK-2]` (High) — A read answers only inside the window

- **Target**: `Spec/Eip2935BlockHash.lean::f2_read_sound`, `::f2_rejected_reverts`
- **Why it matters**: Rules out off-by-one, wrap-around and malformed-input errors (T-2, T-3, T-4, T-6).
- **Required Hypotheses**: Contract frame, `NUMBER >= 1`, caller is not `SYSTEM_ADDRESS`. Soundness is claimed at any gas, and the clean revert of a rejected input from 21,000 gas up (`READ_GAS`).
- **Status**: `Lean-proved (Eip2935BlockHashVerify.Summary.Eip2935BlockHash_f2_read_sound)`, `Lean-proved (Eip2935BlockHashVerify.Summary.Eip2935BlockHash_f2_rejected_reverts)`

### `[CHECK-3]` (High) — The start-of-block call cannot fail

- **Target**: `Spec/Eip2935BlockHash.lean::f1_submit_succeeds` and `Spec/System.lean::f1_protocol_call`, and the opposite case, in `Summary.lean`: `::static_submit_fails`
- **Why it matters**: A failed call is silent and turns into wrong answers later (`[WEIRD-1]`). A submission in a static frame always fails, because `SSTORE` at `0x51` is not allowed there. It uses all its gas, returns no data and changes no storage. `docs/SPEC.md:25` does not mention this case. The protocol's own call is never static, so it is not affected.
- **Required Hypotheses**:
  - `f1_submit_succeeds`: contract frame, `NUMBER >= 1`, caller is `SYSTEM_ADDRESS`, at least 30,000,000 gas, and a frame that is not static.
  - `f1_protocol_call`: contract deployed, and `1 <= NUMBER < 2^256`.
  - `static_submit_fails`: contract frame, caller is `SYSTEM_ADDRESS`, a static frame, any gas.
- **Status**: `Lean-proved (Eip2935BlockHashVerify.Summary.Eip2935BlockHash_f1_submit_succeeds)`, `Lean-proved (Eip2935BlockHashVerify.Summary.System_f1_protocol_call)`, `Lean-proved (Eip2935BlockHashVerify.Summary.static_submit_fails)`

### `[CHECK-4]` (High) — Over any history, a read returns the right block's hash

- **Target**: `Spec/System.lean::i2_ring_buffer`, `::i2_correct_answer`, `::i3_no_stale_answer`, and two stronger claims in `Summary.lean`: `::correct_answers_in_transaction`, `::correct_answers_on_chain`
- **Why it matters**: Rules out mismatched slot formulas (T-5), early eviction and stale answers across many blocks. The stronger claims narrow two gaps in the locked ones:
  - The locked claims assume that a read starts from the storage that the block left. That is now proved for every call in a user transaction, at any depth.
  - They describe the chain by a model (`History`), which assumes that other protocol steps leave the contract alone. `correct_answers_on_chain` uses EthLib's own state transition instead. It still assumes that the block's other system calls (beacon roots, withdrawal requests, consolidation requests) never call the contract as `SYSTEM_ADDRESS`, except in a static frame. That holds whenever no code runs at `SYSTEM_ADDRESS` during those calls. The round 1 audit proves this (`../rounds/round-01/audit.md`, Appendix A), but `Summary.lean` does not export it.
- **Required Hypotheses**:
  - Locked claims: a history from block `m`. The two about reads also need a read in its last block and `n >= m`, at any gas. I-3 also needs the two hashes to differ.
  - Claims about calls inside a transaction: contract deployed, `NUMBER` and the size of the transaction's data below `2^256`, A-1 at every call depth, and no Keccak-256 collision with the pinned code. `calls_in_transaction_are_reads` and `correct_answers_in_transaction` also need `NUMBER >= 1`. The latter also needs a history from block `m`, and `n >= m`, and holds at any gas.
  - `correct_answers_on_chain`: `n >= m`, and any gas. In every block, `NUMBER` is below `2^256`. No transaction and no other system call calls the contract as `SYSTEM_ADDRESS`, except in a static frame. No frame of a transaction or system call outputs, and no authorization sets, other bytes with the hash of the pinned code.
  - `correct_answers_on_chain` also needs a starting chain that ends in block `m` and has the contract deployed. That chain keeps its recent blocks linked in order: at least 255 of them, or as many as the number `m` if that is lower. EthLib's state transition accepts every later block, up to the one with the read. The read is in a `fusaka` block. The blocks between may be of any fork from Pectra up to, but not including, Glamsterdam.
- **Status**: `Lean-proved (Eip2935BlockHashVerify.Summary.System_i2_ring_buffer)`, `Lean-proved (Eip2935BlockHashVerify.Summary.System_i2_correct_answer)`, `Lean-proved (Eip2935BlockHashVerify.Summary.System_i3_no_stale_answer)`, `Lean-proved (Eip2935BlockHashVerify.Summary.contract_unchanged_during_transaction)`, `Lean-proved (Eip2935BlockHashVerify.Summary.calls_in_transaction_are_reads)`, `Lean-proved (Eip2935BlockHashVerify.Summary.correct_answers_in_transaction)`, `Lean-proved (Eip2935BlockHashVerify.Summary.correct_answers_on_chain)`

### `[CHECK-5]` (Medium) — Valid reads succeed, and callers see a clean result

- **Target**: `Spec/Eip2935BlockHash.lean::f2_accepted_returns` and `Spec/System.lean::f2_external_read`, `::i2_window_available`, and a claim about whole transactions in `Summary.lean`: `::direct_call_answers`
- **Why it matters**: Rules out lost availability, and state left behind when a `STATICCALL` fails. `direct_call_answers` is about whole transactions that pass EthLib's checks before they run and call the contract directly. Under the conditions below, such a transaction returns the word stored for the block asked for, or reverts with no data if the input is rejected.
- **Required Hypotheses**:
  - `f2_accepted_returns` and `f2_external_read`: as for `[CHECK-2]`. Success is claimed for an accepted input, from 21,000 gas up. The external read also assumes a zero value and no relocated precompile, and that the message takes its code from the contract's own address, as every `CALL` and `STATICCALL` to it does.
  - `i2_window_available`: a history from block `m`, a read in its last block, `n` in the window and `n >= m`, and at least 21,000 gas.
  - `direct_call_answers`: contract deployed, `1 <= NUMBER < 2^256`, the sender is not `SYSTEM_ADDRESS`, no ether is sent, there is no EIP-7702 authorization, and 21,000 gas is left after the intrinsic gas. All ether together is below `2^256` wei.
- **Status**: `Lean-proved (Eip2935BlockHashVerify.Summary.Eip2935BlockHash_f2_accepted_returns)`, `Lean-proved (Eip2935BlockHashVerify.Summary.System_f2_external_read)`, `Lean-proved (Eip2935BlockHashVerify.Summary.System_i2_window_available)`, `Lean-proved (Eip2935BlockHashVerify.Summary.direct_call_answers)`

### `[CHECK-6]` (Medium) — A submission changes one slot and nothing else

- **Target**: `Spec/Eip2935BlockHash.lean::f1_submit_effect`, `::i4_slot_range`
- **Why it matters**: Rules out hidden effects on logs, transient storage, other accounts or slots above 8190. The delicate part is a failing `SSTORE`: it changes nothing but can still record the slot as accessed.
- **Required Hypotheses**: Contract frame, `NUMBER >= 1`, any gas, static frames included. `f1_submit_effect` is about calls by `SYSTEM_ADDRESS`, and `i4_slot_range` about any caller.
- **Status**: `Lean-proved (Eip2935BlockHashVerify.Summary.Eip2935BlockHash_f1_submit_effect)`, `Lean-proved (Eip2935BlockHashVerify.Summary.Eip2935BlockHash_i4_slot_range)`

### `[CHECK-7]` (Low) — The premises can be met, and gas bounds are exact

- **Target**: `Spec/System.lean::i2_not_vacuous`, plus two things that no locked spec states: a complete example (`Summary.lean::user_reads_submitted_hash`) and exact gas bounds (`::gas_…`)
- **Why it matters**: A theorem about histories or transactions that cannot exist would prove nothing. In the example, the protocol submits a hash in block 2, and a user then reads it back in a signed transaction. There is no such example for `correct_answers_on_chain`, which would need a complete valid block with its state root. The audits of rounds 1 and 2 ran such blocks through EthLib's state transition instead, without a proof. The gas bounds back the figures in `[WEIRD-4]`.
- **Required Hypotheses**:
  - `i2_not_vacuous`: `1 <= NUMBER < 2^256` and calldata below `2^256` bytes. The example needs none.
  - Gas bounds: contract frame, `NUMBER >= 1`, any gas. The two about reads need a caller other than `SYSTEM_ADDRESS`, and an input that F-2 accepts or rejects, as their names say.
  - `gas_submit` needs the caller `SYSTEM_ADDRESS`, a frame that is not static, a cold slot, and the first write to that slot in the transaction.
- **Status**: `Lean-proved (Eip2935BlockHashVerify.Summary.System_i2_not_vacuous)`, `Lean-proved (Eip2935BlockHashVerify.Summary.user_reads_submitted_hash)`, `Lean-proved (Eip2935BlockHashVerify.Summary.gas_read_accepted)`, `Lean-proved (Eip2935BlockHashVerify.Summary.gas_read_rejected)`, `Lean-proved (Eip2935BlockHashVerify.Summary.gas_submit)`
