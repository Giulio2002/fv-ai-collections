# Bytecode Audit & Verification Findings: `weth9`

> **Verdict / Current Phase**: `PROVER ROUND-11 COMPLETE — NO BUG FOUND; 39/39 OBLIGATIONS PROVED` | **Contracts**: `1` | **Fork**: `fusaka` | **Package**: `Weth9Verify`
>
> All findings below are derived strictly from the pinned EVM runtime bytecodes (`data/*.runtime.hex`, `docs/disasm/*.disasm.txt`), treating bytecode — never docs or Solidity source — as ground truth.
>
> The locked spec was amended three times, each time after the bytecode had been analysed, so it is no longer purely blind (`docs/SPEC_AMENDMENTS.md`).
>
> The proofs and the gas figures are for the rules of Fusaka, unless another fork is named. Mainnet has left that fork (INACCURACY-10).

---

## 1. Executive Summary

No security bug was found. All 30 feasible paths of the runtime were enumerated and traced, and the eight threats of the threat model (T-1 to T-8) are cleared in section 2. All 39 locked obligations are proved in Lean, each with exactly its locked statement.

The main one is solvency: WETH9 always holds enough ETH to pay every balance, in every state that can be reached from the documented deployment under the rules of Fusaka. Section 6 lists the assumptions that matter in practice. The locked statements contain every premise of the proofs. What they bound is the sum of the balances of all accounts that take part. That no other address has a balance rests on one more assumption about Keccak-256 (INACCURACY-9).

**The proofs cover Fusaka only, and mainnet left that fork on 9 December 2025** (INACCURACY-10):

- **Now:** mainnet runs under BPO2. As stated, no theorem covers it, but all proofs build unchanged for it. The operator can close this gap by changing the fork of the harness.
- **From 26 January 2027:** Glamsterdam is due. At least two proved obligations, the exported gas bound and many gas figures are false under its rules. WETH9 itself still did the same as before in the 13 calls that were tried.
- **Before Fusaka:** the live contract is older. All proofs also build unchanged for Pectra and Dencun, back to 13 March 2024, but not for the forks before.

Besides this limit, there are eight inaccurate statements in the docs and ten behaviors that integrators should know. The one most likely to hurt a user is WEIRD-4: WETH9 has neither `decreaseAllowance` nor `permit`, but calls to both report success and do nothing. An owner can wrongly believe that an allowance is lower, and a contract can take a forged `permit` for a valid one.

Five gaps between the locked spec and the intent are closed:

- **By amendments of the spec:** it allowed a creation that the EVM never sends (INACCURACY-8), counted calls for zero wei as debits (INACCURACY-12), and counted calls that were rolled back (INACCURACY-13).
- **By four more theorems:** I-7 left out some recipients (INACCURACY-11), and whole transactions were covered only for solvency (INACCURACY-15).

Two small gaps are still there. Neither hides a bug. They are about whole *runs* and whole transactions. In this file, a run is one message that anyone but WETH9 sends, with all its nested calls. A transaction is more than a run, since it also buys gas and pays fees, for example.

- **I-2 is exact only if no SELFDESTRUCT has WETH9 as its beneficiary.** Even one that fails counts, and any code that is called can try one (INACCURACY-14). A proof outside the workspace gives the exact flow for every run.
- **Most of these theorems only compare the end with the start.** If a balance were changed without authorization and put back before the end, they would still hold. That cannot happen: only the code of WETH9 can write its storage, and the theorems on single calls give the exact effect of each call (CHECK-1, CHECK-3 and CHECK-8).

Two decisions are left to the operator: the fork of the harness, on which every theorem about a call depends (INACCURACY-10), and whether to add one more definition to the spec, which the exact form of I-2 needs (INACCURACY-14).

### Counts by Category & Severity

| Category | Critical | High | Medium | Low | Info | Total |
|---|---:|---:|---:|---:|---:|---:|
| `[BUG]` Security / Soundness Vulnerability | 0 | 0 | 0 | 0 | 0 | **0** |
| `[INACCURACY]` Spec / Doc / ABI Mismatch | 0 | 0 | 3 | 12 | 0 | **15** |
| `[WEIRD]` Unexpected Bytecode Behavior / Quirk | 0 | 0 | 0 | 4 | 6 | **10** |
| `[CHECK]` Open Proof Obligation / Risky Boundary | 0 | 5 | 3 | 1 | 0 | **9** |

INACCURACY-11, INACCURACY-15 and all three Medium entries (INACCURACY-8, INACCURACY-12 and INACCURACY-13) are resolved. All nine checks are proved.

### Quick-Scan Index

| ID | Category | Severity | Contract(s) | Summary (1 line) | Proof Status |
|---|---|---|---|---|---|
| INACCURACY-1 | Inaccuracy | Low | `weth9` | F-2 says an unknown selector never reverts; under STATICCALL it fails and burns all forwarded gas | EVM-reproduced |
| INACCURACY-2 | Inaccuracy | Low | `weth9` | Q-2 says a mistyped call silently mints zero; it mints `CALLVALUE` and logs `Deposit` | EVM-reproduced |
| INACCURACY-3 | Inaccuracy | Low | `weth9` | `withdraw(0)` passes explicit gas, not the stipend, and the recipient can get as little as 1,466 | EVM-reproduced |
| INACCURACY-4 | Inaccuracy | Low | `weth9` | Q-3 names only contracts; EIP-7702 accounts and cold storage access also break `withdraw` | EVM-reproduced |
| INACCURACY-5 | Inaccuracy | Low | `weth9` | I-2 gives `-wad` for `withdraw` with nested calls; only equal changes of `S` and `B` hold then | Opcode-traced |
| INACCURACY-6 | Inaccuracy | Low | `weth9` | Name, symbol, decimals and compiler version cannot be read from the runtime | Opcode-traced |
| INACCURACY-7 | Inaccuracy | Low | `weth9` | The list of ways to force ETH in is out of date | Opcode-traced |
| INACCURACY-8 | Inaccuracy | Medium | `weth9` | Resolved: the first locked spec allowed a creation that the EVM never sends, so two solvency obligations could not be proved | Fixed by an amendment; both now Lean-proved (`Weth9Verify.Summary`) |
| INACCURACY-9 | Inaccuracy | Low | `weth9` | The ETH supply bound is not the only assumption; solvency also needs that the accounts that take part show no collision of storage slots | Lean-proved (`Weth9Verify.Summary.approve_mints_of_collision`) |
| INACCURACY-10 | Inaccuracy | Low | `weth9` | The proofs cover the rules of Fusaka only, but the live contract is older, and mainnet left that fork on 9 December 2025 | Read off the locked definitions; later forks EVM-reproduced |
| INACCURACY-11 | Inaccuracy | Low | `weth9` | Resolved: the locked I-7 covers only recipients that accept the payment whatever is warm; two more theorems cover every recipient | Lean-proved (`Weth9Verify.Summary.i7_redeemable_actual`, `Weth9Verify.Summary.i7_no_lockout_actual`) |
| INACCURACY-12 | Inaccuracy | Medium | `weth9` | Resolved: the locked spec counted calls for zero wei as debits, so any stranger could switch off two theorems for a whole run | Fixed by an amendment; both Lean-proved (`Weth9Verify.Summary`) |
| INACCURACY-13 | Inaccuracy | Medium | `weth9` | Resolved: for a whole run, the locked I-3, I-4 and I-7 also counted calls that were rolled back, and a stranger could cause such calls | Fixed by an amendment; all three Lean-proved (`Weth9Verify.Summary`) |
| INACCURACY-14 | Inaccuracy | Low | `weth9` | For a whole run, the locked I-2 is not exact once a SELFDESTRUCT names WETH9, even one that fails | The strong form is Lean-proved, but not exported (`rounds/round-09/evidence/ExactFlow.lean`) |
| INACCURACY-15 | Inaccuracy | Low | `weth9` | Resolved: the locked spec covers whole transactions only for solvency; two more theorems cover the other invariants | Lean-proved (`Weth9Verify.Summary.transaction_is_one_run`, `Weth9Verify.Summary.transaction_keeps_the_invariants`) |
| WEIRD-1 | Weird | Low | `weth9` | Anyone can log `Transfer(victim, x, 0)` without an approval | EVM-reproduced |
| WEIRD-2 | Weird | Low | `weth9` | Calldata one byte short multiplies the amount by 256 | EVM-reproduced |
| WEIRD-3 | Weird | Low | `weth9` | Deposits and withdrawals log no `Transfer`; spent allowances log no `Approval` | EVM-reproduced |
| WEIRD-4 | Weird | Low | `weth9` | Calls to `decreaseAllowance` and `permit` succeed and do nothing | EVM-reproduced |
| WEIRD-5 | Weird | Info | `weth9` | Solidity `transfer` / `send` of ETH to WETH9 always fails | EVM-reproduced |
| WEIRD-6 | Weird | Info | `weth9` | `withdraw(0)` makes an external call for any account, even without a balance | EVM-reproduced |
| WEIRD-7 | Weird | Info | `weth9` | All 14 reverts return no data | EVM-reproduced |
| WEIRD-8 | Weird | Info | `weth9` | ETH that is forced in can never leave | Lean-proved (`Weth9Verify.Summary.System_i2_exact_flow`) |
| WEIRD-9 | Weird | Info | `weth9` | 71 instructions are unreachable, and the code is unoptimized | Opcode-traced |
| WEIRD-10 | Weird | Info | `weth9` | A call can need more gas than it uses, up to 811 more in the measured cases, and up to 9,600 more than its receipt shows | EVM-reproduced; upper bound Lean-proved (`Weth9Verify.Summary.gas_bound`) |
| CHECK-1 | Check | High | `weth9` | The debit comes before the payment, for any callee | Lean-proved (`Weth9Verify.Summary`, 4 of 4) |
| CHECK-2 | Check | High | `weth9` | A failed payment always reverts the withdrawal | Lean-proved (`Weth9Verify.Summary`, 2 of 2) |
| CHECK-3 | Check | High | `weth9` | `transferFrom` and `transfer` check the right balance and allowance | Lean-proved (`Weth9Verify.Summary`, 6 of 6) |
| CHECK-4 | Check | High | `weth9` | `S <= B` in every reachable state | Lean-proved (`Weth9Verify.Summary`, 6 of 6); limit: INACCURACY-14 (I-2 for whole runs and transactions) |
| CHECK-5 | Check | High | `weth9` | No unauthorised debit, and storage writes stay in the ledger | Lean-proved (`Weth9Verify.Summary`, 4 of 4, and `ledger_is_trace`) |
| CHECK-6 | Check | Medium | `weth9` | No balance addition wraps | Lean-proved (`Weth9Verify.Summary`, 1 of 1) |
| CHECK-7 | Check | Medium | `weth9` | Nobody can lock a holder out | Lean-proved (`Weth9Verify.Summary`, 3 of 3, and two more for every recipient) |
| CHECK-8 | Check | Medium | `weth9` | Deposit, fallback, approve, getters and the common rules | Lean-proved (`Weth9Verify.Summary`, 11 of 11) |
| CHECK-9 | Check | Low | `weth9` | The pinned code is the documented one, and the specs are not vacuous | Lean-proved (`Weth9Verify.Summary`, 2 of 2) |

---

## 2. Security Vulnerabilities (`[BUG]`)

None found. Each attack class of `docs/THREAT_MODEL.md` was checked against the opcodes and cleared:

| Threat | Why it does not work | PCs | Proof |
|---|---|---|---|
| T-1 Double withdrawal | The debit is stored before the only `CALL`. No `SLOAD` or `SSTORE` follows the `CALL`. | `SSTORE 0x0a73` → `CALL 0x0aa4` | CHECK-1 |
| T-2 Unbacked minting | The credit re-reads `balanceOf[dst]` after the debit is stored, so a self-transfer changes nothing. A deposit adds only `CALLVALUE`. | `0x091b` → `SLOAD 0x0961`; `0x0441` | CHECK-3, CHECK-6 |
| T-3 Unauthorised transfer | The allowance check is skipped only if `src == caller`. Otherwise it reads `allowance[src][caller]`, the pair that is then debited. | `EQ 0x070b`; `SLOAD 0x0837`, `0x08c6` | CHECK-3, CHECK-5 |
| T-4 Ignored transfer failure | The `CALL` result is tested, and zero reverts. | `0x0aaa`–`0x0ab3` | CHECK-2 |
| T-5 Unlimited allowance mishandled | The test is exact equality with `2^256-1`. That value is never written back; `2^256-2` is debited normally. | `0x0714`, `EQ 0x07b2` | CHECK-3, CHECK-5 |
| T-6 Storage collision | Addresses are masked to 160 bits before hashing. All six `SSTORE`s write to Keccak-256 hashes, so reaching another entry, or slots 0 to 2, takes a collision or a preimage (INACCURACY-9). | `0x048c 0x05fd 0x08cd 0x091b 0x0968 0x0a73` | CHECK-5 |
| T-7 Withdrawal lockout | `withdraw` depends only on the caller's balance, WETH9's ETH, and whether the caller's account accepts the payment. No shared flag or loop exists. | `0x09d9`–`0x0b04` | CHECK-7 |
| T-8 Accidental value loss | Ten functions revert if `CALLVALUE != 0`. The two payable entries credit it. | guards in `docs/LAYOUT.md` §2 | CHECK-8 |

Attack classes outside the threat model, also checked:

| Attack class | Why it does not work |
|---|---|
| Read-only reentrancy | During the payment the callee already sees both `totalSupply()` and its own balance reduced. With `B` = 5,000 and a balance of 1,000, a withdrawal of 400 shows 4,600 and 600. |
| Writes to WETH9 during the payment | A callee with 2,300 gas cannot complete one: every `SSTORE` needs more than 2,300 gas left. |
| Return-data bomb | The output area is empty, and the code never reads return data. |
| Hidden function | The dispatcher compares 11 selectors, all documented. |
| Memory corruption, jumps chosen by the caller | On every feasible path all memory offsets and jump targets are constants. |

The runtime has no `DELEGATECALL`, `CALLCODE`, `STATICCALL`, `CREATE`, `CREATE2`, `SELFDESTRUCT`, `TLOAD` or `TSTORE`. The locked specs assume that the accounts and codes that take part show no collision of Keccak-256 (INACCURACY-9, section 6).

---

## 3. Spec, Documentation & ABI Inaccuracies (`[INACCURACY]`)

### `[INACCURACY-1]` (Low) — An unknown selector does fail under STATICCALL, and burns all its gas

- **TL;DR**: F-2 says the fallback "never reverts for an unknown selector". A STATICCALL with an unknown selector always fails, and so does a call with 2,300 gas or less.
- **Where**: `weth9` · fallback `0x00af`, `SSTORE 0x048c` · `docs/SPEC.md:38`
- **Spec / Doc Claim**: "It never reverts for an unknown selector."
- **Actual Bytecode**: Every unknown selector reaches `SSTORE`, even with zero value. In a static context that is an exceptional halt, which consumes all forwarded gas. A STATICCALL of `DOMAIN_SEPARATOR()` (`0x3644e515`) with 1,000,000 gas used 1,000,000.
- **Impact**: Contracts that probe optional views (`DOMAIN_SEPARATOR`, `nonces`, `supportsInterface`) lose 63/64 of their gas, even inside `try/catch`. No funds are at risk.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: Reword F-2: "succeeds for an unknown selector, except in a static context or without enough gas". Integrators should cap the gas of such probes. The locked `f2_fallback_succeeds` already assumes `isStatic = false`.

### `[INACCURACY-2]` (Low) — A mistyped call mints whatever ETH it carries

- **TL;DR**: Q-2 says a mistyped call "succeeds silently and mints zero WETH". It mints `CALLVALUE`, and it always logs a `Deposit`.
- **Where**: `weth9` · `0x00af` → `0x0440`, `LOG2 0x04db` · `docs/THREAT_MODEL.md:46`
- **Spec / Doc Claim**: "A mistyped or unsupported call, such as `permit`, succeeds silently and mints zero WETH."
- **Actual Bytecode**: `permit` (`0xd505accf`) with 0 wei succeeds with empty output and logs `Deposit(caller, 0)`. An unknown selector with 7 wei credits 7 wei to the caller.
- **Impact**: Zero-value `Deposit` events from mistyped calls reach indexers. A caller that attaches ETH receives WETH instead of an error. WEIRD-4 shows what a silent `permit` can cost.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: Reword Q-2: "mints `CALLVALUE` WETH (usually zero) and logs `Deposit(caller, CALLVALUE)`".

### `[INACCURACY-3]` (Low) — `withdraw(0)` does not use the stipend, and can pass less than 2,300 gas

- **TL;DR**: The docs say the recipient gets "only the 2,300-gas stipend". For `wad = 0` there is no stipend: the code passes 2,300 as the gas argument, and EIP-150 can reduce it to as little as 1,466.
- **Where**: `weth9` · `PUSH2 0x08fc` at `0x0a8c`, `ISZERO`/`MUL` at `0x0a92`–`0x0a93`, `CALL 0x0aa4` · `docs/SPEC.md:17`, `docs/SPEC.md:39`
- **Spec / Doc Claim**: "only the 2,300-gas stipend"; "2,300 gas available to the callee".
- **Actual Bytecode**: The gas argument is `2300 * (wad == 0)`. For `wad > 0` the callee gets exactly the 2,300 stipend. For `wad = 0` it gets less if the outer gas is short. How much less depends on the caller: with an EIP-7702 delegation, the `CALL` also pays for the access to the delegate.

| Caller of `withdraw(0)` | Least outer gas that works | Callee then gets | Callee gets 2,300 from |
|---|---:|---:|---:|
| No delegation | 4,983 | 2,001 | 5,287 |
| Delegate is warm | 4,983 | 1,902 | 5,387 |
| Delegate is cold | 7,040 | 1,466 | 7,887 |

  The outer gas is for a cold balance slot and a callee that uses no gas. A callee that uses gas never gets less than this in a call that succeeds.
- **Impact**: Only the caller's own `withdraw(0)` can fail, and it fails closed.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: Write "exactly 2,300 gas if `wad > 0`, at most 2,300 if `wad = 0`". The locked `IsPaymentGas` already says this.

### `[INACCURACY-4]` (Low) — Accounts with EIP-7702 delegation can fail to withdraw too

- **TL;DR**: Q-3 names only contracts. On Fusaka an ordinary key-controlled account can delegate to code, and that code must also run in 2,300 gas.
- **Where**: `weth9` · `CALL 0x0aa4` · `docs/THREAT_MODEL.md:47`
- **Spec / Doc Claim**: "Contracts that need more than 2,300 gas to receive ETH cannot withdraw directly."
- **Actual Bytecode**: The result depends on the recipient's code and on what is warm:

| Recipient of 400 wei | Result |
|---|---|
| Delegated account, delegate accepts at once | succeeds |
| Delegated account, delegate has no payable `receive` | reverts |
| Delegated account, delegate is a proxy to a cold implementation | reverts |
| Contract that reads one cold slot | succeeds |
| Contract that reads two cold slots | reverts |
| Same contract, slots warmed by an access list | succeeds |

- **Impact**: A delegated account can be unable to unwrap until it changes its delegate or uses an access list. Funds are not lost: `transfer` still works.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: Extend Q-3 to "any account whose code, own or delegated, needs more than 2,300 gas at the current warm/cold state".

### `[INACCURACY-5]` (Low) — `-wad` is not the net flow of `withdraw` when calls nest

- **TL;DR**: I-2 fixes the change at `-wad` and says it "must hold with nested calls". If the recipient deposits during the payment, the net change is `-wad` plus that deposit.
- **Where**: `weth9` · `CALL 0x0aa4` · `docs/SPEC.md:48`
- **Spec / Doc Claim**: "`-wad` in F-3 … This must hold with nested calls during `withdraw`."
- **Actual Bytecode**: The code sets no reentrancy lock, so nothing but the 2,300-gas limit stops a nested deposit, and I-5 forbids relying on that limit. What always holds is that `S` and `B` change by the same amount, apart from ether that is forced in.
- **Impact**: A proof of the literal sentence for an arbitrary callee would fail.
- **Verification Status**: `Opcode-traced`
- **Recommendation**: State the equality of the two changes as the invariant, and `-wad` only without nested calls to WETH9. The locked `i2_exact_flow` and `i2_flow_by_function` already do, with the limit of INACCURACY-14.

### `[INACCURACY-6]` (Low) — The metadata values and the compiler version are not in the runtime

- **TL;DR**: "Wrapped Ether", "WETH", 18 and "Solidity 0.4.19" cannot be confirmed from the pinned bytes.
- **Where**: `weth9` · `SLOAD 0x04e1`, `0x0b34`, `0x0b0b`; metadata `0x0c09`–`0x0c33` · `docs/SPEC.md:5`, `docs/SPEC.md:25`–`27`, `docs/SPEC.md:72`
- **Spec / Doc Claim**: Slots 0 to 2 hold those values, and the compiler is 0.4.19.
- **Actual Bytecode**: The getters read slots 0 to 2, which the constructor filled. The metadata holds only a `bzzr0` hash, without a compiler version.
- **Impact**: Every claim about `name`, `symbol` and `decimals` rests on an assumption about the deployed storage. The runtime never writes these slots, so the assumption stays true if it was true once.
- **Verification Status**: `Opcode-traced`. The operator read slots 0 to 2 on mainnet at block 26,746,485, and they hold the documented values (note at the end of `rounds/round-10/audit.md`). The compiler version stays unconfirmed.
- **Recommendation**: List it as an assumption next to A-1 and A-2. The locked specs name it `MetadataIntact`.

### `[INACCURACY-7]` (Low) — The ways to force ETH into WETH9 are out of date

- **TL;DR**: The threat model lists "`SELFDESTRUCT`, block rewards". Block rewards ended with the Merge, and three other ways are missing.
- **Where**: `weth9` · no code runs · `docs/THREAT_MODEL.md:15`
- **Spec / Doc Claim**: "ETH forcer (`SELFDESTRUCT`, block rewards)".
- **Actual Bytecode**: `B` is the plain account balance (`BALANCE 0x0687`), so any credit that skips the code counts. On Fusaka these are `SELFDESTRUCT`, priority fees if WETH9 is the fee recipient, beacon withdrawals (EIP-4895), and ETH sent to the address before deployment.
- **Impact**: None for solvency, since all of them only raise `B`.
- **Verification Status**: `Opcode-traced`
- **Recommendation**: Update the row. The locked specs already allow all four.

### `[INACCURACY-8]` (Medium) — Resolved: the first locked spec allowed an impossible creation

- **TL;DR**: `i1_solvency_preserved` and `i1_solvency_reachable` could not be proved as first locked, because the spec admitted a message that the EVM never sends. The spec now excludes it, and both are proved.
- **Where**: `Weth9Verify/Spec/System.lean`, structure `FromOutside`. No bytecode of `weth9` is involved.
- **Spec / Doc Claim**: `FromOutside` describes the messages that anyone but WETH9 can send.
- **Actual Behavior** (before the fix): `FromOutside` accepted a message with `target = none` (a creation) and `codeAddress = some 0x04` (the identity precompile). The EVM sets `codeAddress = none` for every creation.
  - The precompile returns the calldata, and the creation deposits it as code. No frame runs, so `NoCollision` says nothing about that code.
  - If its hash is that of WETH9's code, it replaces WETH9's code in the code table of EthLib, and `SystemDeployed` is false at the end.
  - So both statements were almost certainly false, and therefore not provable: if Keccak-256 behaves like a random function, about 2^196,352 valid codes have that hash. They could be refuted in principle, but no such code can feasibly be found.
- **Impact**: None on the deployed contract, since no transaction or opcode can send such a message. In round 01, two of the 39 obligations stayed open.
- **Verification Status**: `Lean-proved (Weth9Verify.Summary.System_i1_solvency_preserved, Weth9Verify.Summary.System_i1_solvency_reachable)`
- **Recommendation**: Done. The operator added the field below to `FromOutside` and locked the spec again. It excludes no message that the EVM can send. History: `docs/SPEC_DEVIATIONS.md`.

```lean
  /-- A creation names no account whose code runs. -/
  creation : msg.target = none → msg.codeAddress = none
```

### `[INACCURACY-9]` (Low) — The ETH supply bound is not the only assumption

- **TL;DR**: The threat model names one environmental assumption. Solvency also needs that, among the accounts that take part, no balance shares a storage slot with another balance or with an allowance. That rests on Keccak-256: colliding keys exist, but nobody knows any.
- **Where**: `weth9` · `SSTORE 0x05fd` · `docs/THREAT_MODEL.md:21`, `docs/SPEC.md:31`, `docs/SPEC.md:50`
- **Spec / Doc Claim**: "The only environmental assumption is the ETH supply bound (A-2)." And: "`S` is the mathematical sum of `balanceOf` over all addresses".
- **Actual Bytecode**: `approve` stores any 32-byte value at `keccak(guy ‖ keccak(caller ‖ 4))`. If that slot were also `keccak(a ‖ 3)`, `approve` would set `balanceOf[a]` to any amount without ETH.
- **Impact**: No practical attack: finding such a pair takes about 2^128 hashes. But I-1, I-3, I-4 and T-6 cannot be proved from A-2 alone. The proofs also bound only the balances of the accounts that take part. If the balance of another address shared a slot with one of their entries, or with the metadata, `balanceOf` would return what is stored there. No theorem rules that out.
- **Verification Status**: `Lean-proved (Weth9Verify.Summary.approve_mints_of_collision)`
- **Recommendation**: Add an assumption A-3: "The accounts that take part have their ledger entries in different storage slots, none of them slot 0, 1 or 2. No other address has its balance in one of those slots, or in slot 0, 1 or 2."
  - The first sentence is `SlotsApart` in the locked specs. The second is needed to read `S` as the sum over all addresses, as `docs/SPEC.md:31` defines it (section 6).
  - Both are plausible. If Keccak-256 behaves like a random function, the second fails for a billion accounts with a chance of about 1 in 80 billion, and the first with a far smaller one.
  - Do not assume that all storage keys have different slots. There are 2^320 allowance keys and only 2^256 slots, so that is false, and a theorem that assumes it says nothing. For the same reason, I-4 (`docs/SPEC.md:50`) cannot hold for all pairs of addresses at once: some allowances share a slot and change together. Nobody knows such a pair, and the theorems state I-4 for the accounts that take part.

### `[INACCURACY-10]` (Low) — The proofs cover the rules of Fusaka only, and mainnet has left that fork

- **TL;DR**: Every theorem about a call is about EthLib's fork `.fusaka`. The live contract is older than that fork, and mainnet left it on 9 December 2025. So, as stated, no theorem covers the history before Fusaka or any transaction since that day. With one word of the harness changed, all proofs build for every fork from Dencun to BPO2.
- **Where**: `Weth9Verify/Evm/Contract.lean:23`, `TARGET_FORK`, the fork of every message and transaction in the locked specs (`Weth9Verify/Spec/Weth9.lean:54`, `Weth9Verify/Spec/System.lean:330`) · `docs/SPEC.md:47`. No bytecode of `weth9` is involved.
- **Spec / Doc Claim**: "`S <= B` in every reachable state", for the contract on Ethereum mainnet.
- **Actual Behavior**: EthLib treats every upgrade as a fork of its own, even one that changes only blob parameters. The dates are those of its mainnet configuration, in UTC.

| Rules | On mainnet from | Covered by the theorems? |
|---|---|---|
| Forks before Dencun | the deployment | No, and the proofs do not build unchanged |
| `.dencun` | 13 March 2024, 13:55 | Not as stated, but all proofs build unchanged for it |
| `.pectra` | 7 May 2025, 10:05 | Not as stated, but all proofs build unchanged for it |
| `.fusaka` | 3 December 2025, 21:49 | Yes |
| `.bpo1` | 9 December 2025, 14:21 | Not as stated, but all proofs build unchanged for it |
| `.bpo2`, in force on 30 December 2026 | 7 January 2026, 01:01 | Not as stated, but all proofs build unchanged for it |
| `.glamsterdam` | due 26 January 2027, 14:40 | No: `f1_deposit_effect`, `f2_fallback_effect` and `gas_bound` are false for it |

- **Impact**: "WETH9 is solvent on mainnet today" does not follow from the proofs alone.
  - **From Dencun until now, the gap is only formal.** With the one word in `Contract.lean` changed, `lake build --wfail` exits 0 for each of these forks. BPO1 and BPO2 change only one execution rule in EthLib, the blob schedule.
  - **Before Dencun, it is open.** For the five older forks that were tried, a proof stops where it uses a rule of a later fork, for example that `SELFDESTRUCT` deletes only new accounts (EIP-6780). That refutes nothing, and no difference in what WETH9 does is known, but no theorem says so. One check on chain makes this history unnecessary (recommendation 2).
  - **From Glamsterdam, it is real.** Each payment of ETH then writes a second log, a `Transfer` from the system address `0xff…fe` (EIP-7708). `f1_deposit_effect` and `f2_fallback_effect` say that a deposit writes exactly one log, so both are false if it carries ETH. Storage also costs more, as the table shows. The contract does not change: in 13 calls under both sets of rules, its ledger, its ETH and its output were the same.

| Call | Gas, Fusaka to BPO2 | Gas, Glamsterdam |
|---|---:|---:|
| `deposit()` with ETH, by a holder | 6,874 | 14,074 |
| `withdraw(1)` | 13,940 | 23,440 |
| `transfer` to a holder | 12,862 | 27,262 |
| `transfer` to an account without WETH | 29,962 | 125,182 |
| `approve(spender, 0)`, from 500 | 7,320 | 14,420 |

  EthLib does not hold all rules of Glamsterdam yet, so the last column can still change.
- **Verification Status**: `EVM-reproduced` for the later forks, on EthLib only (`rounds/round-05/evidence/run.sh`). The builds are repeated by `run.sh builds` and `run.sh builds dencun pectra`, last in round 11. The fork of the theorems is read off the locked definitions.
- **Recommendation**:
  1. Set the fork of the harness to `bpo2`. The theorems then cover the rules in force now, and no proof has to change. Only the operator can do this, because `Contract.lean` is locked.
  2. At one block of a fork that the proofs cover, check on chain the code hash, slots 0 to 2 and `S <= B`. From such a state, `Weth9Verify.Summary.System_i1_solvency_preserved` covers every message until the next fork, and `Weth9Verify.Summary.transaction_keeps_the_invariants` every whole transaction. The operator has read slots 0 to 2, and they match (INACCURACY-6). `S <= B` has not been checked on chain.
  3. For Glamsterdam, let the locked F-1 and F-2 allow the log of the system address, and then repeat the proofs. Repeat them for each later fork too.

### `[INACCURACY-11]` (Low) — Resolved: the locked I-7 covers only recipients that accept the payment whatever is warm

- **TL;DR**: I-7 covers every holder that accepts a plain transfer with 2,300 gas. The two locked theorems cover only holders that accept it whichever accounts and slots are warm, even if none are. Two more theorems now cover every holder.
- **Where**: `Weth9Verify/Spec/System.lean:589`, `AcceptsPayment`, a premise of `i7_redeemable` and `i7_no_lockout` · `docs/SPEC.md:53` · `CALL 0x0aa4`
- **Spec / Doc Claim**: "If `balanceOf[a] >= wad` and `a` accepts a plain 2,300-gas transfer, `a` can withdraw `wad` given enough outer gas."
- **Actual Bytecode**: Whether a recipient accepts can depend on what the transaction has warmed. Take the recipient code `600154506002545000`, which reads two slots and stops. `withdraw(400)` reverts at `0x0ab3` if the slots are cold, and succeeds if an access list warms them. The payment alone runs out of gas when nothing is warm. So `AcceptsPayment` is false, and neither locked theorem says anything about the withdrawal that works.
- **Impact**: None left. The locked theorems are correct, but they leave out every recipient that accepts only because something is warm. Some of these need no access list: a proxy wallet that unwraps its own WETH has already warmed its storage slot and its implementation, and a contract that reads its own ETH or WETH balance when it is paid finds that warm too.
- **How it was closed**: `i7_redeemable_actual` and `i7_no_lockout_actual` have no premise on the recipient. They say that, with enough gas, a covered withdrawal always gets as far as its payment, that it succeeds if this payment does, and that it reverts if not. The payment is the one that the run really sends, so it starts with exactly the accounts and slots warm that are warm at that moment.
- **Verification Status**: `Lean-proved (Weth9Verify.Summary.i7_redeemable_actual, Weth9Verify.Summary.i7_no_lockout_actual)`. The examples are `EVM-reproduced`.
- **Recommendation**: Done. Use these two theorems for I-7. The proof is from the audit of round 03 (its appendix A), and the locked spec did not change.

### `[INACCURACY-12]` (Medium) — Resolved: the locked spec counted calls for zero wei as debits

- **TL;DR**: Two locked theorems protect a holder during a whole run. In rounds 01 to 06, any stranger could switch them off for that run by calling `transferFrom(holder, x, 0)`. The spec now counts only amounts above zero, and both theorems are proved in this stronger form.
- **Where**: `Weth9Verify/Spec/System.lean:399`, `MayDebit`, in the conclusion of `i3_no_unauthorised_debit` and a premise of `i7_no_lockout` · `docs/SPEC.md:49`, `docs/SPEC.md:53`. No bytecode of `weth9` is at fault.
- **Spec / Doc Claim**: I-3: "`balanceOf[a]` decreases only if `a == caller` in F-3 or F-6, or `a == src` in F-5 with `caller == src` or sufficient allowance." I-7: "No other account can prevent this."
- **Actual Behavior** (before the fix): `MayDebit` held for `transferFrom(holder, x, wad)` if `wad` was at most the caller's allowance. For `wad = 0` that is true of every caller. The call succeeds and moves nothing (WEIRD-1). In a run with such a call:
  - `i3_no_unauthorised_debit` said nothing, because "some call was entitled to lower the balance" was already true;
  - `i7_no_lockout` did not apply, because its premise, that no call may debit the holder, was false.
- **Impact**: None on the contract, and no theorem was false. The theorems on single calls (CHECK-1 and CHECK-3) always gave the exact effect of each call. But the two theorems that carry I-3 and I-7 over to whole runs left out runs that any attacker can cause.
- **Verification Status**: `Lean-proved (Weth9Verify.Summary.System_i3_no_unauthorised_debit, Weth9Verify.Summary.System_i7_no_lockout)`, both with the amended definition. `rounds/round-11/evidence/Extra.lean` proves that no call by an account without an allowance from the holder counts any more.
- **Recommendation**: Done. The spec review of round 06 found the gap. The operator added `wad ≠ 0` to the three cases of `MayDebit` and locked the spec again (`docs/SPEC_AMENDMENTS.md`). Section 6 says who can still make the premise of `i7_no_lockout` false.

### `[INACCURACY-13]` (Medium) — Resolved: the locked I-3, I-4 and I-7 also counted calls that were rolled back

- **TL;DR**: For a whole run, three locked theorems used to count every call to WETH9 that starts, even one that is rolled back and so changes nothing. A stranger could cause such a call through a contract that holds WETH, or that a holder has approved, and that switched the theorems off for this run. The spec now counts only calls that take effect, and all three theorems are proved in this stronger form.
- **Where**: `Weth9Verify/Spec/System.lean:409`, `i3_no_unauthorised_debit` · `Weth9Verify/Spec/System.lean:435`, `i4_allowance_integrity` · `Weth9Verify/Spec/System.lean:620`, `i7_no_lockout` · `docs/SPEC.md:49` · `docs/SPEC.md:50` · `docs/SPEC.md:53`. No bytecode of `weth9` is involved.
- **Spec / Doc Claim**: "`balanceOf[a]` decreases only if `a == caller` in F-3 or F-6, or `a == src` in F-5 with `caller == src` or sufficient allowance." And: "`allowance[a][s]` changes only when `caller == a` in F-4, or by `-wad` when `caller == s` in F-5." I-7: "No other account can prevent this."
- **Actual Behavior** (before the fix): the theorems used `EntersWeth`, which holds as soon as a call to WETH9 starts, whatever becomes of that call.
  - **What was lost:** once a call that may debit a holder started, `i3_no_unauthorised_debit` was already true, however much the holder lost, and `i7_no_lockout` did not apply. Once an `approve` by an owner started, `i4_allowance_integrity` said nothing about that allowance.
  - **Who could cause it:** only the holder, or a spender with an allowance from it, can send such a call. But if that account is a contract, a stranger may be able to make it do so. One example is a swap in a pool that pays out first and reverts if it is not paid.
- **Impact**: None on the contract, and no theorem was false. The theorems on single calls (CHECK-1, CHECK-3 and CHECK-8) always gave the exact effect of each call. But the three theorems that carry I-3, I-4 and I-7 over to whole runs left out runs that a stranger can cause.
- **Verification Status**: `Lean-proved (Weth9Verify.Summary.System_i3_no_unauthorised_debit, Weth9Verify.Summary.System_i4_allowance_integrity, Weth9Verify.Summary.System_i7_no_lockout)`, all with the amended statements. The spec review of round 10 has the evidence for the gap (`rounds/round-10/spec-review.md`, appendices A, B and D). It executed such a run. For three small contracts, it proved that a stranger can cause one, and that no call takes effect in it. It also proved that each new statement implies the old one. `rounds/round-11/evidence/run.sh` checks all of this against the current sources.
- **Recommendation**: Done. The operator added two definitions to the spec, `Effective` and `Chain`, restated the three theorems and locked the spec again (`docs/SPEC_AMENDMENTS.md`). I-3 says which calls can lower a balance, not by how much. `Weth9Verify.Summary.ledger_is_trace` gives the exact amounts (CHECK-5).

### `[INACCURACY-14]` (Low) — For a whole run, the locked I-2 is not exact once a SELFDESTRUCT names WETH9, even one that fails

- **TL;DR**: I-2 says that `S` and `B` change by the same amount, apart from forced ETH. For a whole run, the locked theorem says so only if no SELFDESTRUCT in it has WETH9 as its beneficiary, and even one that fails counts. Any code that the run calls can cause that. Then only the weaker half is left: `B - S` does not fall. WETH9 keeps the exact flow in every run, but no exported theorem says so.
- **Where**: `Weth9Verify/Spec/System.lean:355`, `ForcesEther`, a premise of the equality in `i2_exact_flow` (`Weth9Verify/Spec/System.lean:363`) and of the `-wad` in `i2_flow_by_function` (`Weth9Verify/Spec/System.lean:377`) · `docs/SPEC.md:48`. No bytecode of `weth9` is involved.
- **Spec / Doc Claim**: "Ignoring forced ETH, each top-level call changes `S` and `B` by the same amount". The comment on the locked theorem says: "`B - S` never falls, and it is constant if no ether is forced in."
- **Actual Behavior**: `ForcesEther` describes the frame before the SELFDESTRUCT, whatever becomes of it.
  - Take a call with 3 gas to an account whose code is `PUSH20 <WETH9> SELFDESTRUCT`. It runs out of gas and changes nothing. But in every run that contains this call, the premise of the equality is false. A SELFDESTRUCT that is rolled back, or that has no ether to send, has the same effect.
  - If ether really is forced in, the theorem does not say how much.
  - `transaction_keeps_the_invariants` has the same limit for a whole transaction (INACCURACY-15).
- **Impact**: None on the contract, and no theorem is false. Solvency needs only that `B - S` does not fall, and that is proved for every run. What such a run loses is the other direction: that no WETH is burned without its ETH being paid, and that no deposit goes uncredited. For each single call, CHECK-1, CHECK-2, CHECK-3 and CHECK-8 still rule this out. So this is Low, while INACCURACY-12 and INACCURACY-13 were Medium: there, nothing was left of some theorems in such a run.
- **Verification Status**: The strong form is `Lean-proved`, but not exported (`rounds/round-09/evidence/ExactFlow.lean`): in every admissible run, `B - S` rises by exactly the ether that SELFDESTRUCTs bring to WETH9, and one that fails or is rolled back brings none. It implies the locked theorem. `rounds/round-09/evidence/Switch.lean` proves the example with 3 gas, for every state in which WETH9 is solvent. `rounds/round-11/evidence/run.sh` checks both against the current sources.
- **Recommendation**: Optional: export `exact_flow_of_every_run` from the first file. Its statement needs one new definition, `Brings`. Definitions belong in `Spec/`, which is locked, so the operator has to decide this.

### `[INACCURACY-15]` (Low) — Resolved: the locked spec covers whole transactions only for solvency

- **TL;DR**: A transaction does more than send its message. Before it, the sender buys gas, and EIP-7702 authorizations are applied. After it, gas is refunded, the fee recipient is paid, and accounts are deleted. Of the locked theorems, only `i1_solvency_reachable` covers all of that: WETH9 is solvent after every transaction. Two more theorems now do the same for the other invariants, except I-5, which is about a single call.
- **Where**: `Weth9Verify/Spec/System.lean:131`, `Launch`, the start of every run · `Weth9Verify/Spec/System.lean:330`, the case `transaction` of `Reachable`, which only `i1_solvency_reachable` uses · `docs/SPEC.md:47` · `docs/SPEC.md:48` · `docs/SPEC.md:49` · `docs/SPEC.md:50` · `docs/SPEC.md:52` · `docs/SPEC.md:53`. No bytecode of `weth9` is involved.
- **Spec / Doc Claim**: I-1: "`S <= B` in every reachable state, and also while the `CALL` in `withdraw` is executing." I-3: "`balanceOf[a]` decreases only if `a == caller` in F-3 or F-6, or `a == src` in F-5 with `caller == src` or sufficient allowance." Neither is limited to one message.
- **Actual Behavior**: This is what each of the 48 exported theorems is about. The second row is new:

| About | Exported theorems |
|---|---|
| Every state that WETH9 can reach from the documented deployment, by runs, whole transactions, and what the protocol does between them | `i1_solvency_reachable` |
| One whole transaction, from any state in which WETH9 is deployed and solvent | `transaction_is_one_run`, `transaction_keeps_the_invariants` |
| Moments inside a run: when other code runs, or when a call to WETH9 starts | `i1_solvency_during_run`, `i6_no_overflow` |
| The state after a run, compared with the state before it | `i1_solvency_preserved`, all of I-2, I-3 and I-4, `i7_no_lockout`, `i7_no_lockout_actual`, `ledger_is_trace` |
| One call to WETH9 | All of F-1 to F-7, the common rules and I-5, `i5_premises_have_a_witness`, `i7_redeemable`, `i7_plain_account_redeems`, `i7_redeemable_actual`, `gas_bound`, `approve_mints_of_collision` |
| Two concrete runs | `NonVacuousWitnesses` |
| No call at all | `i1_documented_runtime`, `i1_base_case`, `all_pinned_code_sizes` |

- **Impact**: None left, and there never was one on the contract. What a transaction does around its message leaves the storage of WETH9 as it is, and adds ETH to it only if WETH9 is the fee recipient (INACCURACY-7).
- **How it was closed**:
  - `transaction_is_one_run`: a transaction leaves WETH9 with the storage and the ETH that one admissible run with the same frames leaves, except that fees can add ETH if WETH9 is the fee recipient. If the message halts before its first frame, there is no such run, and the storage stays as it was.
  - `transaction_keeps_the_invariants`: so I-1 to I-4, I-6 and I-7 hold for a whole transaction as they do for a run. WETH9 is solvent after it, and also whenever other code runs in it. The ledger changes by exactly the calls to WETH9 that take effect, each with the effect of its function. I-2 is exact only if WETH9 is not the fee recipient either (INACCURACY-14).
  - For I-7, the second theorem covers holders that accept the payment whatever is warm. For every other holder, `i7_redeemable_actual` applies to the state after the transaction (proved in `rounds/round-11/evidence/Extra.lean`).
- **Verification Status**: `Lean-proved (Weth9Verify.Summary.transaction_is_one_run, Weth9Verify.Summary.transaction_keeps_the_invariants)`. `rounds/round-11/evidence/run.sh` checks the table above against the 48 statements.
- **Recommendation**: Done. The proofs come from the audit of round 09 (its appendix A). I-3 and I-4 are stated for the calls that take effect, as in INACCURACY-13, and I-7 was added. Section 6 has the assumptions.

---

## 4. Weird & Unexpected Bytecode Behaviors (`[WEIRD]`)

### `[WEIRD-1]` (Low) — Anyone can log a zero-value `Transfer` from any account

- **TL;DR**: `transferFrom(victim, x, 0)` needs no approval. It succeeds and logs `Transfer(victim, x, 0)` from the real WETH9 address.
- **Where**: `weth9` · allowance test `LT 0x0838`, `LOG3 0x09ce`
- **Trigger**: Any caller, `src` = any account, `wad = 0`.
- **Observed Behavior**: `allowance < 0` is false, so the check passes. The call uses 10,148 gas and changes no balance or allowance. With `wad = 1` it reverts. `src` can also be the zero address, which looks like a mint of zero WETH.
- **Impact**: This is what address-poisoning spam uses: a look-alike `x` shows up in the victim's history. No funds move. Wallets, explorers and accounting tools need to care.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: Ignore zero-value `Transfer` logs whose transaction the `src` account did not send.

### `[WEIRD-2]` (Low) — Calldata one byte short multiplies the amount by 256

- **TL;DR**: The code does not check the calldata length. If a caller drops the last byte of `dst` when that byte is zero, `wad` shifts left by 8 bits.
- **Where**: `weth9` · `CALLDATALOAD 0x0383`, `0x03a2` (`transfer`); the same pattern in all functions with arguments
- **Trigger**: `transfer(0x…0200, 3)` encoded with 67 bytes instead of 68.
- **Observed Behavior**: It moves 768 wei to `0x…0200`. Extra trailing bytes and dirty upper address bits are ignored too. Q-6 mentions the zero padding, but not this effect.
- **Impact**: Only callers that build calldata by hand from unchecked input. The balance check still holds.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: Off-chain encoders must reject addresses that are not 20 bytes long.

### `[WEIRD-3]` (Low) — `Transfer` and `Approval` logs do not give the full ledger

- **TL;DR**: Wrapping and unwrapping log only `Deposit` and `Withdrawal`. Spending a finite allowance logs no `Approval`.
- **Where**: `weth9` · `LOG2 0x04db`, `LOG2 0x0b02`, allowance `SSTORE 0x08cd`
- **Trigger**: Any `deposit`, fallback call, `withdraw`, or `transferFrom` with a finite allowance.
- **Observed Behavior**: WETH9 writes one log for each of these calls. Many tokens log a `Transfer` from or to the zero address for a mint or burn. WETH9 does not do so for a deposit or withdrawal. A transfer to the zero address does log one, but it burns nothing. From Glamsterdam, each payment of ETH adds a `Transfer` log, but the system address writes it, not WETH9 (INACCURACY-10).
- **Impact**: An indexer that replays only the two ERC-20 events computes wrong balances and allowances.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: Index all four events, only from the address of WETH9, and derive allowances from state or from `Transfer` plus the caller.

### `[WEIRD-4]` (Low) — Calls to `decreaseAllowance` and `permit` report success and do nothing

- **TL;DR**: WETH9 has neither function, but calls to them succeed. An owner who tries to lower an allowance changes nothing, and a contract that trusts a successful `permit` accepts forged signatures.
- **Where**: `weth9` · dispatcher falls through at `0x00ae` → fallback `0x00af`, `LOG2 0x04db`
- **Trigger**: An ordinary account sends `decreaseAllowance(address,uint256)` (`0xa457c2d7`) without ETH, or a contract calls `permit` (`0xd505accf`) with any signature.
- **Observed Behavior**: Success, using 4,096 gas, with no output and a `Deposit(caller, 0)` log.
  - After `decreaseAllowance`, an allowance of 500 is still 500. `increaseAllowance`, `burn` and `transferAndCall` do nothing in the same way.
  - A victim has approved a router. The router calls `permit(victim, router, …)` with a made-up signature, which succeeds. Its `transferFrom(victim, attacker, 1000)` then succeeds too, because of the old approval.
- **Impact**: Fails open in both cases. This is Q-2 at its most harmful.
  - An owner who wants to revoke access sees a successful transaction. A contract that expects a `bool` back reverts instead.
  - If a contract takes "`permit` did not revert" as proof of a valid signature, anyone can spend the approvals that it holds. WETH9 is not at fault, and `docs/THREAT_MODEL.md:54` puts this out of scope.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: Revoke only with `approve(spender, 0)`, then read `allowance` back. A contract that uses `permit` must check that `nonces(owner)` rose by one. That check fails for WETH9, as it should.

### `[WEIRD-5]` (Info) — Sending ETH with Solidity's `transfer` or `send` always fails

- **TL;DR**: A plain payment with 2,300 gas cannot wrap ETH, because the deposit writes storage.
- **Where**: `weth9` · fallback `0x00af`, `SSTORE 0x048c`
- **Trigger**: Empty calldata, any value, 2,300 gas.
- **Observed Behavior**: Out of gas. A 7 wei deposit needs 6,631 gas if the balance is already non-zero.
- **Impact**: Fails closed. The sender keeps its ETH.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: Call `deposit()` with enough gas.

### `[WEIRD-6]` (Info) — `withdraw(0)` makes an external call for anyone

- **TL;DR**: An account that never held WETH can call `withdraw(0)`. WETH9 then calls it back and logs `Withdrawal(caller, 0)`.
- **Where**: `weth9` · `LT 0x0a1b`, `CALL 0x0aa4`, `LOG2 0x0b02`
- **Trigger**: `withdraw(0)`, or `withdraw` with no argument.
- **Observed Behavior**: Succeeds, using 4,440 gas, for an account without code. It reverts if the caller's own code rejects the call.
- **Impact**: None on balances. The callee runs with the same storage as before the call.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: Do not read a `Withdrawal` log as proof that ETH moved; check the amount.

### `[WEIRD-7]` (Info) — Reverts carry no reason

- **TL;DR**: All 14 `REVERT`s return empty data, so callers cannot tell the causes apart.
- **Where**: `weth9` · 10 value guards; `0x06db` (balance), `0x0843` (allowance), `0x0a26` (balance), `0x0ab3` (payment failed)
- **Trigger**: Any failed check.
- **Observed Behavior**: `REVERT(0, 0)`. The recipient's own revert data is not passed on.
- **Impact**: Debugging only.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: Check balance and allowance before the call if the reason matters.

### `[WEIRD-8]` (Info) — ETH that is forced in can never leave

- **TL;DR**: The only way out pays at most the caller's WETH balance, so any surplus `B - S` stays forever.
- **Where**: `weth9` · `CALL 0x0aa4` is the only opcode that sends ETH
- **Trigger**: ETH that arrives without running the code.
- **Observed Behavior**: `totalSupply()` rises with it (Q-1), but no balance does.
- **Impact**: The forcer loses the ETH. Protocols that compare `totalSupply()` with a sum of balances see a difference.
- **Verification Status**: `Lean-proved (Weth9Verify.Summary.System_i2_exact_flow)`: no run lowers `B - S`
- **Recommendation**: Never use `totalSupply()` as the sum of WETH balances.

### `[WEIRD-9]` (Info) — Dead code and unoptimized compiler output

- **TL;DR**: 71 of the 1,555 instructions cannot run with the documented metadata, and the rest repeats work.
- **Where**: `weth9` · long-string copies `0x0548`–`0x0572`, `0x0b9b`–`0x0bc5`; `STOP 0x0c08`
- **Trigger**: The copies would need a name or symbol longer than 31 bytes.
- **Observed Behavior**: Every address that is hashed is masked two or three times, except in `balanceOf` and `allowance`, which mask it only at decoding. `require` conditions are negated three times, the caller's balance is read twice in `withdraw`, and the selectors are tested one by one. Stack depth never exceeds 18.
- **Impact**: Gas only. `transferFrom` reads `allowance[src][caller]` up to three times.
- **Verification Status**: `Opcode-traced`
- **Recommendation**: Proofs can skip the dead ranges only under the assumption of INACCURACY-6.

### `[WEIRD-10]` (Info) — A call can need more gas than it uses

- **TL;DR**: Some calls run out of gas when they get exactly the gas that they would use. A receipt can hide more, because it shows the gas after refunds.
- **Where**: `weth9` · `CALL 0x0aa4`; all six `SSTORE`s
- **Trigger**: A gas limit set to the gas used by an earlier, equal call, or to the gas in its receipt.
- **Observed Behavior**: Three causes. The first two are in the call itself, the third only in the receipt:
  - A payment is charged in full first, and the unused stipend comes back later.
  - An `SSTORE` needs more than 2,300 gas left, even if it costs only 100. The last `SSTORE` of a call costs 100 if its slot is warm and already holds the new value, or if the slot already differs from its value at the start of the transaction.
  - A receipt shows the gas after refunds, but the transaction needs the full amount to run.

  **Calls.** This table counts the gas of the call itself, before refunds:

| Call | Gas used | Least gas that works | Extra |
|---|---:|---:|---:|
| `withdraw(1)` | 13,940 | 14,751 | 811 |
| `withdraw(0)` | 4,440 | 4,983 | 543 |
| `deposit()` with 0 wei | 4,074 | 4,818 | 744 |
| `deposit()` again, with any value | 2,074 | 2,818 | 744 |
| `approve` for the same spender again, or of the value already stored if the slot is warm | 2,420 | 2,700 | 280 |
| `transferFrom` of 0, no approval | 10,148 | 10,425 | 277 |
| `transferFrom` of a positive amount from and to oneself | 7,932 | 8,209 | 277 |
| `transferFrom` with a finite allowance again, between the same accounts | 4,148 | 4,425 | 277 |
| `transfer` of a positive amount to oneself | 8,062 | 8,315 | 253 |
| `transfer` to the same account again | 3,262 | 3,515 | 253 |

  "Again" means that an earlier call in the same transaction has changed the slots that this call writes. In the other rows the slots are cold, unless the row says otherwise. The recipient of a withdrawal uses no gas.

  The extra is the same for every call of the function that meets the condition above. A withdrawal needs less extra if the recipient uses gas, and `withdraw(0)` also if the caller has an EIP-7702 delegate. In all other cases the gas used is enough.

  **Receipts.** This table is for a whole transaction that calls WETH9 directly, from an account without code:

| Transaction | Refund | Extra over the receipt |
|---|---:|---:|
| `approve(spender, 0)`, from a positive allowance | 4,800 | 4,800 |
| `transfer` of the whole balance to another account | 4,800 | 4,800 |
| `withdraw` of the whole balance | 4,800 | 5,611 |
| `transfer` of a positive amount to oneself | 2,800 | 3,053 |
| `transferFrom` of the whole balance and the whole allowance | up to 9,600 | up to 9,600 |

  The EVM refunds 4,800 for each stored amount that becomes zero, and 2,800 for a transfer to oneself, because it puts the old balance back. The refund is at most a fifth of the gas used before it. The last column is the refund plus the extra of the call.

  For example, `approve(0x2222…2222, 0)` from 500 shows 24,080 gas in its receipt, but it fails with a limit under 28,880. WEIRD-4 recommends this call to revoke an approval.

- **Impact**: Fails closed. In the scanned ranges, more gas than the least always works. Contracts that make several deposits, approvals or transfers in one transaction with tight gas limits can run into it, and so can anyone who copies a gas limit from a receipt.
- **Verification Status**: `EVM-reproduced`: both tables on two EVMs. On one of them, also the rule for the extra of a call on 6,762 random calls, and the rule for receipts on 2,088 transactions. The bound below is `Lean-proved (Weth9Verify.Summary.gas_bound)`
- **Recommendation**: Take gas limits from `eth_estimateGas`, not from the gas used in a trace or receipt. A call that gets 82,278 gas never runs out of it, whatever the function and the recipient, unless it is under a STATICCALL. The base cost of the transaction comes on top. This bound ends with Glamsterdam, where a `transfer` to an account without WETH needs 125,182 gas (INACCURACY-10).

**Known quirks.** Q-1 and Q-4 to Q-6 of the threat model are confirmed as written; for example, transfers to the zero address and to WETH9 itself succeed. Q-2 and Q-3 need the corrections of INACCURACY-2 and INACCURACY-4; WEIRD-4 shows the worst cases of Q-2.

---

## 5. High-Priority Verification Checks (`[CHECK]`)

Ordered from highest risk to full system composition. All are proved. The theorem for `Spec/<Mod>.lean::<name>` is `Weth9Verify.Summary.<Mod>_<name>`, and its type is exactly the locked statement. `docs/PLAN.md` says how each proof works.

### `[CHECK-1]` (High) — The debit is stored before the payment, for any callee

- **Target**: `weth9` / `Spec/System.lean::i5_debits_before_paying`, `i5_writes_nothing_after_paying`, `i5_solvent_with_any_callee`; `Spec/Weth9.lean::f3_withdraw_effect`
- **Why it matters**: Rules out T-1. If the payment `0x0aa4` came before the debit `0x0a73`, only the 2,300-gas limit would still protect the contract, and I-5 forbids relying on it. A recipient with more gas could then take all ETH of WETH9.
- **Required Hypotheses**: `CallsWeth`. The three `i5_*` theorems hold for any runner of child messages. `f3_withdraw_effect` is about the EVM itself, and also needs `Deployed`. No bound on the callee's gas may be used. `i5_solvent_with_any_callee` also needs `SlotsApart users`, `Involves users`, `S + CALLVALUE <= B` at the start, and `KeepsSolvency`: the callee keeps WETH9 solvent. `Weth9Verify.Summary.i5_premises_have_a_witness` shows a withdrawal that meets all of these at once. `i1_solvency_preserved` proves solvency for every real run without that premise on the callee.
- **Status**: `Lean-proved`, all 4 obligations

### `[CHECK-2]` (High) — A failed payment always reverts the withdrawal

- **Target**: `weth9` / `Spec/Weth9.lean::f3_withdraw_follows_payment`, `f3_withdraw_rejects`
- **Why it matters**: Rules out T-4. It includes the two cases in which the EVM never starts the callee: too little ETH, and call depth 1,024.
- **Required Hypotheses**: `Deployed`, `HasCodes`, no value, not static, at least `AFFORDABLE_GAS`.
- **Status**: `Lean-proved`, both obligations

### `[CHECK-3]` (High) — Transfers check the right balance and the right allowance

- **Target**: `weth9` / `Spec/Weth9.lean::f5_transferFrom_effect`, `f5_transferFrom_rejects`, `f5_transferFrom_succeeds`, `f6_transfer_effect`, `f6_transfer_rejects`, `f6_transfer_succeeds`
- **Why it matters**: Rules out T-2, T-3 and T-5. `transfer` jumps into the body of `transferFrom`, so both depend on one piece of code.
- **Required Hypotheses**: None on collisions, except `balanceSlot src != allowanceSlot src caller` for the self-transfer claim.
- **Status**: `Lean-proved`, all 6 obligations

### `[CHECK-4]` (High) — `S <= B` in every reachable state

- **Target**: `weth9` / `Spec/System.lean::i1_base_case`, `i1_solvency_preserved`, `i1_solvency_during_run`, `i1_solvency_reachable`, `i2_exact_flow`, `i2_flow_by_function`
- **Why it matters**: This is the main asset of the contract. It must hold for arbitrary other contracts and nested calls.
- **Required Hypotheses**: Each theorem about a run assumes `SlotsApart users`, `FromOutside`, `RunWithin users`, and that WETH9 is deployed and solvent when the run starts (`SystemDeployed`, `Solvent users`). `i1_solvency_reachable` proves the last two for every reachable state. It also covers whole transactions, and what happens between them. For these it assumes `TransactionApart`, `KnownUsers` and `ProtocolStep` (section 6). `Weth9Verify.Summary.transaction_keeps_the_invariants` states I-1 and I-2 for one whole transaction, from any state in which WETH9 is deployed and solvent (INACCURACY-15). The equality in `i2_exact_flow` and the `-wad` in `i2_flow_by_function` also assume that no SELFDESTRUCT in the run has WETH9 as its beneficiary, not even one that fails (INACCURACY-14). The `-wad` assumes that no other call enters WETH9, too. In all these theorems, `S` is the sum over `users`. Reading it as the sum over all addresses needs one more assumption (section 6, second row).
- **Status**: `Lean-proved`, all 6 obligations. `i1_solvency_preserved` and `i1_solvency_reachable` needed the amendment of INACCURACY-8.

### `[CHECK-5]` (High) — No unauthorised debit, and writes stay in the ledger

- **Target**: `weth9` / `Spec/System.lean::i3_no_unauthorised_debit`, `i3_storage_confined`, `i4_allowance_integrity`, `i4_allowance_by_function`
- **Why it matters**: Extends the protection against T-3, T-5 and T-6 from single calls to whole runs. A call *takes effect* if it succeeds and no failure around it rolls it back. A balance falls only if a call that may debit it takes effect. An allowance changes only if an `approve` by the owner takes effect, or a `transferFrom` by the spender. The second kind never raises it, and never changes an unlimited one.
  - **Amounts:** for a whole run, these obligations do not say by how much. `Weth9Verify.Summary.ledger_is_trace` does: the ledger after a run is the ledger before it, changed by exactly the calls to WETH9 that take effect. Each counts once, in the order in which they start. Each passes the checks of its function on the ledger that the calls before it left, and has exactly the effect of its function. `i4_allowance_by_function` gives the exact allowance after one direct call that succeeds, other than `withdraw`.
  - **Whole transactions:** `Weth9Verify.Summary.transaction_keeps_the_invariants` says the same for them (INACCURACY-15).
- **Required Hypotheses**: As for a run in CHECK-4. In `i3_no_unauthorised_debit`, a call counts as a debit only if it asks for more than zero (INACCURACY-12). `i4_allowance_integrity` assumes that no `approve` by the owner for the spender takes effect, and its last part also that no `transferFrom` from the owner by the spender does.
- **Status**: `Lean-proved`, all 4 obligations, and `ledger_is_trace`. `i3_no_unauthorised_debit` and `i4_allowance_integrity` have had this form since the amendment of INACCURACY-13.

### `[CHECK-6]` (Medium) — No balance addition wraps

- **Target**: `weth9` / `Spec/System.lean::i6_no_overflow`
- **Why it matters**: `ADD 0x0486` and `ADD 0x0962` are unchecked. Safety follows only from CHECK-4.
- **Required Hypotheses**: As for a run in CHECK-4. `Weth9Verify.Summary.transaction_keeps_the_invariants` says the same for a whole transaction (INACCURACY-15).
- **Status**: `Lean-proved`

### `[CHECK-7]` (Medium) — Nobody can lock a holder out

- **Target**: `weth9` / `Spec/System.lean::i7_redeemable`, `i7_plain_account_redeems`, `i7_no_lockout`
- **Why it matters**: Rules out T-7, the only liveness threat.
- **Required Hypotheses**: WETH9 is deployed and solvent at the start.
  - **On the holder:** `i7_redeemable` and `i7_no_lockout` assume that it accepts 2,300 gas whichever accounts and slots are warm (`AcceptsPayment`). `i7_plain_account_redeems` assumes that it has no code and is no precompile; accounts with an EIP-7702 delegation have code (INACCURACY-4). `i7_redeemable_actual` and `i7_no_lockout_actual` assume neither: there, the payment decides (INACCURACY-11).
  - **On the run before the withdrawal:** `i7_no_lockout` and `i7_no_lockout_actual` assume that no call that may debit the holder (`MayDebit`) takes effect in it. A call may do so if it asks for more than zero and is a `withdraw` or `transfer` by the holder, or a `transferFrom` from the holder by itself or by a spender with a sufficient allowance. A stranger that calls WETH9 itself cannot make this false (INACCURACY-12). It may be able to make a contract send such a call, if that contract holds WETH or has an allowance from the holder. But the call counts only if it takes effect (INACCURACY-13).
  - **On a whole transaction before the withdrawal:** `Weth9Verify.Summary.transaction_keeps_the_invariants` says the same as `i7_no_lockout`, with the same assumptions (INACCURACY-15).
- **Status**: `Lean-proved`, all 3 obligations, and `i7_redeemable_actual` and `i7_no_lockout_actual`

### `[CHECK-8]` (Medium) — The simple functions and the common rules

- **Target**: `weth9` / `Spec/Weth9.lean::common_failure_changes_nothing`, `common_rejects_value`, `f1_deposit_effect`, `f1_deposit_succeeds`, `f2_fallback_effect`, `f2_fallback_succeeds`, `f4_approve_effect`, `f4_approve_succeeds`, `f7_words_effect`, `f7_strings_effect`, `f7_getters_succeed`
- **Why it matters**: Rules out T-8 and fixes the dispatcher. The success claims, except the one for the getters, exclude static calls (INACCURACY-1).
- **Required Hypotheses**: `MetadataIntact` slots for the two string getters.
- **Status**: `Lean-proved`, all 11 obligations

### `[CHECK-9]` (Low) — The right code, and specs that are not vacuous

- **Target**: `weth9` / `Spec/System.lean::i1_documented_runtime`, `NonVacuousWitnesses`
- **Why it matters**: Ties every proof to the code hash in `docs/SPEC.md`, and shows that the premises about runs can hold together (section 6, last paragraph).
- **Required Hypotheses**: None.
- **Status**: `Lean-proved`, both obligations. As a control, one-byte changes of the code were tried on copies: four in the mapping phase, and two in round 02 (`0x0a6d` `SUB` → `ADD`, `0x070b` `EQ` → `LT`). The kernel rejected each one.

---

## 6. What the proofs assume

For the 39 obligations, every hypothesis is written in the locked statement. None was added in a proof. `Summary.lean` exports nine more theorems and writes out their statements in full. "The transaction theorems" are `transaction_is_one_run` and `transaction_keeps_the_invariants`. The second row is not a hypothesis: it is needed only to read the results as statements about all addresses.

| Assumption | Name in Lean | Needed by | Remark |
|---|---|---|---|
| The accounts that take part have ledger entries in different storage slots, none of them slot 0, 1 or 2 | `SlotsApart` | All of I-1 to I-7, except `i1_documented_runtime`, `i5_debits_before_paying` and `i5_writes_nothing_after_paying`; `ledger_is_trace`; the transaction theorems | Rests on Keccak-256 (INACCURACY-9). For a self-transfer, `f5_transferFrom_effect` assumes the same of two slots. |
| No other address has its balance in the slot of such an entry, or in slot 0, 1 or 2 | None, as no theorem has this premise | Reading the sum over `users` as `S`, the sum over all addresses | Rests on Keccak-256 (INACCURACY-9). `i1_solvency_reachable` proves that every other slot is zero (`CoversLedger`). |
| Nobody finds another code with the hash of WETH9's code | `NoCollision` in `RunWithin`; `TransactionApart` | Every theorem about a whole run or transaction | Rests on Keccak-256. EthLib stores code by its hash. |
| `users` names every account that takes part | `RunWithin`, `KnownUsers`, `Involves` | The same, and `i5_solvent_with_any_callee` | No restriction: every finite history has such a list |
| WETH9 is deployed and solvent when the run or transaction starts | `SystemDeployed` and `Solvent`, both in `Admissible` | `i1_solvency_preserved`, `i1_solvency_during_run`, all of I-2, I-3, I-4, I-6 and I-7, `ledger_is_trace`, and the transaction theorems | Proved for every state of `i1_solvency_reachable`. The theorems in `Spec/Weth9.lean` need only the deployment (`Deployed`), not solvency. On mainnet, check it at a block of a fork that the proofs cover (INACCURACY-10). It matters: from `balanceOf[A] = 2^256-1`, a deposit of 1 wei by `A` wraps that balance to 0 (`ADD 0x0486`), against I-3 and I-6. |
| The callee keeps WETH9 solvent, and `S + CALLVALUE <= B` at the start | `KeepsSolvency` | `i5_solvent_with_any_callee` | Both can hold (`i5_premises_have_a_witness`). `i1_solvency_preserved` needs no premise on the callee. |
| The constructor left the documented metadata, and nothing else, in storage | `FreshlyDeployed`, `MetadataIntact` | `i1_base_case`, `i1_solvency_reachable`; for the metadata also `f7_strings_effect`, the string part of `f7_getters_succeed`, and `gas_bound` | The constructor is out of scope. The operator has read slots 0 to 2 on mainnet, and they match (INACCURACY-6). |
| Between transactions, the protocol keeps WETH9's code and storage and never lowers its balance | `ProtocolStep` | `i1_solvency_reachable` | A future fork could break this |
| The state knows the code of every account | `HasCodes` | Liveness only: `f3_withdraw_follows_payment`, `i7_redeemable`, `i7_no_lockout`, `i7_redeemable_actual`, `i7_no_lockout_actual`, I-7 in `transaction_keeps_the_invariants`, and `gas_bound` | True of a full node |
| The recipient accepts the payment whichever accounts and slots are warm | `AcceptsPayment` | `i7_redeemable`, `i7_no_lockout`, and I-7 in `transaction_keeps_the_invariants` | Stronger than I-7 in `docs/SPEC.md`: a recipient that accepts only when something is warm is not covered. `i7_redeemable_actual` and `i7_no_lockout_actual` do without it (INACCURACY-11). |
| Before the withdrawal, no call that may debit the holder by more than zero takes effect in the run or transaction | `MayDebit`, `Effective` | `i7_no_lockout`, `i7_no_lockout_actual`, and I-7 in `transaction_keeps_the_invariants` | Only the holder, or a spender with an allowance from it, can send such a call (INACCURACY-12), and one that is rolled back does not count (INACCURACY-13). One that takes effect may have spent the balance. |
| In the run or transaction, no `approve` by the owner for the spender takes effect; for "does not change at all", also no `transferFrom` from the owner by the spender | `Approves`, `Spends`, `Effective` | `i4_allowance_integrity`, and I-4 in `transaction_keeps_the_invariants` | Only the owner, or that spender, can send such a call, and one that is rolled back does not count (INACCURACY-13). |
| In the run or transaction, no SELFDESTRUCT has WETH9 as its beneficiary. For a transaction, WETH9 is not the fee recipient either. | `ForcesEther`, `env.coinbase ≠ WETH` | The equality in `i2_exact_flow`, the `-wad` of `i2_flow_by_function`, and the equality of I-2 in `transaction_keeps_the_invariants`. For the equalities about ETH in `transaction_is_one_run`, the second part is enough. | Any code that is called can make the first part false, even with a SELFDESTRUCT that fails or is rolled back. `i2_exact_flow` and `transaction_keeps_the_invariants` then say only that `B - S` does not fall (INACCURACY-14). |
| During a withdrawal, no other call enters WETH9 | `EntersWeth` | The `-wad` of `i2_flow_by_function` | Only the recipient, or code that it calls, can make this false, even with a call that is rolled back. `i2_exact_flow` covers these withdrawals too (INACCURACY-5). |
| Enough gas, a funded sender, and less than 2^256 wei in the world (A-2) | `Runnable` | Theorems that say that a call succeeds or reverts | The gas is at most 8,388,608, half of what one transaction may use |
| The rules of Fusaka apply | `TARGET_FORK` | Everything, except `i1_documented_runtime`, `i1_base_case` and `all_pinned_code_sizes` | Mainnet has left this fork (INACCURACY-10) |
| EthLib models the EVM correctly | commit `ec6013cb` | Everything | A second EVM, written independently, gives the same results in the cases tried |

The table leaves out premises that exclude no real call: WETH9 does not send the outer message, a message that runs at WETH9 is an ordinary call, a creation names no account whose code runs (INACCURACY-8), and no simulation has moved a precompile (all in `FromOutside`); calldata is shorter than 2^256 bytes; a message has less than 2^256 gas (in `Runnable`); and for I-7, the call depth is below 1,024. The claims that a call succeeds also exclude a STATICCALL, except those for the getters (INACCURACY-1). They exclude ETH sent to a function that is not payable too; `common_rejects_value` covers that case. Nor does the table say what a theorem is about. INACCURACY-15 lists which theorems are about one call, one run or whole transactions. Some cover only certain calls: for example, `i4_allowance_by_function` leaves out `withdraw`, and `i7_plain_account_redeems` is only about holders that have no code and are no precompile. The transaction theorems are about transactions that a block may include (`checkInclusion`). The theorems about what a call or a transaction does also assume that EthLib's run gives a result. Every transaction that a block may include has one, if the state holds the code of every account, the world has less than 2^256 wei, and the numbers of the block fit in 256 bits (proved in `rounds/round-07/evidence/Audit06.lean`).

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. The premises about runs can hold together: `Weth9Verify.Summary.System_NonVacuousWitnesses` gives two concrete withdrawals that meet `Admissible`, `HasCodes`, `MetadataIntact` and `Runnable` at once. The recipient of the first also meets `AcceptsPayment`. That of the second rejects the payment, and the withdrawal reverts. The premise of `i7_no_lockout`, that no call that may debit the holder takes effect, fails in the first, because the withdrawal itself is such a call. It holds in the second, where no call takes effect, and in every run without a call to WETH9 (all three proved in `rounds/round-11/evidence/Extra.lean`).

The premise `KeepsSolvency` of `i5_solvent_with_any_callee` can hold too. In every admissible run that starts with a call to WETH9, the callee of the payment meets it (`real_callees_keep_solvency` in `Weth9Verify/Proofs/Exec/Callee.lean`), and `i5_premises_have_a_witness` gives one withdrawal that meets all premises of that theorem at once.

`System_i1_base_case` proves that a fresh deployment exists. For whole transactions, two signed ones that meet every premise of `Reachable.transaction` were run on EthLib (`rounds/round-10/audit.md`, appendix A). So they also meet the premises of the transaction theorems. The audit of round 03 proves in a scratch file (its appendix B) that `TransactionApart` excludes only transactions that themselves set or output another code with the hash of WETH9's code.
