# Bytecode Audit & Verification Findings: `aave-v3-ethereum`

> **Verdict / Current Phase**: `PROVED` (97 of 97 locked statements) | **Contracts**: `2` | **Fork**: `fusaka` | **Package**: `AaveV3EthereumVerify`
>
> All findings below are derived strictly from the pinned EVM runtime bytecodes (`data/*.runtime.hex`, `docs/disasm/*.disasm.txt`), treating bytecode — never docs or Solidity source — as ground truth.

---

## 1. Executive Summary

**No security bug found** in the proxy or in the Pool's own code.

**All 97 locked statements are proved in Lean**: 14 about the proxy, 72 about the implementation and 11 about both together. `AaveV3EthereumVerify/Summary.lean`
exports each of them as `<Mod>_<name>`, and `Test/Axioms.lean` shows that they use only the three allowed axioms.
They cover who may upgrade, the reentrancy flag, the role checks, the accounts that each library call names, every storage write of the Pool's own code, the targets of all calls, the refusal of badly
encoded calls, and what each of the 69 functions of the implementation does. Some speak about whole runs with any callees at any depth: who can write the Pool's storage,
whose code can run on it, and that no guarded function is entered twice.
The safety statements about one contract hold for every sender, every calldata below 2^255 bytes, any gas and any callee, with a few exceptions. The main ones:

- That `G` stays set holds only if the callees leave it alone (`i7_flag_held_at_calls`, and for whole runs `flag_stays_set`, `flag_held_during_calls` and `flag_balanced`). In the Pool, only the five libraries or code that the admin installs could change it. A real run can meet this condition, even one in which a library calls back into the Pool: `extra_premises_hold_together` proves it.
- That only the admin changes the implementation holds only while there is one (`[INACCURACY-13]`).
- What `multicall` and `configureEModeCategory` do is not stated for offsets of 2^255 or more (`PointsBack`). `[WEIRD-3]` and `[WEIRD-14]` have what the code does with them.

`docs/SPEC_DEVIATIONS.md`, section 2, lists every condition of every statement, and what the statements leave open.

**What this does not cover**

- The lending logic (health factors, interest accrual, liquidation limits, flash-loan repayment) is in five libraries that are not enrolled. The proofs say what the Pool passes to them, not what they do with it.
- No statement says that a failed call leaves no logs (`docs/SPEC.md:54`). The EVM sees to that itself: the caller drops the logs of a failed call, and so does the transaction (`docs/SPEC_DEVIATIONS.md`, 2.5).
- The proofs start from a state. The operator of this run read most of it from the chain on 1 January 2027: both codes, the implementation slot, the revision, the eMode labels and the last updates of the reserves were as assumed. This is outside evidence, for two blocks only.
  Two points are open here (`[CHECK-13]`). One is whether the libraries leave `G` alone: the operator reports draft proofs about it in another project, which nobody here has checked. The other is small: a few bytes in the storage were not read, such as those of the position managers. In tests it made no difference what they hold.
- The rest is in `docs/PLAN.md`, section 8.

**The specification is no longer purely blind.** Its author never saw the bytecode, but the specification was tested against it and then corrected twice (`docs/SPEC_AMENDMENTS.md`). Before that, 17 of the 97
statements were false. `[INACCURACY-1]`, `[INACCURACY-2]`, `[INACCURACY-8]` and `[INACCURACY-9]` tell why.

**To be corrected**: fourteen places in `docs/SPEC.md` and `docs/THREAT_MODEL.md` say something that the bytecode does not do. `docs/SPEC_DEVIATIONS.md` lists them, with the right text.

### Counts by Category & Severity

| Category | Critical | High | Medium | Low | Info | Total |
|---|---:|---:|---:|---:|---:|---:|
| `[BUG]` Security / Soundness Vulnerability | 0 | 0 | 0 | 0 | 0 | **0** |
| `[INACCURACY]` Spec / Doc / ABI Mismatch | 0 | 0 | 0 | 13 | 0 | **13** |
| `[WEIRD]` Unexpected Bytecode Behavior / Quirk | 0 | 0 | 0 | 3 | 14 | **17** |
| `[CHECK]` Open Proof Obligation / Risky Boundary | 0 | 8 | 5 | 3 | 0 | **16** |

The table counts all cards, also the settled ones. `[INACCURACY-8]` and `[INACCURACY-9]` are settled: they were about Lean statements that have been corrected. 14 of the 16 checks are
proved. Open are two points of `[CHECK-13]`, which need the code of the libraries and the chain, and a part of `[CHECK-16]`.

### Quick-Scan Index

| ID | Category | Severity | Contract(s) | Summary (1 line) | Proof Status |
|---|---|---|---|---|---|
| `[INACCURACY-1]` | INACCURACY | Low | `aave_pool_eth_impl` | `flashLoan` cuts dirty asset words to 160 bits instead of reverting | Lean-proved |
| `[INACCURACY-2]` | INACCURACY | Low | `aave_pool_eth_impl` | A call that meets a library without code can also run out of gas; the SPEC names only a revert | EVM-reproduced |
| `[INACCURACY-3]` | INACCURACY | Low | `aave_pool_eth_impl` | `initialize` also passes on an account without code and while `initializing` is set | EVM-reproduced |
| `[INACCURACY-4]` | INACCURACY | Low | `aave_pool_eth_impl` | `MAP.md` and `Dispatch.lean` list 68 functions; `liquidationCall` is missing | EVM-reproduced |
| `[INACCURACY-5]` | INACCURACY | Low | `aave_pool_eth_impl` | `MAP.md` counts `INVALID` and 32 data bytes as code | Opcode-traced |
| `[INACCURACY-6]` | INACCURACY | Low | `aave_pool_eth` | The proxy admin can use the Pool with an "upgrade" to the present implementation | EVM-reproduced |
| `[INACCURACY-7]` | INACCURACY | Low | `aave_pool_eth`, `aave_pool_eth_impl` | Callee table, F-2 and the configurator row each miss an entry | EVM-reproduced |
| `[INACCURACY-8]` | INACCURACY | Low | `aave_pool_eth_impl` | Settled: the first Lean rule for calls took a code of 2^256 bytes for no code | Opcode-traced; corrected and Lean-proved |
| `[INACCURACY-9]` | INACCURACY | Low | `aave_pool_eth_impl` | Settled: the first liveness claim for `flashLoan` forgot an ACL manager that burns its gas | EVM-reproduced; corrected and Lean-proved |
| `[INACCURACY-10]` | INACCURACY | Low | `aave_pool_eth_impl` | The interest polynomial can overflow, at rates that no market has; the debt view then reverts | EVM-reproduced |
| `[INACCURACY-11]` | INACCURACY | Low | `aave_pool_eth_impl` | In one batch, the configurator can raise a limit, use it and put it back | EVM-reproduced |
| `[INACCURACY-12]` | INACCURACY | Low | `aave_pool_eth` | The proxy's `initialize` checks only the low 160 bits of the implementation slot | EVM-reproduced |
| `[INACCURACY-13]` | INACCURACY | Low | `aave_pool_eth`, `aave_pool_eth_impl` | I-1 and I-4 each lack an exception: an empty implementation slot, and the reentrancy flag | EVM-reproduced |
| `[WEIRD-1]` | WEIRD | Low | `aave_pool_eth_impl` | Views answer while `G` is set and can show half-updated data | EVM-reproduced |
| `[WEIRD-2]` | WEIRD | Low | `aave_pool_eth` | `upgradeToAndCall(newPool, "")` always reverts; the reason of any failure is dropped | EVM-reproduced |
| `[WEIRD-3]` | WEIRD | Low | `aave_pool_eth_impl` | Signed offsets: an element of `multicall` may lie before the array | EVM-reproduced |
| `[WEIRD-4]` | WEIRD | Info | `aave_pool_eth` | `upgradeTo` accepts an account that has only an EIP-7702 delegation | EVM-reproduced |
| `[WEIRD-5]` | WEIRD | Info | `aave_pool_eth_impl` | Library calls with a return value have no code check before the call | EVM-reproduced |
| `[WEIRD-6]` | WEIRD | Info | `aave_pool_eth_impl` | `repayWithPermit` calls `permit` before it rejects a bad mode | EVM-reproduced |
| `[WEIRD-7]` | WEIRD | Info | `aave_pool_eth_impl` | `configureEModeCategory` checks each member just before it stores it | EVM-reproduced |
| `[WEIRD-8]` | WEIRD | Info | `aave_pool_eth` | Admin arguments are decoded before the caller is checked | EVM-reproduced |
| `[WEIRD-9]` | WEIRD | Info | `aave_pool_eth_impl` | Anyone could initialise a bare implementation that is at revision 0 | EVM-reproduced |
| `[WEIRD-10]` | WEIRD | Info | `aave_pool_eth_impl` | The zero address counts as listed while the reserve list is empty | EVM-reproduced |
| `[WEIRD-11]` | WEIRD | Info | `aave_pool_eth_impl` | `getReserveData` reverts if the provider does not answer | EVM-reproduced |
| `[WEIRD-12]` | WEIRD | Info | `aave_pool_eth`, `aave_pool_eth_impl` | Extra bytes, shared arrays and odd padding are accepted | EVM-reproduced |
| `[WEIRD-13]` | WEIRD | Info | `aave_pool_eth`, `aave_pool_eth_impl` | 89 dead instructions in the implementation, four dead blocks in the proxy | EVM-reproduced |
| `[WEIRD-14]` | WEIRD | Info | `aave_pool_eth_impl` | The label offset may lead outside of the calldata; the label is then empty | EVM-reproduced |
| `[WEIRD-15]` | WEIRD | Info | `aave_pool_eth_impl` | `flashLoan` does not compare its arrays and takes any mode | EVM-reproduced |
| `[WEIRD-16]` | WEIRD | Info | `aave_pool_eth` | The proxy accepts its own address as implementation | EVM-reproduced |
| `[WEIRD-17]` | WEIRD | Info | `aave_pool_eth_impl` | For an asset that is not listed, views answer 0 and most functions go on to their library | EVM-reproduced |
| `[CHECK-1]` | CHECK | High | `aave_pool_eth_impl` | What the library gets if an asset of `flashLoan` is no address | Lean-proved |
| `[CHECK-2]` | CHECK | High | `aave_pool_eth_impl` | Calls of accounts without code never succeed where code is needed | Lean-proved |
| `[CHECK-3]` | CHECK | High | `aave_pool_eth_impl` | `flashLoan` gets to its end with enough gas | Lean-proved |
| `[CHECK-4]` | CHECK | High | `aave_pool_eth_impl` | No guarded function runs twice at once | Lean-proved; for whole runs under A-1 |
| `[CHECK-5]` | CHECK | High | `aave_pool_eth_impl` | Every library call names the right accounts | Lean-proved |
| `[CHECK-6]` | CHECK | High | `aave_pool_eth_impl` | No storage write and no library call before the role check | Lean-proved |
| `[CHECK-7]` | CHECK | High | `aave_pool_eth` | Only the admin changes the implementation | Lean-proved; for whole runs under A-1 |
| `[CHECK-8]` | CHECK | High | `aave_pool_eth`, `aave_pool_eth_impl` | `initialize` is locked for good | Lean-proved |
| `[CHECK-9]` | CHECK | Medium | `aave_pool_eth_impl` | A batch does what its elements do | Lean-proved |
| `[CHECK-10]` | CHECK | Medium | `aave_pool_eth_impl` | An eMode category is stored completely | Lean-proved; that unused words of the old label become zero is only EVM-reproduced |
| `[CHECK-11]` | CHECK | Medium | `aave_pool_eth`, `aave_pool_eth_impl` | Proxy and implementation compose | Lean-proved |
| `[CHECK-12]` | CHECK | Medium | `aave_pool_eth`, `aave_pool_eth_impl` | Sizes that no machine can hold | Lean-proved |
| `[CHECK-13]` | CHECK | Medium | `aave_pool_eth`, `aave_pool_eth_impl` | Facts about the chain that the bytecode cannot show | Read from the chain by the operator; open are the flag `G` in the libraries and a few bytes of the storage |
| `[CHECK-14]` | CHECK | Low | `aave_pool_eth_impl` | Interest views compute the documented formula | Lean-proved |
| `[CHECK-15]` | CHECK | Low | `aave_pool_eth`, `aave_pool_eth_impl` | The statements are not empty | Lean-proved |
| `[CHECK-16]` | CHECK | Low | `aave_pool_eth`, `aave_pool_eth_impl` | Calls of the Pool whose library uses a lot of gas | Lean-proved for all but three functions |

"Cases" E1 to E18 in the cards are single runs with full calldata in `../rounds/mapper-prototypes/results/edge.txt`. The runs of round 2 (`[INACCURACY-10]` to `[INACCURACY-12]`, `[WEIRD-14]`, and
the padding in `[WEIRD-12]`) are in `../rounds/round-02/results/aud.txt`, those of round 3 (`[INACCURACY-9]`, `[INACCURACY-13]`) in `../rounds/round-03/results/aud3.txt`, those of round 4 (`[WEIRD-15]`, the delegation to an address without code in `[WEIRD-4]`, the old labels of `[CHECK-10]`) in `../rounds/round-04/results/aud4.txt`, and those of round 5 (`[WEIRD-16]`, `[WEIRD-17]`, the unread bytes of `[CHECK-13]`) in `../rounds/round-05/results/aud5.txt`. Theorem names in the cards are those in `AaveV3EthereumVerify.Summary`.

---

## 2. Security Vulnerabilities (`[BUG]`)

_Use one uniform card per confirmed or suspected bug. If none found, state clearly which threat-model attack classes were checked and cleared._

**No bug found.** Every threat of `docs/THREAT_MODEL.md` was attacked on the bytecode. "Cleared" means: read in the disassembly, no counterexample
in the runs, and proved in Lean as far as the row says. The names in the rows are those of the locked statements; `Summary.lean` has each as `<Mod>_<name>`.

| Threat | Result | What was checked |
|---|---|---|
| T-1 Unauthorised upgrade | cleared | The proxy has one `SSTORE` (`0x591`). A caller other than the admin never reaches it while an implementation is set (without one: `[INACCURACY-13]`). **Proved in Lean** for the proxy, for every sender, calldata and amount of gas (`i1_upgrade_authority`), and for whole runs: in any run, at any depth, only the two pinned codes and code that is not enrolled (the libraries, or what the admin installs) write the Pool's storage (`pool_writers`), and no stranger gets code of their own to run there (`pool_code`, `[CHECK-7]`). |
| T-2 Re-initialisation | cleared for the live Pool | `initialize` reverts at revision 12 (`0x3454`), and the proxy's own `initialize` reverts at `0x314` (**proved in Lean**, `f3_initialize_rejected`). **Proved in Lean** for the implementation too: `i3_initialize_locked`. Exceptions that the live Pool cannot reach: two in `[INACCURACY-3]`, one in `[INACCURACY-12]`. The bare implementation is locked in the same way, as long as it is at revision 12: `[CHECK-13]`. |
| T-3 Wrong account debited | cleared | `withdraw` and `repayWithATokens` always name the caller and the caller's own configuration slot. **Proved in Lean** for every calldata, also a malformed one, and for every function but `multicall`, whose elements are messages of the same caller: no library is told of another caller (`i5_caller_is_named`), and the three library functions that change the position of a user without asking get the caller, or a user who has made the caller a position manager (`i5_user_consents`). |
| T-4 Wrong eMode or configuration slot | cleared | `borrow` passes both of `onBehalfOf`; `liquidationCall` passes the eMode of the borrower; `finalizeTransfer` that of `from`. **Proved in Lean** for all three (`f10_borrow`, `f12_liquidation_call`, `f9_finalize_transfer`). |
| T-5 Sender spoofing in batches | cleared | `multicall` uses `DELEGATECALL` (`0x3ca4`) to its own address, so the sender stays the same, also through the proxy. **Proved in Lean** (`pool_batch`). If one element fails, the whole batch is undone, for any calldata (`multicall_undone_if_one_fails`). |
| T-6 Configuration by a stranger | cleared | In all 11 configurator functions the question to the provider (`0x3b7e`) comes before the first storage write and the first library call. Only the flag `G` is set before it (`[INACCURACY-13]`). **Proved in Lean** for every calldata and any answer of the provider (`i4_role_gating`), with the full list of what the Pool's own code writes (`i8_direct_write_set`). What the configurator itself can do in one call: `[INACCURACY-11]`. |
| T-7 Forged transfer hook | cleared | The caller must equal the aToken in storage (`0x105e`). For an unlisted asset that is the zero address, which cannot call. **Proved in Lean** (`f9_finalize_transfer`). |
| T-8 Reentrancy | cleared | From 55 call sites the callee called 75 function variants: directly, through a second contract, on the bare implementation, or as a library with the identity of the Pool. That makes 15,450 runs. While `G` is set, every guarded function, both flash loans and `rescueTokens` revert. **Proved in Lean**: these 30 functions refuse to run while `G` is 1 (`i7_reentry_rejected`), and the 27 guarded ones hold `G` at each of their calls, as long as their earlier callees left it set (`i7_flag_held_at_calls`). Also for whole runs: in every frame that such a call leads to, at any depth, `G` is set and none of these functions succeeds (`flag_held_during_calls`), if the libraries leave `G` alone (A-1). What is written before and after each call: `docs/LAYOUT.md`, 3.5. One side effect: `[WEIRD-1]`. |
| T-9 Position-manager escalation | cleared | Only `u` can set `PM[u][m]`, and only `u` or `m` can clear it. The role opens exactly two functions. **Proved in Lean** for the functions that change the role and the two that ask for it (`f6_position_managers`, `f13_collateral_flag`, `f14_user_emode`, `i5_user_consents`). |
| T-10 Fee waiver abuse | cleared | `isFlashBorrower` is asked about the caller only. `flashLoanSimple` has no waiver. **Proved in Lean**: the question names the caller (`i9_outgoing_calls`), and so does the input of both functions of the flash-loan library (`i5_caller_is_named`). `f15_flash_loan` says that the library gets the answer to this question, and with `f16_flash_loan_simple` that it gets the stored premium. |
| T-11 Permit misuse | cleared | The owner is always the caller and the spender the Pool. A failing `permit` changes nothing in the library call that follows. **Proved in Lean**: the first in `i9_outgoing_calls`, the second in `i10_failed_permit_changes_nothing`. |
| T-12 Library argument corruption | cleared | In every run each library call was compared byte by byte with the reference script in `Spec/PoolModel.lean`. **Proved in Lean** for all 24 functions that call a library (`f7` to `f19`, `f21`, `f23`, `f26`). |
| T-13 Direct token call | cleared | The only `CALL` instructions are the two `permit` calls (`0x0e6f`, `0x36f9`), with a fixed selector and no ether. **Proved in Lean** (`i9_outgoing_calls`). |

A plain account and the same account with forwarding code got the same results in 166 pairs of runs. Health factors, interest accrual and flash-loan
repayment are in the libraries, which are not enrolled, so nothing here speaks about them.

---

## 3. Spec, Documentation & ABI Inaccuracies (`[INACCURACY]`)

_Any mismatch between `docs/SPEC.md`, `docs/THREAT_MODEL.md`, ABI docs, claimed constants, storage layout, revert conditions, return values, or gas claims and the actual deployed bytecode._

### `[INACCURACY-1]` (Low) — `flashLoan` accepts asset words that are not addresses

- **TL;DR**: The SPEC says that badly encoded arguments revert. `flashLoan` does not check the words of `assets`: it cuts each one to 160 bits and goes on.
- **Where**: `aave_pool_eth_impl` · PCs `0x4800` and `0x470d` (decoder), `CALLDATACOPY` `0x2c31`, `AND` `0x526f` · `docs/SPEC.md:54`
- **Spec / Doc Claim**: "badly encoded arguments revert". The first Lean specification said the same for `flashLoan` (`flash_loan_checks_assets`). Correction 1 removed that statement.
- **Actual Bytecode**: `flashLoan(USER, [2^160 | ASSET], [5], [0], USER, "", 0)` succeeds, and the library gets the clean `ASSET` (case E18). The decoder checks only offsets, lengths and bounds. `mintToTreasury` does check each word (`0x5158`) and reverts.
- **Impact**: No risk to funds: the caller chose the word, and the library sees a clean address. But a tool that decodes the calldata strictly will reject or hide a call that the Pool executes.
- **Verification Status**: `Lean-proved (AaveV3EthereumVerify.Summary.extra_flash_loan_takes_an_unclean_asset)`: a transaction to the Pool with this calldata succeeds, with small test contracts in place of the provider, the ACL manager and the library. `AavePoolEthImpl_f15_flash_loan` says what every such call does.
- **Recommendation**: In SPEC line 54, use the text in `docs/SPEC_DEVIATIONS.md`, row 3. It also names the exceptions of `[WEIRD-3]`, `[WEIRD-12]` and `[WEIRD-14]`.

### `[INACCURACY-2]` (Low) — A call that meets a library without code does not always revert

- **TL;DR**: The SPEC says that a library address without code makes the call revert. With just too little gas the run ends out of gas instead. The first Lean specification had the same mistake, and eight of its statements were false.
- **Where**: `aave_pool_eth_impl` · `DELEGATECALL` `0x15a8`, `0x1c99`, `0x38b1`, `0x2947`, `0x24e2`, `0x3388`, `0x3ca4` · `docs/SPEC.md:36` · `Spec/Run.lean:470` (`Follows.noCodeReply`, corrected)
- **Spec / Doc Claim**: "A library address without code makes the call revert."
- **Actual Bytecode**: These calls have no `EXTCODESIZE` check before them. The code notices the empty reply only 141 to 360 gas later, and can run out in between. Example: `withdraw` with a SupplyLogic without code ends out of gas for 9,503 to 9,643 gas, and reverts at `0x4de6` from 9,644 gas on. `docs/SPEC_AMENDMENTS.md` has the gas range for each function (first correction, section 2).
- **Impact**: None on chain: the call fails either way and changes nothing.
- **Verification Status**: `EVM-reproduced`. Since correction 1 the rule allows both endings, and the eight statements are `Lean-proved` (`[CHECK-2]`).
- **Recommendation**: In SPEC line 36 write "… makes the call revert or run out of gas."

### `[INACCURACY-3]` (Low) — `initialize` has two ways past its revision check that the documents miss

- **TL;DR**: The documents say that `initialize` always reverts from revision 12 on. It does not if the account has no code, or while an initialisation is running.
- **Where**: `aave_pool_eth_impl` · PCs `0x33cf`–`0x34d5` · `SLOAD` `0x33d2`, `0x33ea` · `EXTCODESIZE` `0x33e0` · `docs/SPEC.md:64`, `docs/SPEC.md:105`
- **Spec / Doc Claim**: F-4 names only "revision below 12" and "`initializing` is true", with the effect `lastInitializedRevision = 12`. I-3: "Once it is at least 12, F-4 always reverts" and the revision "never decreases".
- **Actual Bytecode**: The check also passes if `EXTCODESIZE(ADDRESS)` is 0, as in a constructor. There, revision 13 went **down** to 12 (case E3). While `initializing` is 1 the call succeeds but writes nothing, so revision 0 stays 0 (E4), and it succeeds at revision 12 too (E4b).
- **Impact**: None for the live Pool: it has code, and `initializing` is never left set, because `initialize` calls nobody. The locked Lean statement (`AavePoolEthImpl_i3_initialize_locked`) asks for both conditions. Only the prose is wrong.
- **Verification Status**: `EVM-reproduced`. `AavePoolEthImpl_f4_initialize` also covers the time while `initializing` is set. But it leaves open whether the revision then becomes 12 or stays, and from revision 12 on even whether the call succeeds (`docs/SPEC_DEVIATIONS.md`, 2.5).
- **Recommendation**: Add both cases to F-4, and "for an account with code, outside of an initialisation" to I-3.

### `[INACCURACY-4]` (Low) — The generated map and dispatch proofs leave out `liquidationCall`

- **TL;DR**: `docs/MAP.md` lists 68 functions of the implementation. There are 69: `liquidationCall` is missing, and so is its dispatch lemma.
- **Where**: `aave_pool_eth_impl` · PC `0x03cb` (`PUSH3 a718a9`), entry `0x03f9` · `docs/MAP.md`, `Proofs/Dispatch.lean`, `Test/Axioms.lean`, `docs/SPEC.md:208`
- **Spec / Doc Claim**: MAP: 68 selectors. SPEC, Appendix A: `0x00a718a9` occurs "as a `PUSH` immediate", in code "yes".
- **Actual Bytecode**: The selector starts with a zero byte, so the compiler pushes only three bytes. A scan for `PUSH4` misses it. The value `00a718a9` is nowhere in the code.
- **Impact**: Whoever plans proofs or tests from the map skips liquidations, one of the riskiest functions. The proofs here do not use the map: `Proofs/Pool/` has the tree of all 69 functions, and `AavePoolEthImpl_f12_liquidation_call` is proved.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: Let the generator scan for `PUSH1` to `PUSH4` before `EQ`, and add the missing lemma. In SPEC line 208 write "no", which the text above that table already explains.

### `[INACCURACY-5]` (Low) — The generated map counts 32 data bytes as code

- **TL;DR**: The map says that the first 21,802 bytes of the implementation are executable. The last 33 of them are an `INVALID` and the slot number of `G`.
- **Where**: `aave_pool_eth_impl` · `INVALID` `0x5509`, data `0x550a`–`0x5529` · `docs/MAP.md`
- **Spec / Doc Claim**: MAP: "Executable region: 21802 bytes", 14,451 instructions.
- **Actual Bytecode**: The code ends at `0x5508` after 14,442 instructions. The data is read with `CODECOPY` (`0x3ad0` and five other places) and never executed.
- **Impact**: Instruction counts are slightly too high, and a disassembly of the data shows opcodes that do not exist.
- **Verification Status**: `Opcode-traced`
- **Recommendation**: End the region at `0x5509`.

### `[INACCURACY-6]` (Low) — The proxy admin can use the Pool through the proxy

- **TL;DR**: The threat model says that the proxy admin must never be able to use the Pool through the proxy. It can, with an "upgrade" to the present implementation.
- **Where**: `aave_pool_eth` · `DELEGATECALL` `0x205` · `docs/THREAT_MODEL.md`, table of actors, last row
- **Spec / Doc Claim**: Proxy admin, "Must never be able to do": "Use the Pool through the proxy".
- **Actual Bytecode**: `upgradeToAndCall(present implementation, approvePositionManager(USER, true))` from the admin succeeds and sets `PM[admin][USER]` (case E8). The same call without the detour reverts at `0x56e` (E8b).
- **Impact**: No new power: the admin can install any code anyway. I-2 of the SPEC is still right, because it speaks only of the fallback.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: Write "Use the Pool through the fallback of the proxy".

### `[INACCURACY-7]` (Low) — Three lists in the documents are incomplete

- **TL;DR**: The SPEC leaves out two calls to code that is not enrolled and one exception to delegation. The threat model leaves out two functions of the configurator.
- **Where**: `aave_pool_eth` and `aave_pool_eth_impl` · `DELEGATECALL` `0x205`, `0x3b1` · `docs/SPEC.md:24`–`34`, `docs/SPEC.md:59`, `docs/THREAT_MODEL.md`, row "Pool configurator"
- **Spec / Doc Claim**: "The un-enrolled callees of the enrolled bytes are: …". F-2: from anyone but the admin "all calldata … is delegated unchanged". The configurator can "Set configuration, eModes, premium, new reserves, grace periods".
- **Actual Bytecode**: The proxy also calls the new implementation (`0x205`, `0x3b1`). `initialize(address,bytes)` is never delegated: it reverts in the proxy at `0x314`. The configurator can also call `syncIndexesState` and `syncRatesState`.
- **Impact**: A reader may think that an upgrade runs no foreign code. F-3 and F-23 give the missing facts elsewhere.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: Add the three missing entries; the texts are in `docs/SPEC_DEVIATIONS.md`.

### `[INACCURACY-8]` (Low) — Settled: the first Lean rule for calls took a code of 2^256 bytes for no code

- **TL;DR**: The first rule counted the size of a code modulo 2^256. Eight calls of the implementation never ask for that size, so they succeed against a code of exactly 2^256 bytes, which the rule did not allow. Seven more statements were false, but only for a state that no chain can have. Correction 1 repaired the rule.
- **Where**: `aave_pool_eth_impl` · the `DELEGATECALL`s of `[INACCURACY-2]` · `Spec/Run.lean:455` (the premise `coded` of `Follows.call`, corrected)
- **Spec / Doc Claim**: The first rule: a call that needs code counts as done only if `HasCode` holds for the callee.
- **Actual Bytecode**: No `EXTCODESIZE` comes before these calls: the verified trees list all calls (`Proofs/Pool/Trees/`). The EVM runs a code of any size.
- **Impact**: None on chain: a code has at most 24,576 bytes. The seven statements were the `_complete` forms of F-5, F-8, F-11, F-18, F-21 and F-26, and `pool_call_complete`.
- **Verification Status**: `Opcode-traced`; it cannot be run, because no machine holds such a code. The corrected rule asks for a code that is not empty, and the seven statements are `Lean-proved` (`[CHECK-2]`).
- **Recommendation**: None, this is done.

### `[INACCURACY-9]` (Low) — Settled: the first liveness claim for `flashLoan` forgot an ACL manager that burns its gas

- **TL;DR**: The first specification said that `flashLoan` succeeds or reverts with enough gas, whatever the last callee uses. If the ACL manager burns its gas, long arrays can end the run out of gas. Correction 1 repaired the statement.
- **Where**: `aave_pool_eth_impl` · `STATICCALL` `0x2e1f` · loops `0x525c`, `0x529f` · `DELEGATECALL` `0x2ecb` · `Spec/AavePoolEthImpl.lean:115` (`f15_flash_loan_complete`, corrected)
- **Spec / Doc Claim**: The first statement: all callees but the last one use at most 2^22 gas together, and the last one may use all that it gets.
- **Actual Bytecode**: The three arrays are copied after the answer of the ACL manager and before the call to the library. If the ACL manager burns its gas in a call with 2^24 gas, about 262,000 gas are left. With 670 assets, amounts and modes (64,676 bytes of calldata) the run ends out of gas in the copy loops (at `0x52a7`) if the provider and the ACL manager each answer with 64 KiB. If one of them answers with 32 bytes, the same call succeeds. If both do, no usual encoding of up to 64 KiB failed in the tests, but arrays that share their bytes can: 800 shared words still succeed, 900 do not.
- **Impact**: None on chain: the ACL manager is trusted and cheap, and the failed call changes nothing.
- **Verification Status**: `EVM-reproduced` for all four pairs of answers (`../rounds/round-03/results/aud3.txt`). The corrected statement limits the gas and the answers of all callees together, and is `Lean-proved (AaveV3EthereumVerify.Summary.AavePoolEthImpl_f15_flash_loan_complete)`.
- **Recommendation**: None, this is done.

### `[INACCURACY-10]` (Low) — The interest polynomial can overflow, and then the debt view reverts

- **TL;DR**: The SPEC says that the polynomial of F-25 cannot overflow with a 128-bit rate and a 40-bit time difference. It can, but only at rates that no market has. `getReserveNormalizedVariableDebt` then reverts with empty data.
- **Where**: `aave_pool_eth_impl` · polynomial `0x3f44`, which calls `rayMul` at `0x3f8d` and `0x3f99` · `DIV` `0x3e7e`, `GT` `0x3e80`, `REVERT` `0x3e89` in `rayMul` · `docs/SPEC.md:116`
- **Spec / Doc Claim**: "The interest polynomial in F-25 is unchecked, but cannot overflow with a 128-bit rate and a 40-bit time difference."
- **Actual Bytecode**: Both products go through the checked `rayMul`, and the second one overflows first. One year after the last update this takes a rate of 2^116.09 (8.9 × 10^9 % a year), after one day 2^124.60, and after 2^40 − 1 seconds 2^101.00 (254,000 % a year). Within one hour no rate is high enough. The additions are unchecked and cannot wrap.
- **Impact**: None at real rates, and the view never returns a wrong value. But a tool or a proof that relies on the sentence is wrong.
- **Verification Status**: `EVM-reproduced` for five time differences, each at the least rate that overflows (reverts at `0x3e89`) and one below it (succeeds). The proved statement contains the revert: `AaveV3EthereumVerify.Summary.AavePoolEthImpl_f25_normalized_debt`.
- **Recommendation**: Use the text in `docs/SPEC_DEVIATIONS.md`, row 10.

### `[INACCURACY-11]` (Low) — One call of the configurator can set a limit, use it and put it back

- **TL;DR**: The threat model says that a compromised configurator cannot move funds with one Pool call. With `multicall`, one call can raise the LTV of an asset, supply that asset, borrow against it and restore the LTV.
- **Where**: `aave_pool_eth_impl` · `DELEGATECALL` `0x3ca4` (keeps the sender), `SSTORE` `0x39d1` (no range check, Q-6) · `docs/THREAT_MODEL.md:24`
- **Spec / Doc Claim**: "A compromised configurator can set unsafe risk parameters, but cannot move funds with one Pool call."
- **Actual Bytecode**: The batch `setConfiguration`, `supply`, `borrow`, `setConfiguration` succeeds. Both libraries get the configurator as the user while the storage holds an LTV of 655.35 %. Afterwards the old configuration is back. The same batch from a stranger reverts with `CallerNotPoolConfigurator` (`0x44ff885f`).
- **Impact**: No attack by an outsider: the role is trusted. But whoever relies on the sentence underrates that role, and looking at the configuration after the call shows nothing. Whether the borrow passes is up to `BorrowLogic`, which is not enrolled.
- **Verification Status**: `EVM-reproduced`, with small test contracts in place of the libraries
- **Recommendation**: Use the text in `docs/SPEC_DEVIATIONS.md`, row 11.

### `[INACCURACY-12]` (Low) — The proxy's `initialize` checks only the low 160 bits of the slot

- **TL;DR**: The SPEC says that `initialize(address,bytes)` reverts while the implementation slot is not zero. The code ignores the upper 96 bits of the slot.
- **Where**: `aave_pool_eth` · `SLOAD` `0x2f2`, `AND` `0x30b`, `EQ` `0x30c`, `REVERT` `0x314` · `docs/SPEC.md:60`
- **Spec / Doc Claim**: "it reverts while the implementation slot is non-zero"
- **Actual Bytecode**: With 2^160 or 2^255 in the slot, a stranger's `initialize(address,bytes)` succeeds and sets the implementation (8,519 gas). With 1 or 2^160 − 1 in the slot it reverts at `0x314`.
- **Impact**: None: the only write of the proxy (`SSTORE` `0x591`) sets the upper bits to zero. Only code that is not enrolled could leave such a word there (A-1). The Lean definition `HasImplementation` looks at the low 160 bits, as the code does.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: Use the text in `docs/SPEC_DEVIATIONS.md`, row 12.

### `[INACCURACY-13]` (Low) — Two invariants of the SPEC lack an exception

- **TL;DR**: I-1 says that only the admin changes the implementation slot. While the slot is empty, anyone can set it. I-4 says that a restricted function writes nothing before the role check. It sets the reentrancy flag.
- **Where**: `aave_pool_eth` · `SLOAD` `0x2f2`, `SSTORE` `0x591`, `DELEGATECALL` `0x3b1` · `aave_pool_eth_impl` · `TSTORE` `0x3e5a`, `STATICCALL` `0x3b7e`, `0x2826` · `docs/SPEC.md:103`, `docs/SPEC.md:106`
- **Spec / Doc Claim**: I-1: the slot "changes only in F-1 with `msg.sender` equal to the immutable admin". I-4: F-18 and F-21 to F-23 "reach no write" unless the caller has the role.
- **Actual Bytecode**: While the low 160 bits of the slot are zero, `initialize(address,bytes)` from any account stores an implementation that has code, without an event, and runs it for that account if there is data. The guard sets `G` before the first question to the provider.
- **Impact**: None on the Pool. Its slot was set when the operator read the chain (`[CHECK-13]`), and no enrolled code can clear it: an upgrade stores only an address with code. A refused call reverts, and `G` is clear again.
- **Verification Status**: `EVM-reproduced`: an empty slot with and without data, and each of the 12 functions of I-4 that set `G`, called without the role. The proved statements respect both: `i1_upgrade_authority` asks for `HasImplementation`, and `i4_role_gating` speaks of storage only.
- **Recommendation**: In I-1, add "or in F-3, while there is no implementation". In I-4, write "reach no write but that of `G`".

---

## 4. Weird & Unexpected Bytecode Behaviors (`[WEIRD]`)

_Surprising behaviors, malleability, compiler codegen quirks, gas asymmetries, dead code, silent fallbacks, or non-obvious boundary conditions._

### `[WEIRD-1]` (Low) — Views ignore the reentrancy flag and can show half-updated data

- **TL;DR**: While a guarded function runs, every view still answers. A contract that is called in the middle can read values that are true neither before nor after the call.
- **Where**: `aave_pool_eth_impl` · view bodies such as `0x15ec`, `0x358a`, `0x17ff`; `TLOAD` only at `0x3ad6`, `0x2bbb`, `0x1834`, `0x34e9`
- **Trigger**: A library calls foreign code (a token with a hook, a flash-loan receiver) after it has written only a part of its changes, and that code reads the Pool.
- **Observed Behavior**: With a test library that stopped half-way, `getReserveData` and `getReserveNormalizedIncome` returned values that existed neither before nor after. `getUserConfiguration` was already new, `getReserveNormalizedVariableDebt` and `getUserEMode` were still old (`../rounds/mapper-prototypes/results/views.txt`).
- **Impact**: The Pool itself is safe: every function that changes positions, reserves or the configuration checks `G`, and the Pool's own code writes no storage before it calls out (`AavePoolEthImpl_i7_no_write_before_a_call`). Other protocols that price something with these views during a callback are at risk. How far the real libraries expose this is outside the enrolled code.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: Integrators should not read Pool views inside a token hook or a flash-loan callback. There is no public getter for `G`.

### `[WEIRD-2]` (Low) — `upgradeToAndCall` with empty data cannot install a Pool implementation, and hides why

- **TL;DR**: `upgradeToAndCall(newPool, "")` always reverts, because the Pool code rejects empty calldata. Whatever goes wrong in the first call, the proxy reports nothing.
- **Where**: `aave_pool_eth` · `DELEGATECALL` `0x205`, `REVERT` `0x246`
- **Trigger**: The admin upgrades with empty data, or the initialiser of the new code reverts.
- **Observed Behavior**: Case E6 reverts with no data (9,795 gas). `upgradeTo` to the same address works (E6b). A reason given by the new code is copied to memory and dropped (E6c).
- **Impact**: Fails closed. Governance loses the reason for a failed upgrade.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: Use `upgradeTo` if there is nothing to call. To find the reason, simulate the first call against the new code.

### `[WEIRD-3]` (Low) — Elements of `multicall` may lie before the array

- **TL;DR**: The offset of an element is read as a signed number. A negative one points back into earlier calldata, and the call still runs.
- **Where**: `aave_pool_eth_impl` · helper `0x4f05`, `SLT` `0x4f12`, `SGT` `0x4f3e` · used at `0x2f79` (`multicall`) and `0x209a` (label in `configureEModeCategory`)
- **Trigger**: Element offset −0x60, with the element placed before the array.
- **Observed Behavior**: `multicall` ran `POOL_REVISION()` from there and returned 12 (case E1, 10,295 gas). `configureEModeCategory` stored the label "hello" from offset −0x40 (E2).
- **Impact**: No extra power: the caller could send the same call normally. A wallet, monitor or filter with a strict decoder may show nothing or fail on such calldata. An offset that leads out of the calldata altogether: `[WEIRD-14]`.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: Tools that inspect batches should decode as the bytecode does, or reject the call. The specification leaves the order and the results of such a batch open (`PointsBack`). Two theorems cover it all the same: a failing element undoes the whole batch (`AavePoolEthImpl_multicall_undone_if_one_fails`), and the batch gives no new rights (`System_pool_batch`).

### `[WEIRD-4]` (Info) — An account with only an EIP-7702 delegation counts as an implementation

- **TL;DR**: `upgradeTo` accepts the address of a private key if that account has a delegation. The key's owner could then change the code of the proxy at any time.
- **Where**: `aave_pool_eth` · `EXTCODEHASH` `0x65d`
- **Trigger**: The admin names an account whose code is a delegation `0xef0100…`.
- **Observed Behavior**: The upgrade succeeds (case E7), also if the delegation names an address without code. In that case every later call of a user succeeds with an empty answer and does nothing. Precompiles are rejected (E7b, E7c).
- **Impact**: Only the admin can do this, by mistake. The check "is a contract" does not mean "has fixed code".
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: Check off chain that a new implementation has real code.

### `[WEIRD-5]` (Info) — Seven functions notice a missing library only after the call

- **TL;DR**: Library calls that return a value have no code check. The code looks only at the size of the reply.
- **Where**: `aave_pool_eth_impl` · `DELEGATECALL` `0x15a8`, `0x1c99`, `0x38b1`, `0x2947`, `0x24e2`, `0x3388`
- **Trigger**: The library address has no code, or answers with too few bytes. Functions: `withdraw`, `repay`, `repayWithATokens`, `repayWithPermit`, `eliminateReserveDeficit`, `initReserve`, `getUserAccountData`.
- **Observed Behavior**: The call "succeeds" with an empty reply; then the decoder reverts at `0x4de6`, `0x50f0` or `0x548a`. The other library calls check `EXTCODESIZE` first.
- **Impact**: Fails closed. The five libraries exist on chain. This is the cause of `[INACCURACY-2]`.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: Nothing to do for users. Since correction 1 the specification allows both endings.

### `[WEIRD-6]` (Info) — `repayWithPermit` uses the permit before it looks at the mode

- **TL;DR**: With a mode above 2, `repayWithPermit` first calls `permit` and only then fails. `borrow` with a bad mode fails before it calls anyone.
- **Where**: `aave_pool_eth_impl` · `CALL` `0x36f9`, then Panic 0x21, `REVERT` `0x4d0b`
- **Trigger**: `repayWithPermit` with mode 3 (case E10); `borrow` with mode 3 (E10b).
- **Observed Behavior**: 4,376 gas and one call for `repayWithPermit`; 1,333 gas and no call for `borrow`.
- **Impact**: None: the revert undoes the permit, so the signature can still be used.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: A proof about bad modes must allow that one call.

### `[WEIRD-7]` (Info) — `configureEModeCategory` checks its arguments between its writes

- **TL;DR**: The members of the struct are checked one at a time, each just before it is stored. A bad last member fails after up to four writes.
- **Where**: `aave_pool_eth_impl` · `SSTORE` `0x1fd4`, `0x2014`, `0x2056`, `0x2091`; checks at `0x1fa6`, `0x1fdf`, `0x2020`, `0x2062`, `0x209a`
- **Trigger**: A call by the configurator with, for example, a `bool` that is 2, or a label that starts or ends after the end of the calldata, with an offset below 2^255.
- **Observed Behavior**: The call reverts and all writes are undone. With a larger offset the label may also be read as empty, and the call succeeds: `[WEIRD-14]`.
- **Impact**: Only wasted gas.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: A proof must follow the partial writes and then use the rollback.

### `[WEIRD-8]` (Info) — The proxy reads the arguments before it looks at the caller

- **TL;DR**: A stranger's badly encoded `upgradeTo` reverts inside the proxy, while a well-formed one is delegated.
- **Where**: `aave_pool_eth` · decoders `0x6be` and `0x6e0`, `REVERT` `0x6b8`; the caller is read later, `CALLER` `0x138`, `0x18a`
- **Trigger**: `upgradeTo` with an address of more than 160 bits, or ether with `admin()`, from any account.
- **Observed Behavior**: E9b reverts at `0x6b8` after 237 gas, with no call to the implementation. `admin()` from a stranger is delegated and reverts there (E9).
- **Impact**: None today, since the implementation has none of these selectors. A future implementation that used one of them would see only some of the calls.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: Never give an implementation a function with one of the five proxy selectors.

### `[WEIRD-9]` (Info) — Anyone could initialise a bare implementation that is at revision 0

- **TL;DR**: On a freshly deployed implementation, not the proxy, anyone can call `initialize(provider)`. It only sets that contract's own revision to 12.
- **Where**: `aave_pool_eth_impl` · PCs `0x33cf`–`0x34d5` · `SSTORE` `0x3472`
- **Trigger**: Slot 0 of the implementation's own storage is below 12.
- **Observed Behavior**: From revision 0 the call succeeds and writes 12 to slot 0 of the implementation (case E5). Nothing else changes.
- **Impact**: None: the code has no `SELFDESTRUCT` and no owner, and the Pool does not use this storage. The SPEC says that the slot already holds 12. The bytecode cannot show that, but it was so when the operator read the chain (`[CHECK-13]`).
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: Set the revision in the constructor of each new implementation.

### `[WEIRD-10]` (Info) — The zero address counts as listed while there are no reserves

- **TL;DR**: `setLiquidationGracePeriod(0, …)` passes the "is listed" check if the first entry of the reserve list is empty.
- **Where**: `aave_pool_eth_impl` · `SLOAD` `0x309a`, compare up to `0x30a9`
- **Trigger**: `_reservesList[0]` is zero, and the configurator names the zero address.
- **Observed Behavior**: The library is called for the zero address (case E12). `setConfiguration` rejects the zero address first, at `0x391d`.
- **Impact**: None on a Pool whose first list entry is set. Only the configurator can call it.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: None needed. The definition of "listed" in the SPEC covers this case.

### `[WEIRD-11]` (Info) — `getReserveData` fails if the provider does not answer

- **TL;DR**: This view asks the provider for a mock token address of a removed feature. If the provider refuses, the whole view reverts.
- **Where**: `aave_pool_eth_impl` · `STATICCALL` `0x17b7`, `REVERT` `0x17c5`
- **Trigger**: `getAddress("MOCK_STABLE_DEBT")` reverts, or returns fewer than 32 bytes.
- **Observed Behavior**: `getReserveData` reverts (case E13). All other views but `getUserAccountData` ask no other contract. They read storage and constants, and the two interest views also the block time (`TIMESTAMP` `0x3bee`, `0x3e65`, `0x3e17`, `0x3f16`).
- **Impact**: An integrator that relies on `getReserveData` also relies on the provider.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: Use the narrow getters (`getReserveAToken`, `getConfiguration` and so on) where one field is enough.

### `[WEIRD-12]` (Info) — One operation has many encodings

- **TL;DR**: Bytes after the arguments are ignored, several arrays may share the same bytes, and nobody looks at the padding of a `bytes` argument. So equal operations can have different calldata.
- **Where**: `aave_pool_eth_impl` · decoders `0x43e1`, `0x470d`, `0x4f05`; `aave_pool_eth` · decoders `0x6e0`, `0x792`
- **Trigger**: `withdraw` with three extra bytes (case E11); `flashLoan` whose arrays and `params` overlap; a `bytes` argument with missing or non-zero padding in `flashLoan`, `flashLoanSimple`, `configureEModeCategory`, `multicall`, or in `upgradeToAndCall` and `initialize(address,bytes)` of the proxy.
- **Observed Behavior**: All of them succeed. With odd padding, the callee gets the same input, and the storage and the answer end up the same as with the usual encoding.
- **Impact**: Do not identify a call by the hash of its calldata. The size of the decoded data can be much larger than the calldata: 256 elements of `multicall` may name the same bytes.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: Compare decoded arguments, not raw bytes.

### `[WEIRD-13]` (Info) — Dead and repeated checks

- **TL;DR**: Some blocks can never run: second checks of the interest-rate mode, index and memory-size panics, and overflows that the types exclude.
- **Where**: `aave_pool_eth_impl` and `aave_pool_eth` · full list in `docs/LAYOUT.md`, 3.9 and 2.2
- **Trigger**: None. 12,000 random runs reached 14,344 of 14,442 instructions of the implementation; single cases reached 9 more. The other 89 are dead.
- **Observed Behavior**: Never executed.
- **Impact**: None. A proof does not have to step through them, but has to show that the jumps to them are not taken.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: None.

### `[WEIRD-14]` (Info) — The label offset may lead outside of the calldata

- **TL;DR**: `configureEModeCategory` reads the offset of the label as a signed number and adds it without an overflow check. An offset of 2^255 or more can lead outside of the calldata, where every byte reads as zero. The call succeeds and stores an empty label.
- **Where**: `aave_pool_eth_impl` · helper `0x4f05`, `SLT` `0x4f12`, `ADD` `0x4f1c`, `CALLDATALOAD` `0x4f1e`, `SGT` `0x4f3e` · used at `0x209a` (label) and `0x2f79` (`multicall`)
- **Trigger**: The configurator sends the label offset 2^255, 2^255 + 160, or a negative one that ends up before the first byte of the calldata.
- **Observed Behavior**: The call succeeds (13,788 gas) and the label is empty. The offsets 2^255 − 1 and 4,096 revert at `0x4f19`. In `multicall`, such an element is an empty call, and the batch reverts with `FailedCall()` (`0xd6bda275`). Negative offsets that stay inside the calldata are `[WEIRD-3]`: with −32, for example, the words of LTV and liquidation threshold become a label of 64 bytes.
- **Impact**: None for users: only the configurator can do this, and it may store an empty label anyway. Strict decoders fail on such calldata.
- **Verification Status**: `EVM-reproduced`
- **Recommendation**: Decode as the bytecode does, or reject the call. The locked statements leave these calls open (`PointsBack`).

### `[WEIRD-15]` (Info) — `flashLoan` does not compare its arrays and takes any mode

- **TL;DR**: The Pool passes `assets`, `amounts` and `modes` on even if their lengths differ, if they are empty, or if a mode is above 2. `borrow` and the repay functions refuse such a mode.
- **Where**: `aave_pool_eth_impl` · decoders `0x4800`, `0x470d` · copy loops `0x525c`, `0x529f` · `DELEGATECALL` `0x2ecb`
- **Trigger**: 2 assets, 1 amount and the modes 9, 2^256 − 1 and 3, or three empty arrays.
- **Observed Behavior**: With a library that accepts everything the call succeeds, and the library gets the three lists unchanged. Nothing on the way compares a mode with 2. Only `borrow` and the three repay functions do that, at eight places (for example `GT` `0x2a48`), and a larger mode leads them to the panic at `0x4cf8`.
- **Impact**: None in the Pool's own code. The library has to check the lengths and the modes. It is not enrolled (A-1).
- **Verification Status**: `EVM-reproduced`. `AavePoolEthImpl_f15_flash_loan` says the same: it holds for lists of any length and any modes.
- **Recommendation**: Whoever reviews the flash-loan library should look for both checks there.

### `[WEIRD-16]` (Info) — The proxy accepts its own address as implementation

- **TL;DR**: `upgradeTo` accepts the address of the Pool itself. After that, every call of a user delegates to itself until the gas is too low, and reverts.
- **Where**: `aave_pool_eth` · `EXTCODEHASH` `0x65d`, `SSTORE` `0x591`, `DELEGATECALL` `0x472`
- **Trigger**: The admin names the Pool, with `upgradeTo`, or with `upgradeToAndCall` and the calldata of a function that the proxy answers to the admin.
- **Observed Behavior**: The upgrade succeeds and emits `Upgraded(Pool)`. Then all 69 functions revert with empty data for everybody but the admin. A `supply` with 15,000,000 gas ends after 388 delegations and uses 221,388 gas, or 219,395 if the transaction has read the implementation slot before. `upgradeToAndCall(Pool, "")` reverts.
- **Impact**: Only the admin can do this, by mistake. The Pool stands still until the admin calls `upgradeTo` with another implementation; then it works as before. The admin functions keep working all the time.
- **Verification Status**: `EVM-reproduced`. F-1 and `f1_admin_functions` ask only that the new implementation has code, so they allow it.
- **Recommendation**: Check off chain that a new implementation is not the Pool itself. See also `[WEIRD-4]`.

### `[WEIRD-17]` (Info) — In the Pool's own code, only two functions check that an asset is listed

- **TL;DR**: For an asset that is not listed, the views answer 0 and do not revert. Most other functions pass the asset on to their library.
- **Where**: `aave_pool_eth_impl` · the two interest views `0x358a`, `0x17ff` · `DELEGATECALL` `0x13c3` for `syncIndexesState` and `syncRatesState` · the only two checks: `REVERT` `0x30c5`, `0x39b5`
- **Trigger**: Any address without an entry in `_reserves`.
- **Observed Behavior**: `getReserveNormalizedIncome`, `getReserveNormalizedVariableDebt` and the six getters of a single field answer 0. `getReserveData` answers zeros, except for the interest strategy and the mock token of the provider. `setConfiguration` and `setLiquidationGracePeriod` revert with `AssetNotListed()`, and `finalizeTransfer` with `CallerNotAToken()`. The other 19 functions that take an asset call their library with it. For `initReserve` such an asset is the normal case, and for `rescueTokens` the token does not have to be a reserve.
- **Impact**: None in the Pool's own code, which writes nothing in `_reserves` for such an asset. Whether a library refuses it cannot be seen here, since the libraries are not enrolled. Another protocol that uses an index of 0 as a price, or divides by it, gets a wrong result or fails.
- **Verification Status**: `EVM-reproduced`. The SPEC says the same: it names the check only for these two functions (F-22, F-23).
- **Recommendation**: Look the asset up in `getReservesList` before using one of these views.

---

## 5. High-Priority Verification Checks (`[CHECK]`)

_Ordered from highest-risk / easiest-to-break boundary to full system composition._

### `[CHECK-1]` (High) — What the library gets if an asset of `flashLoan` is no address

- **Target**: `aave_pool_eth_impl` / `Spec/AavePoolEthImpl.lean::f15_flash_loan`, with `Spec/PoolInterface.lean::PoolCall.Decodes`
- **Why it matters**: Anyone can set such a bit. Without this check nothing would say that the premium is still waived only for the role of the caller, or which receiver, amounts and modes reach the library.
- **Required Hypotheses**: `WellFormed`. Since correction 1 it takes any words as assets, and each stands for the address in its low 160 bits.
- **Status**: `Lean-proved (AaveV3EthereumVerify.Summary.AavePoolEthImpl_f15_flash_loan)`. The first statement, `flash_loan_checks_assets`, was refuted: `[INACCURACY-1]`

### `[CHECK-2]` (High) — Calls of accounts without code never succeed where code is needed

- **Target**: `aave_pool_eth_impl` / `Spec/Run.lean::Follows.noCodeReply` and `Follows.call`, and with them `f5_multicall`, `f8_withdraw`, `f11_repay`, `f18_eliminate_deficit`, `f21_init_reserve`, `f26_account_data`, their `_complete` statements, `i10_failed_permit_changes_nothing`, `Spec/System.lean::pool_call`, `pool_call_complete`
- **Why it matters**: Seven functions and `multicall` call without asking for code first (`[WEIRD-5]`). If they took the empty reply of a missing library for a success, a `withdraw` or `repay` would do nothing and still succeed.
- **Required Hypotheses**: None beyond those of the statements.
- **Status**: `Lean-proved`, all 15: in `AaveV3EthereumVerify.Summary`, `AavePoolEthImpl_f5_multicall`, `…_f8_withdraw`, `…_f11_repay`, `…_f18_eliminate_deficit`, `…_f21_init_reserve`, `…_f26_account_data`, each also with `_complete`, `AavePoolEthImpl_i10_failed_permit_changes_nothing`, `System_pool_call` and `System_pool_call_complete`. The first rules were refuted: `[INACCURACY-2]`, `[INACCURACY-8]`

### `[CHECK-3]` (High) — `flashLoan` gets to its end with enough gas

- **Target**: `aave_pool_eth_impl` / `Spec/AavePoolEthImpl.lean::f15_flash_loan_complete`
- **Why it matters**: Three loops copy arrays of any length after the last question. They must not run out of gas for a call that one transaction can send.
- **Required Hypotheses**: At least 15,000,000 gas (`CALL_GAS`) and at most 64 KiB of calldata. All callees together use at most 2^22 gas and answer at most 64 KiB (`ModestInAll`), as for F-5 and F-22.
- **Status**: `Lean-proved (AaveV3EthereumVerify.Summary.AavePoolEthImpl_f15_flash_loan_complete)`. The first statement was refuted: `[INACCURACY-9]`

### `[CHECK-4]` (High) — No guarded function runs twice at once

- **Target**: `aave_pool_eth_impl` / `Spec/AavePoolEthImpl.lean::i7_reentry_rejected`, `i7_flag_held_at_calls`, `i7_flag_clear_at_flash_loans`; `Spec/System.lean::flag_stays_set`, `flag_held_during_calls`, `flag_balanced`
- **Why it matters**: Rules out T-8. One missing guard would let a token enter `borrow` during `withdraw`.
- **Required Hypotheses**: `CallOf CODE message`. In the three `i7_` statements, "`G` is set" means that its word is 1. `i7_flag_held_at_calls` also asks that the earlier callees of the same call left `G` set. For the Pool, `flag_held_during_calls` covers that. The statements about whole runs ask that foreign code leaves `G` alone (A-1, `LibrariesKeepFlag`). That a real run can meet their conditions is proved (`extra_premises_hold_together`, `[CHECK-15]`).
- **Status**: `Lean-proved`, all six: `AavePoolEthImpl_i7_reentry_rejected`, `AavePoolEthImpl_i7_flag_held_at_calls`, `AavePoolEthImpl_i7_flag_clear_at_flash_loans`, `System_flag_stays_set`, `System_flag_held_during_calls`, `System_flag_balanced`. What stays assumed is A-1: the libraries do not write `G`

### `[CHECK-5]` (High) — Every library call names the right accounts

- **Target**: `aave_pool_eth_impl` / `Spec/AavePoolEthImpl.lean::i5_caller_is_named`, `i5_user_consents`, `i9_outgoing_calls`, `f7_supply` to `f19_rescue_tokens`, `f21_init_reserve`, `f23_configurator_calls`, `f26_account_data`
- **Why it matters**: Rules out T-3, T-4, T-10 and T-12. A swapped slot or field would let the library check the wrong position. `i9_outgoing_calls` rules out T-13: the Pool's own code calls no token, except for `permit`.
- **Required Hypotheses**: `CallOf CODE message`, and for the two `i5_` statements that the call is no `multicall`: each element is a call of its own (`pool_batch`). For the scripts also `WellFormed` (clean arguments, no ether, `G` is 0 or 1).
- **Status**: `Lean-proved`, all: `AavePoolEthImpl_i5_caller_is_named`, `AavePoolEthImpl_i5_user_consents`, `AavePoolEthImpl_i9_outgoing_calls`, `AavePoolEthImpl_f7_supply` to `AavePoolEthImpl_f19_rescue_tokens`, `AavePoolEthImpl_f21_init_reserve`, `AavePoolEthImpl_f23_configurator_calls`, and `AavePoolEthImpl_f26_account_data`

### `[CHECK-6]` (High) — No storage write and no library call before the role check

- **Target**: `aave_pool_eth_impl` / `Spec/AavePoolEthImpl.lean::i4_role_gating`, `i8_direct_write_set`, `i7_no_write_before_a_call`
- **Why it matters**: Rules out T-6 for every calldata, also a malformed one.
- **Required Hypotheses**: `CallOf CODE message` only. All 21 `SSTORE` instructions have to be covered. The flag `G` is set before the role check (`[INACCURACY-13]`).
- **Status**: `Lean-proved`, all three: `AavePoolEthImpl_i4_role_gating`, `AavePoolEthImpl_i8_direct_write_set`, `AavePoolEthImpl_i7_no_write_before_a_call`

### `[CHECK-7]` (High) — Only the admin changes the implementation

- **Target**: `aave_pool_eth` / `Spec/AavePoolEth.lean::i1_upgrade_authority`, `i2_admin_never_delegates`, `i2_others_only_delegate`; `Spec/System.lean::pool_writers`, `pool_code`
- **Why it matters**: Rules out T-1, the worst case: whoever writes that slot controls everything.
- **Required Hypotheses**: `CallOf CODE message` and `HasImplementation`. Without an implementation the claim would be false (`[INACCURACY-13]`). The slot is one constant and there is one `SSTORE`. `pool_writers` also asks that the Pool has code, and `pool_code` needs `Live` at the start and `NoCollision`. To conclude from `pool_writers` that only the admin changes the slot in a whole run, one also needs that the libraries leave it alone (A-1), and that no slot of `_reserves` or `_positionManager` happens to be equal to it. For the slots of the eMode categories and their labels this was computed: they are not (`../rounds/round-05/results/slot_apart.txt`).
- **Status**: `Lean-proved`, all five: `AavePoolEth_i1_upgrade_authority`, `AavePoolEth_i2_admin_never_delegates`, `AavePoolEth_i2_others_only_delegate`, `System_pool_writers`, `System_pool_code`

### `[CHECK-8]` (High) — `initialize` is locked for good

- **Target**: `aave_pool_eth_impl` / `Spec/AavePoolEthImpl.lean::i3_initialize_locked`, `i3_initializing_ends_as_it_began`, `revision_never_falls`; `aave_pool_eth` / `Spec/AavePoolEth.lean::f3_initialize_rejected`
- **Why it matters**: Rules out T-2.
- **Required Hypotheses**: The account has code, its revision is at least 12, and `initializing` is 0. Without the first or the last the claim would be false (`[INACCURACY-3]`). `i3_initializing_ends_as_it_began` asks only that the byte of `initializing` is 0 or 1. For the proxy: it has an implementation. `revision_never_falls` says that no write of `initialize` lowers the revision of an account with code. It leaves out a revision above 12 during an initialisation, and no write of `initialize` leads there. The other functions write only to other slots (`i8_direct_write_set`), unless a slot of `_reserves` or `_positionManager` happens to be 0. For the eMode categories and their labels this was computed: their slots are not 0 or 1, for labels of up to 2^59 words (`../rounds/round-06/results/revision_slot.txt`).
- **Status**: `Lean-proved`, all four: `AavePoolEthImpl_i3_initialize_locked`, `AavePoolEthImpl_i3_initializing_ends_as_it_began`, `AavePoolEth_f3_initialize_rejected`, `extra_revision_never_falls`

### `[CHECK-9]` (Medium) — A batch does what its elements do

- **Target**: `aave_pool_eth_impl` / `Spec/AavePoolEthImpl.lean::f5_multicall`, `multicall_checks_elements`, `multicall_undone_if_one_fails`; `Spec/System.lean::pool_batch`
- **Why it matters**: Rules out T-5. The loop has no bound, so this needs an induction over the elements.
- **Required Hypotheses**: `WellFormed` for `f5_multicall`; for liveness also at most 256 elements and 64 KiB in total, and callees that use at most 2^22 gas together. `multicall_checks_elements` leaves out offsets of 2^255 or more (`PointsBack`). `multicall_undone_if_one_fails` and `pool_batch` hold for any calldata; `pool_batch` asks that the Pool holds the code of the proxy when the element starts.
- **Status**: `Lean-proved`: `AavePoolEthImpl_f5_multicall`, `AavePoolEthImpl_f5_multicall_complete`, `AavePoolEthImpl_multicall_checks_elements`, `AavePoolEthImpl_multicall_undone_if_one_fails`, `System_pool_batch`

### `[CHECK-10]` (Medium) — An eMode category is stored completely

- **Target**: `aave_pool_eth_impl` / `Spec/AavePoolEthImpl.lean::f22_configuration`, `configure_emode_checks_members`
- **Why it matters**: `configureEModeCategory` has 9 of the 21 `SSTORE` instructions and two loops over the label. The new label must be stored completely, and the bitmaps must be kept.
- **Required Hypotheses**: `WellFormed`, with `HoldsString` for the old label and `LabelApart` (the label words do not meet the category slots). `configure_emode_checks_members` leaves out a label offset of 2^255 or more (`PointsBack`).
- **Status**: `Lean-proved`: `AavePoolEthImpl_f22_configuration`, `AavePoolEthImpl_f22_configuration_complete`, `AavePoolEthImpl_configure_emode_checks_members`. The target of each of the nine writes is also in `AavePoolEthImpl_i8_direct_write_set`. Not proved: that the words of an old label which the new one does not use become zero. The statement also allows them to stay (`Configured.wiped`). The bytecode clears them (`SSTORE` `0x4f97`, `EVM-reproduced`)

### `[CHECK-11]` (Medium) — Proxy and implementation compose

- **Target**: `aave_pool_eth` and `aave_pool_eth_impl` / `Spec/System.lean::pool_call`, `pool_call_complete`, `pool_refuses`, `code_never_changes`
- **Why it matters**: Users meet the two contracts only together. The scripts of both must fit across the `DELEGATECALL` at `0x472`.
- **Required Hypotheses**: `Live` (both codes and the implementation slot in place), and a caller that is not the admin of the proxy. `pool_refuses` is about ether and calldata that `Framed` refuses. For a bad part inside of an array or a struct see `docs/SPEC_DEVIATIONS.md`, 1.1. `code_never_changes` needs only the two codes, and `NoCollision`. `pool_call_complete` also needs 15,000,000 gas, callees that use at most 2^22 gas together (`[CHECK-16]`), and the sizes in `docs/SPEC_DEVIATIONS.md`, 2.4.
- **Status**: `Lean-proved`, all four: `System_pool_call`, `System_pool_call_complete` (15,000,000 gas at the Pool are enough for both contracts), `System_pool_refuses`, `System_code_never_changes`

### `[CHECK-12]` (Medium) — Sizes that no machine can hold

- **Target**: `aave_pool_eth_impl` and `aave_pool_eth` / every statement with `CallOf` (gas below 2^256, calldata below 2^255)
- **Why it matters**: The tests ran gas up to 2^256 − 1, but calldata only up to 64 KiB. The decoders compare sizes as signed numbers, so a bound on the calldata is needed exactly there.
- **Required Hypotheses**: Calldata below 2^255 bytes. The argument is in `docs/PLAN.md`, section 3.
- **Status**: `Lean-proved`: every safety statement holds for all these sizes, except that the three `_checks_` statements ask for less than 2^48 bytes of calldata. From that size on, and from 2^64 gas on, the statements about what a function does also allow a revert (`RealSize`). No real call gets a reply of 2^138 bytes or more (`size_reply_lt` in `Proofs/Sym/Reply.lean`)

### `[CHECK-13]` (Medium) — Facts about the chain that the bytecode cannot show

- **Target**: `aave_pool_eth_impl` and `aave_pool_eth` / the state that `Spec/System.lean::Live`, `docs/SPEC.md:64` and the comment in `Spec/PoolModel.lean:502` ("The live Pool meets it") assume
- **Why it matters**: The proofs start from a state. If the real state differs, they do not apply.
- **Required Hypotheses**: This container has no network. The operator of this run read mainnet on 1 January 2027 and wrote the results down in `../rounds/chain-check.md`: the first four points at block 26758247, and the sixth at block 26759344.
  - Both accounts hold the pinned code: **yes**.
  - The implementation slot of the Pool is exactly `0x4295fe69b3e978eb511e4558b4407ad871612fcb`, with 12 zero bytes above: **yes**. With the two codes, this is `Live`.
  - Slot 0 of both accounts is 12, and the lowest byte of slot 1 is 0: **yes**. `Live` does not ask for this since correction 2, but `i3_initialize_locked` says nothing below revision 12.
  - The five libraries have code: **yes**. The operator also reports that it is equal to the code in another project, `aave-v3-ethereum-logic`.
  - Code that is not enrolled never writes `G` (`LibrariesKeepFlag`): **not checked here**. According to the operator, that other project has draft proofs that no run of the five libraries uses `TLOAD` or `TSTORE`, but its gates have not run yet. What also matters is code that a library itself runs on the storage of the Pool, by `DELEGATECALL`.
  - What a few statements also ask of the storage: **yes, as far as it was read**. None of the 69 reserves was last updated after the block time. The labels of all 256 categories can be read, so their encoding is valid. For liveness there may be at most 128 reserves, and a label may have at most 1 KiB: the longest has 40 bytes. Only code that is not enrolled can break this, but for the length of a label, which the configurator chooses (`docs/SPEC_DEVIATIONS.md`, 2.2 and 2.4).
  - The bytes of the position managers are 0 or 1, and the unused bytes after the end of a label are zero: **not read**. The keys of the mapping of managers cannot be listed from the storage, but the events `PositionManagerApproved` name them. The view that was used does not show what follows a label; the storage words themselves do. Again only code that is not enrolled could have stored something else. In tests that made no difference: every manager byte but 0 counted as 1, and a label with other bytes after its end counted as a clean one.
- **Status**: `Pending` for `G` in the libraries and for the bytes that were not read. The rest is outside evidence: no proof and no gate covers it, nobody repeated the reading here, and it holds for those two blocks only. An upgrade or a new library would change it

### `[CHECK-14]` (Low) — Interest views compute the documented formula

- **Target**: `aave_pool_eth_impl` / `Spec/AavePoolEthImpl.lean::f24_normalized_income`, `f25_normalized_debt`
- **Why it matters**: A wrong view result would mislead integrators. The additions of the compounded formula are unchecked.
- **Required Hypotheses**: The block time is below 2^40 and not before the last update. Tested on both sides of 258 overflow edges (10,462 runs). An overflow reverts, which the SPEC rules out for the polynomial of F-25 (`[INACCURACY-10]`).
- **Status**: `Lean-proved`: `AavePoolEthImpl_f24_normalized_income`, `AavePoolEthImpl_f25_normalized_debt`, both also with `_complete`

### `[CHECK-15]` (Low) — The statements are not empty

- **Target**: `aave_pool_eth` and `aave_pool_eth_impl` / `Spec/System.lean::NonVacuousWitnesses`; `Proofs/Both/PremisesHold.lean::PremisesHoldTogether`
- **Why it matters**: A statement whose conditions never hold proves nothing. `NonVacuousWitnesses` says that 14 concrete runs meet `CallOf`, `Ready` and `Live`. `extra_premises_hold_together` adds one transaction that also meets `AsSent`, `LibrariesKeepFlag`, `WellFormed`, `Affordable`, `Modest` and `ModestInAll`.
  - **That transaction**: a user calls `supplyWithPermit`, the token accepts the `permit`, and the library calls `setUserEMode(1)` on the Pool. This call is refused because `G` is set, and the whole transaction reverts. Small test contracts stand in for the token and the library, so it says nothing about the five real libraries (`[CHECK-13]`).
  - **Only tested**: `NoCollision`, for any run. And for the 14 runs, every condition but `CallOf`, `Ready` and `Live`: in EthLib's interpreter they met all that apply to them (`../rounds/round-02/results/premises.txt`).
  - **Outside of this package**: the auditors of rounds 4 and 5 report Lean proofs that, for each of the 69 functions, one concrete call meets all premises of `pool_call` and `pool_call_complete` at once (`../rounds/round-04/audit.md` and `../rounds/round-05/audit.md`, row 5a).
- **Required Hypotheses**: None: each run is concrete, from a state with both contracts as they are deployed. The 14 runs take 297 to 1,570 steps, and the added one 1,039. All 15 end as stated, in EthLib's interpreter (`../rounds/round-06/results/aud6.txt` for the added one) and in Lean's kernel.
- **Status**: `Lean-proved`, both: `AaveV3EthereumVerify.Summary.System_NonVacuousWitnesses` and `AaveV3EthereumVerify.Summary.extra_premises_hold_together`

### `[CHECK-16]` (Low) — Calls of the Pool whose library uses a lot of gas

- **Target**: `aave_pool_eth` and `aave_pool_eth_impl` / `Spec/System.lean::pool_call_complete`; `Proofs/Both/HeavyLibraries.lean::PoolCallCompleteHeavy`
- **Why it matters**: `pool_call_complete` says that a call with enough gas gets to its end, but only if all callees together use at most 2^22 (4,194,304) gas. A `withdraw` for a user with many reserves may need more inside the library.
- **Required Hypotheses**: At least 15,000,000 gas at the Pool. All callees but the last use at most 2^22 gas together, and each answers with at most 64 KiB. For `multicall`, `flashLoan` and `configureEModeCategory` the limit is for all callees together.
- **Status**: `Lean-proved (AaveV3EthereumVerify.Summary.extra_pool_call_complete_heavy)` for all other functions: the library may use all the gas that it gets. Open for `multicall` and `flashLoan`: both worked in tests with a library that uses 14.0 to 14.5 million gas (`../rounds/spec-trial/tools/trial-03/results/heavy.txt`), but that is no proof. `configureEModeCategory` calls no library
