# Aave v3 Pool (Ethereum Mainnet) — Formal Verification Specification

## Overview

The Aave v3 Pool is the entry point for supplying, borrowing, repaying, liquidating and flash-borrowing on Ethereum Mainnet. The enrolled proxy holds all Pool storage and delegates to the enrolled implementation, `PoolInstance` (revision 12). The implementation is a thin layer. It checks roles and reentrancy, reads its own configuration, builds a parameter struct, and `DELEGATECALL`s one of five external logic libraries. **Those libraries are not enrolled.** Health-factor checks, index accrual, caps, liquidation maths and flash-loan repayment are in the libraries, so no theorem about the enrolled bytes can establish them (A-1). This specification covers the proxy, access control, position managers, reentrancy, the exact library calls, direct storage writes and views.

## Enrolled contracts

| Contract ID | Chain | Address | Size | Runtime Keccak-256 | Role |
|---|---|---|---:|---|---|
| `aave_pool_eth` | Ethereum Mainnet (`1`) | `0x87870Bca3F3fD6335C3F4ce8392D69350B4fA4E2` | 2,400 B | `0x96107dc4006b4c7fecd1827cfb275ffeef31e6194cd50466f85f8eb24ccf2679` | Aave v3 Pool Proxy on Ethereum Mainnet |
| `aave_pool_eth_impl` | Ethereum Mainnet (`1`) | `0x4295fe69b3e978eb511e4558b4407ad871612fcb` | 21,814 B | `0xe334f592d8ff872871487568216f48dfbe98822bbf8c9c2ec55242db3a07028e` | Live implementation contract behind `aave_pool_eth` (0x87870Bca3F3fD6335C3F4ce8392D69350B4fA4E2) on Ethereum Mainnet |

The reference source is a guide for people. Proofs target the pinned runtime bytecode.

The Aave Pool enrolled for Polygon PoS is built from the same source. The implementations differ only in two immutables, the addresses provider and the rate strategy; the proxies differ only in the immutable admin and the metadata hash.

## Architecture and call boundaries

`caller -> proxy --DELEGATECALL--> PoolInstance --DELEGATECALL--> logic library -> tokens, oracle, rate strategy`

All code runs in the proxy's storage and address. Aave funds are held by the aToken contracts, not by the Pool. The un-enrolled callees of the enrolled bytes are:

| Callee | Opcode | Call |
|---|---|---|
| SupplyLogic `0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564` | `DELEGATECALL` | F-7 to F-9, F-13, F-14 |
| BorrowLogic `0x52da0ce88202d1542543598d1e1e27f0d344726a` | `DELEGATECALL` | F-10, F-11 |
| LiquidationLogic `0x96d5686812e33ab509eccdb38c89d15607b2a413` | `DELEGATECALL` | F-12, F-18 |
| FlashLoanLogic `0xc27a4d7ac0623b129919786d88714ef16132beae` | `DELEGATECALL` | F-15, F-16 |
| PoolLogic `0xd70593841c57cbaa04957cc3eace95708e48853b` | `DELEGATECALL` | F-17, F-19, F-21, F-23, F-26 |
| `ADDRESSES_PROVIDER` `0x2f39d218133afab8f2b819b1066c7e434ad94e9e` | `STATICCALL` | `getPriceOracle()` `0xfca513a8`, `getACLManager()` `0x707cd716`, `getPoolConfigurator()` `0x631adfca`, `getAddress(bytes32)` `0x21f8a721` |
| The ACL manager it returns | `STATICCALL` | `isPoolAdmin(address)` `0x7be53ca1`, `isFlashBorrower(address)` `0xfa50f297` |
| The `asset` in the permit functions | `CALL` | `permit(address,address,uint256,uint256,uint8,bytes32,bytes32)` `0xd505accf` |
| The Pool address itself | `DELEGATECALL` | `multicall` |

The provider, the rate strategy `RESERVE_INTEREST_RATE_STRATEGY` = `0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb` and the library addresses are fixed in the implementation bytecode. A failed library call reverts with the library's revert data. A library address without code makes the call revert.

## State model

Appendix B gives the implementation's layout, used in the proxy's storage. Other slots:

- Implementation address: `0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc` (EIP-1967).
- Proxy admin: an **immutable** in the proxy bytecode, `0x2f39d218133afab8f2b819b1066c7e434ad94e9e`, which is the addresses provider. There is no admin slot and it cannot change.
- Reentrancy flag `G`: **transient** storage slot `0x9b779b17422d0df92223018b32b4d1fa46e071723d6817e2486d003becc55f00` in the proxy's context.

Library calls receive storage references as slot numbers. Below, `R = 52` (`_reserves`), `UC = 53` (`_usersConfig`), `L = 54` (`_reservesList`), `E = 55` (`_eModeCategories`), `UE = 56` (`_usersEModeCategory`). For an account `a`, `uc(a) = keccak256(pad32(a) ‖ pad32(53))`. For an asset `x`, `rd(x) = keccak256(pad32(x) ‖ pad32(52))`. `em(a)` is the value of `_usersEModeCategory[a]`. `PM[u][m]` is `_positionManager[u][m]`. `STRAT` is the rate strategy, and `oracle` is the result of `getPriceOracle()` read in the same call.

Rates and indices are in ray (`1e27`), percentages in basis points. The reserve configuration is one word; the flags used by the libraries are active (bit 56), frozen (57), borrowing enabled (58), paused (60) and flash loans enabled (63).

A reserve `x` is **listed** if `_reserves[x].id != 0` or `_reservesList[0] == x`.

## Functional requirements

Common: every function of the implementation is non-payable, and unmatched selectors, short calldata and badly encoded arguments revert. A failed call leaves all state and logs unchanged. **Guarded** means: revert `ReentrancyGuardReentrantCall` if `G` is set, set `G`, run, and clear `G` on success. The guard comes before any role check. Library calls are written `Library.function[selector](arguments)`; structs are ABI-encoded in the field order given. "Library effects" means all storage, events and token movement produced by that call, under A-1.

**Proxy**

- **F-1 Admin functions** — If `msg.sender` is the admin: `admin()` and `implementation()` return the values. `upgradeTo(i)` reverts if `i` has no code, else stores it and emits `Upgraded(i)`. `upgradeToAndCall(i, data)` does the same, then delegatecalls `i` with `data`, even if empty; a failure reverts with empty data. It is payable.
- **F-2 Delegation** — If `msg.sender` is not the admin, all calldata, including F-1 selectors with well-formed arguments and no disallowed value, is delegated unchanged with exact return or revert data. If `msg.sender` is the admin and the selector is not a proxy function, it reverts with `Cannot call fallback function from the proxy admin`.
- **F-3 Proxy `initialize(address,bytes)`** — Anyone may call it, but it reverts while the implementation slot is non-zero, as it is here.

**Initialisation, batching and position managers**

- **F-4 `initialize(provider)`** — *Reverts* with `Contract instance has already been initialized` unless `lastInitializedRevision < 12` or `initializing` is true; then with `InvalidAddressesProvider` if `provider != ADDRESSES_PROVIDER`. *Effects*: `lastInitializedRevision = 12`; `initializing` ends as it began. The implementation contract's own storage already holds 12, so a direct call reverts.
- **F-5 `multicall(data[])`** — *Caller*: anyone. Not guarded. For each element in order, delegatecalls the Pool address with it, keeping `msg.sender`. Any failure reverts the whole call and bubbles the reason, or `FailedCall` if there is none. *Returns* the results. Through the proxy each element passes through the proxy code again.
- **F-6 Position managers** — `approvePositionManager(m, v)`: if `PM[caller][m] == v`, returns without effect. Otherwise sets it and emits `PositionManagerApproved(caller, m)` or `PositionManagerRevoked(caller, m)`. `renouncePositionManagerRole(u)`: if `PM[u][caller]` is false, returns; otherwise clears it and emits `PositionManagerRevoked(u, caller)`. Neither is guarded.

**User operations** (all guarded unless stated)

- **F-7 `supply(asset, amount, onBehalfOf, ref)` and `deposit(...)`** — Identical. Calls `SupplyLogic.executeSupply[0x66656e4e](R, E, uc(onBehalfOf), (caller, asset, STRAT, amount, onBehalfOf, ref, em(onBehalfOf)))`. No approval by `onBehalfOf` is needed. `supplyWithPermit` first calls `asset.permit(caller, pool, amount, deadline, v, r, s)`, ignores a revert, and then does the same.
- **F-8 `withdraw(asset, amount, to)`** — Calls `SupplyLogic.executeWithdraw[0x186dea44](R, L, E, uc(caller), (caller, asset, STRAT, amount, to, oracle, em(caller)))` and returns its `uint256`. The debited account is always the caller.
- **F-9 `finalizeTransfer(asset, from, to, scaledAmount, scaledBalanceFromBefore)`** — *Reverts* `CallerNotAToken` unless the caller is `_reserves[asset].aTokenAddress`. Calls `SupplyLogic.executeFinalizeTransfer[0x8a5dadd1](R, L, E, UC, (asset, from, to, scaledAmount, scaledBalanceFromBefore, oracle, em(from)))`.
- **F-10 `borrow(asset, amount, mode, ref, onBehalfOf)`** — `mode > 2` reverts with `Panic(0x21)`. Calls `BorrowLogic.executeBorrow[0x1e6473f9](R, L, E, uc(onBehalfOf), (asset, caller, onBehalfOf, STRAT, amount, mode, ref, true, oracle, em(onBehalfOf)))`. The Pool does not itself check credit delegation when `onBehalfOf != caller`; the debt token does (A-3).
- **F-11 `repay(asset, amount, mode, onBehalfOf)`** — `mode > 2` reverts. Calls `BorrowLogic.executeRepay[0x38ca4d8a](R, L, E, uc(onBehalfOf), (asset, caller, STRAT, amount, mode, onBehalfOf, false, oracle, em(onBehalfOf)))` and returns its `uint256`. `repayWithPermit` tries `permit` first, as in F-7. `repayWithATokens(asset, amount, mode)` uses `onBehalfOf = caller` and `true` in place of `false`.
- **F-12 `liquidationCall(collateral, debt, borrower, debtToCover, receiveAToken)`** — *Caller*: anyone. Calls `LiquidationLogic.executeLiquidationCall[0x83c1087d](R, L, UC, E, (caller, debtToCover, collateral, debt, borrower, receiveAToken, oracle, em(borrower), STRAT))`.
- **F-13 `setUserUseReserveAsCollateral(asset, use)`** — Calls `SupplyLogic.executeUseReserveAsCollateral[0xd2309641](R, L, E, uc(u), u, asset, use, oracle, em(u))` with `u = caller`. `setUserUseReserveAsCollateralOnBehalfOf(asset, use, u)` is the same for the given `u`, and reverts `CallerNotPositionManager` unless `PM[u][caller]`.
- **F-14 `setUserEMode(id)`** — Calls `SupplyLogic.executeSetUserEMode[0x1eb87a9c](R, L, E, UE, uc(u), u, oracle, id)` with `u = caller`. `setUserEModeOnBehalfOf(id, u)` is the same for the given `u`, with the position-manager check of F-13. A user is not its own manager by default.
- **F-15 `flashLoan(receiver, assets, amounts, modes, onBehalfOf, params, ref)`** — *Reverts* if `G` is set, but does **not** set it. Calls `FlashLoanLogic.executeFlashLoan[0x2e7263ea](R, L, E, uc(onBehalfOf), (caller, receiver, assets, amounts, modes, STRAT, onBehalfOf, params, ref, premium, ADDRESSES_PROVIDER, pool, waived))`. `premium` is `_flashLoanPremium`, and `waived` is `isFlashBorrower(caller)` from the ACL manager.
- **F-16 `flashLoanSimple(receiver, asset, amount, params, ref)`** — Same guard rule. Calls `FlashLoanLogic.executeFlashLoanSimple[0xa1fe0e8d](rd(asset), (caller, receiver, asset, STRAT, amount, params, ref, premium))`. There is no fee waiver.
- **F-17 `mintToTreasury(assets)`** — *Caller*: anyone. Calls `PoolLogic.executeMintToTreasury[0x48c2ca8c](R, assets)`.

**Restricted operations**

- **F-18 `eliminateReserveDeficit(asset, amount)`** — Guarded. *Caller*: the address returned by `getAddress("UMBRELLA")`, else `CallerNotUmbrella`. The key is the ASCII text left-aligned in 32 bytes. Calls `LiquidationLogic.executeEliminateDeficit[0x7e9e608c](R, uc(caller), (caller, asset, STRAT, amount))` and returns its `uint256`.
- **F-19 `rescueTokens(token, to, amount)`** — *Reverts* if `G` is set; does not set it. *Caller*: `isPoolAdmin(caller)`, else `CallerNotPoolAdmin`. Calls `PoolLogic.executeRescueTokens[0x87b322b2](token, to, amount)`.
- **F-20 Configurator role** — F-21 to F-23 are guarded and revert `CallerNotPoolConfigurator` unless the caller is the current `getPoolConfigurator()`.
- **F-21 `initReserve(asset, aToken, vToken)`** — Calls `PoolLogic.executeInitReserve[0x69fc1bdf](R, L, (asset, aToken, vToken, _reservesCount, 128))`. If it returns `true`, `_reservesCount += 1`; if `false` (a gap was reused), the count is unchanged.
- **F-22 Direct configuration writes** — `setConfiguration(asset, word)`: reverts `ZeroAddressNotValid` for zero and `AssetNotListed` if not listed; stores the whole word without validation. `updateFlashloanPremium(p)`: sets `_flashLoanPremium = p` with no upper bound. `configureEModeCategory(id, (ltv, threshold, bonus, isolated, label))`: sets those five fields and leaves the three bitmaps. `configureEModeCategoryCollateralBitmap`, `...BorrowableBitmap`, `...LtvzeroBitmap` and `...Isolated`: each sets one field. All five eMode functions revert `EModeCategoryReserved` for `id == 0`. None emits an event.
- **F-23 Other configurator calls** — `syncIndexesState(asset)`: `PoolLogic.executeSyncIndexesState[0xd4934153](rd(asset))`. `syncRatesState(asset)`: `PoolLogic.executeSyncRatesState[0x41a8c05e](rd(asset), asset, STRAT)`. `setLiquidationGracePeriod(asset, until)`: reverts `AssetNotListed` if not listed, then `PoolLogic.executeSetLiquidationGracePeriod[0x6ae43813](R, asset, until)`.

**Views**

- **F-24 `getReserveNormalizedIncome(x)`** — If `lastUpdateTimestamp == now`, the stored `liquidityIndex`. Otherwise `rayMul(1e27 + floor(currentLiquidityRate * dt / 31536000), liquidityIndex)`, with `dt = now - lastUpdateTimestamp` and `rayMul(a, b) = floor((a * b + 5e26) / 1e27)`.
- **F-25 `getReserveNormalizedVariableDebt(x)`** — If `lastUpdateTimestamp == now`, the stored `variableBorrowIndex`. Otherwise `rayMul(1e27 + q + rayMul(q, floor(q / 2) + rayMul(q, floor(q / 6))), variableBorrowIndex)`, with `q = floor(currentVariableBorrowRate * dt / 31536000)`.
- **F-26 `getUserAccountData(u)`** — Returns the six words of `PoolLogic.executeGetUserAccountData[0x26ec273f](R, L, E, (_usersConfig[u], u, oracle, em(u)))`.
- **F-27 `getReserveData(x)`** — Returns the legacy struct from storage, with the rate strategy set to `STRAT`; stable rate, `unbacked` and `isolationModeTotalDebt` set to zero; and the stable debt token set to `getAddress("MOCK_STABLE_DEBT")`.
- **F-28 Other getters** — Return storage fields. `getReservesList` skips zero entries and keeps order. `FLASHLOAN_PREMIUM_TO_PROTOCOL()` is the constant 10000, `MAX_NUMBER_RESERVES()` is 128 and `POOL_REVISION()` is 12. `getEModeCategoryData` returns a zero price source. The five `get...Logic()` functions return the library addresses above.

## Security invariants

These concern writes made by the enrolled bytecode itself. Library effects are covered by A-1.

- **I-1 Upgrade authority (transition).** The EIP-1967 implementation slot changes only in F-1 with `msg.sender` equal to the immutable admin. The new value has code.
- **I-2 Admin separation.** A call by the admin to the proxy never executes implementation code through the fallback. A call by anyone else never executes F-1.
- **I-3 One-time initialisation (state and transition).** `lastInitializedRevision` never decreases. Once it is at least 12, F-4 always reverts. `initializing` is false between top-level calls.
- **I-4 Role gating (transition).** F-21 to F-23 reach no write and no library call unless the caller is the configurator read from the provider in that call. The same holds for F-18 with the umbrella address and F-19 with a pool admin.
- **I-5 Caller binding.** In the library calls of F-7, F-8, F-10 to F-12, F-15, F-16 and F-18, the `caller` field equals the original `msg.sender`, also through `multicall`. The user whose configuration slot and eMode are passed is the one stated in F-7 to F-14. In F-8, F-13 and F-14 it is the caller, or a `u` with `PM[u][caller]` set.
- **I-6 Position-manager integrity (transition).** `PM[u][m]` changes only in a call by `u` (F-6), or from true to false in a call by `m`. The role lets `m` call only the two `OnBehalfOf` functions for `u`.
- **I-7 Reentrancy.** `G` is set during every external call and delegatecall of a guarded function. While `G` is set, every guarded function, `flashLoan`, `flashLoanSimple` and `rescueTokens` reverts. `G` is false between top-level calls and when a flash-loan library call starts.
- **I-8 Direct write set (transition).** The implementation's own code writes only: slots 0 and 1 (F-4), `_reserves[x].configuration` of a listed `x` (F-22), `_eModeCategories[id]` for `id != 0` (F-22), `_flashLoanPremium` (F-22), `_reservesCount` (F-21, by +1), `PM` (F-6) and transient `G`. It never directly writes an index, rate, deficit, virtual balance, token address, user configuration or user eMode.
- **I-9 No custody by the entry layer.** Apart from `permit`, the implementation's own code never calls a token. Any token movement happens inside a library call.
- **I-10 Permit is optional (transition).** A failing `permit` in F-7 or F-11 does not change the arguments of the following library call. The permit owner is always the caller and the spender is the Pool.

## Arithmetic and rounding

The enrolled bytes compute only F-24, F-25, the compaction in `getReservesList` and a checked `uint16` increment. `rayMul` rounds half up and reverts on overflow. The interest polynomial in F-25 is unchecked, but cannot overflow with a 128-bit rate and a 40-bit time difference. The libraries round scaled amounts against the user; that is outside the enrolled bytes.

## Assumptions

- **A-1 Logic libraries.** They are arbitrary delegatecall targets for proofs about the entry layer. To lift I-1, I-3, I-6 and I-8 to whole calls, assume they do not write the implementation slot, slots 0 and 1, `_positionManager` or `G`. The following is what the published library source does. It is context only and must not become a theorem about the enrolled contracts:
  - `borrow` requires, after the debt is minted, a non-zero average LTV, a health factor of at least `1e18`, and collateral of at least `ceil(debt * 10000 / LTV)`.
  - `withdraw` and aToken transfers check the health factor only if the asset was enabled as collateral and the user has debt. Disabling collateral and changing eMode run the check whenever they change something.
  - `liquidationCall` requires a health factor below `1e18`. Up to 100% of a reserve's debt can be repaid. The limit is 50% of total debt when the health factor is above `0.95e18` and both the debt and the collateral in question are worth at least `2000e8` in the oracle's base currency. Remaining uncollateralised debt becomes a reserve deficit.
  - Flash loans must return a success value and then repay principal plus premium, or open a normal borrow in mode 2.
  - Both interest indices are non-decreasing.
  - There is no isolation-mode debt ceiling in this version.
- **A-2 Provider and ACL manager.** They are trusted and return the correct configurator, oracle, umbrella and role answers. Theorems are parameterised by the returned words.
- **A-3 Tokens.** aTokens call `finalizeTransfer` honestly, and the variable debt token enforces credit delegation.
- **A-4 `permit`** may do anything an external call can, including reenter. Guarded functions then revert (I-7).

## Out of scope

Lending solvency, liquidation economics, interest accrual, aTokens, debt tokens, the configurator, oracle and rate strategy. They depend on code that is not enrolled. An attacker-reachable fault there would not be detected by this project.

## Appendix A — ABI, selectors and events

Generated from the verified contract ABI. "In code" means the 4-byte selector occurs as a `PUSH` immediate in the pinned runtime bytecode; it is an interface check, not a proof of dispatch. A "no" means the compiler tests that selector in another form (for example an all-zero selector), not that the function is missing.

### `aave_pool_eth` — `InitializableImmutableAdminUpgradeabilityProxy` (solc 0.8.10)

| Selector | Signature | Mutability | Returns | In code |
|---|---|---|---|---|
| `0xf851a440` | `admin()` | nonpayable | `(address)` | yes |
| `0x5c60da1b` | `implementation()` | nonpayable | `(address)` | yes |
| `0xd1f57894` | `initialize(address,bytes)` | payable | — | yes |
| `0x3659cfe6` | `upgradeTo(address)` | nonpayable | — | yes |
| `0x4f1ef286` | `upgradeToAndCall(address,bytes)` | payable | — | yes |

Fallback / receive: fallback (payable).

| Event (`*` = indexed) | topic0 |
|---|---|
| `Upgraded(address*)` | `0xbc7cd75a20ee27fd9adebab32041f755214dbc6bffa90cc0225b39da2e5c2d3b` |

### `aave_pool_eth_impl` — `PoolInstance` (solc 0.8.27)

| Selector | Signature | Mutability | Returns | In code |
|---|---|---|---|---|
| `0x0542975c` | `ADDRESSES_PROVIDER()` | view | `(address)` | yes |
| `0x074b2e43` | `FLASHLOAN_PREMIUM_TOTAL()` | view | `(uint128)` | yes |
| `0x6a99c036` | `FLASHLOAN_PREMIUM_TO_PROTOCOL()` | view | `(uint128)` | yes |
| `0xf8119d51` | `MAX_NUMBER_RESERVES()` | view | `(uint16)` | yes |
| `0x0148170e` | `POOL_REVISION()` | view | `(uint256)` | yes |
| `0x1b8feb0e` | `RESERVE_INTEREST_RATE_STRATEGY()` | view | `(address)` | yes |
| `0x71459c15` | `UMBRELLA()` | view | `(bytes32)` | yes |
| `0xb8caa7c5` | `approvePositionManager(address,bool)` | nonpayable | — | yes |
| `0xa415bcad` | `borrow(address,uint256,uint256,uint16,address)` | nonpayable | — | yes |
| `0x6302e0e4` | `configureEModeCategory(uint8,(uint16,uint16,uint16,bool,string))` | nonpayable | — | yes |
| `0xff72158a` | `configureEModeCategoryBorrowableBitmap(uint8,uint128)` | nonpayable | — | yes |
| `0x92380ecb` | `configureEModeCategoryCollateralBitmap(uint8,uint128)` | nonpayable | — | yes |
| `0xad57f436` | `configureEModeCategoryIsolated(uint8,bool)` | nonpayable | — | yes |
| `0x10870f75` | `configureEModeCategoryLtvzeroBitmap(uint8,uint128)` | nonpayable | — | yes |
| `0xe8eda9df` | `deposit(address,uint256,address,uint16)` | nonpayable | — | yes |
| `0xa1d2f3c4` | `eliminateReserveDeficit(address,uint256)` | nonpayable | `(uint256)` | yes |
| `0x12772993` | `finalizeTransfer(address,address,address,uint256,uint256)` | nonpayable | — | yes |
| `0xab9c4b5d` | `flashLoan(address,address[],uint256[],uint256[],address,bytes,uint16)` | nonpayable | — | yes |
| `0x42b0b77c` | `flashLoanSimple(address,address,uint256,bytes,uint16)` | nonpayable | — | yes |
| `0x2be29fa7` | `getBorrowLogic()` | pure | `(address)` | yes |
| `0xc44b11f7` | `getConfiguration(address)` | view | `((uint256))` | yes |
| `0x903a2c71` | `getEModeCategoryBorrowableBitmap(uint8)` | view | `(uint128)` | yes |
| `0xb0771dba` | `getEModeCategoryCollateralBitmap(uint8)` | view | `(uint128)` | yes |
| `0xb286f467` | `getEModeCategoryCollateralConfig(uint8)` | view | `((uint16,uint16,uint16))` | yes |
| `0x6c6f6ae1` | `getEModeCategoryData(uint8)` | view | `((uint16,uint16,uint16,address,string))` | yes |
| `0x2083e183` | `getEModeCategoryLabel(uint8)` | view | `(string)` | yes |
| `0xfd89dee5` | `getEModeCategoryLtvzeroBitmap(uint8)` | view | `(uint128)` | yes |
| `0x348fde0f` | `getFlashLoanLogic()` | pure | `(address)` | yes |
| `0x05f68acb` | `getIsEModeCategoryIsolated(uint8)` | view | `(bool)` | yes |
| `0x5c9a8b18` | `getLiquidationGracePeriod(address)` | view | `(uint40)` | yes |
| `0x911a3413` | `getLiquidationLogic()` | pure | `(address)` | yes |
| `0xd3350155` | `getPoolLogic()` | pure | `(address)` | yes |
| `0xcff027d9` | `getReserveAToken(address)` | view | `(address)` | yes |
| `0x52751797` | `getReserveAddressById(uint16)` | view | `(address)` | yes |
| `0x35ea6a75` | `getReserveData(address)` | view | `(((uint256),uint128,uint128,uint128,uint128,uint128,uint40,uint16,address,address,address,address,uint128,uint128,uint128))` | yes |
| `0xc952485d` | `getReserveDeficit(address)` | view | `(uint256)` | yes |
| `0xd15e0053` | `getReserveNormalizedIncome(address)` | view | `(uint256)` | yes |
| `0x386497fd` | `getReserveNormalizedVariableDebt(address)` | view | `(uint256)` | yes |
| `0x365090a0` | `getReserveVariableDebtToken(address)` | view | `(address)` | yes |
| `0x72218d04` | `getReservesCount()` | view | `(uint256)` | yes |
| `0xd1946dbc` | `getReservesList()` | view | `(address[])` | yes |
| `0x870e7744` | `getSupplyLogic()` | pure | `(address)` | yes |
| `0xbf92857c` | `getUserAccountData(address)` | view | `(uint256,uint256,uint256,uint256,uint256,uint256)` | yes |
| `0x4417a583` | `getUserConfiguration(address)` | view | `((uint256))` | yes |
| `0xeddf1b79` | `getUserEMode(address)` | view | `(uint256)` | yes |
| `0x6fb07f96` | `getVirtualUnderlyingBalance(address)` | view | `(uint128)` | yes |
| `0x932f12c8` | `initReserve(address,address,address)` | nonpayable | — | yes |
| `0xc4d66de8` | `initialize(address)` | nonpayable | — | yes |
| `0xf9c2bd87` | `isApprovedPositionManager(address,address)` | view | `(bool)` | yes |
| `0x00a718a9` | `liquidationCall(address,address,address,uint256,bool)` | nonpayable | — | yes |
| `0x9cd19996` | `mintToTreasury(address[])` | nonpayable | — | yes |
| `0xac9650d8` | `multicall(bytes[])` | nonpayable | `(bytes[])` | yes |
| `0xfea149a6` | `renouncePositionManagerRole(address)` | nonpayable | — | yes |
| `0x573ade81` | `repay(address,uint256,uint256,address)` | nonpayable | `(uint256)` | yes |
| `0x2dad97d4` | `repayWithATokens(address,uint256,uint256)` | nonpayable | `(uint256)` | yes |
| `0xee3e210b` | `repayWithPermit(address,uint256,uint256,address,uint256,uint8,bytes32,bytes32)` | nonpayable | `(uint256)` | yes |
| `0xcea9d26f` | `rescueTokens(address,address,uint256)` | nonpayable | — | yes |
| `0xf51e435b` | `setConfiguration(address,(uint256))` | nonpayable | — | yes |
| `0xb1a99e26` | `setLiquidationGracePeriod(address,uint40)` | nonpayable | — | yes |
| `0x28530a47` | `setUserEMode(uint8)` | nonpayable | — | yes |
| `0x4ba06814` | `setUserEModeOnBehalfOf(uint8,address)` | nonpayable | — | yes |
| `0x5a3b74b9` | `setUserUseReserveAsCollateral(address,bool)` | nonpayable | — | yes |
| `0x972b35fa` | `setUserUseReserveAsCollateralOnBehalfOf(address,bool,address)` | nonpayable | — | yes |
| `0x617ba037` | `supply(address,uint256,address,uint16)` | nonpayable | — | yes |
| `0x02c205f0` | `supplyWithPermit(address,uint256,address,uint16,uint256,uint8,bytes32,bytes32)` | nonpayable | — | yes |
| `0xab2b51f6` | `syncIndexesState(address)` | nonpayable | — | yes |
| `0x98c7da4e` | `syncRatesState(address)` | nonpayable | — | yes |
| `0x9c1d5f00` | `updateFlashloanPremium(uint128)` | nonpayable | — | yes |
| `0x69328dec` | `withdraw(address,uint256,address)` | nonpayable | `(uint256)` | yes |

Fallback / receive: none declared (unmatched calldata must revert).

| Event (`*` = indexed) | topic0 |
|---|---|
| `Borrow(address*,address,address*,uint256,uint8,uint256,uint16*)` | `0xb3d084820fb1a9decffb176436bd02558d15fac9b0ddfed8c465bc7359d7dce0` |
| `DeficitCovered(address*,address,uint256)` | `0x84b203e49f1a4b553088061534231969a68ad1c81be192205e96d23a206cb26a` |
| `DeficitCreated(address*,address*,uint256)` | `0x2bccfb3fad376d59d7accf970515eb77b2f27b082c90ed0fb15583dd5a942699` |
| `FlashLoan(address*,address,address*,uint256,uint8,uint256,uint16*)` | `0xefefaba5e921573100900a3ad9cf29f222d995fb3b6045797eaea7521bd8d6f0` |
| `LiquidationCall(address*,address*,address*,uint256,uint256,address,bool)` | `0xe413a321e8681d831f4dbccbca790d2952b56f977908e45be37335533e005286` |
| `MintedToTreasury(address*,uint256)` | `0xbfa21aa5d5f9a1f0120a95e7c0749f389863cbdbfff531aa7339077a5bc919de` |
| `PositionManagerApproved(address*,address*)` | `0x540e692f36c2fa13e7583c4deeffd91ce6bc04f91e7d84f295d9d858372875fc` |
| `PositionManagerRevoked(address*,address*)` | `0x08c92c3870d10c79e9673fecea8f4ff261f8e6b661067d9ca63fd777882bff15` |
| `Repay(address*,address*,address*,uint256,bool)` | `0xa534c8dbe71f871f9f3530e97a74601fea17b426cae02e1c5aee42c96c784051` |
| `ReserveDataUpdated(address*,uint256,uint256,uint256,uint256,uint256)` | `0x804c9b842b2748a22bb64b345453a3de7ca54a6ca45ce00d415894979e22897a` |
| `ReserveUsedAsCollateralDisabled(address*,address*)` | `0x44c58d81365b66dd4b1a7f36c25aa97b8c71c361ee4937adc1a00000227db5dd` |
| `ReserveUsedAsCollateralEnabled(address*,address*)` | `0x00058a56ea94653cdf4f152d227ace22d4c00ad99e2a43f58cb7d9e3feb295f2` |
| `Supply(address*,address,address*,uint256,uint16*)` | `0x2b627736bca15cd5381dcf80b0bf11fd197d01a037c52b927a881a10fb73ba61` |
| `UserEModeSet(address*,uint8)` | `0xd728da875fc88944cbf17638bcbe4af0eedaef63becd1d1c57cc097eb4608d84` |
| `Withdraw(address*,address*,address*,uint256)` | `0x3115d1449a7b732c986cba18244e897a450f61e1bb8d589cd2e69e6c8924f9f7` |

Custom errors: `AddressEmptyCode(address)` (`0x9996b315`), `AssetNotListed()` (`0xb77e1e0f`), `CallerNotAToken()` (`0x93b9ef1f`), `CallerNotPoolAdmin()` (`0xcdd36a97`), `CallerNotPoolConfigurator()` (`0x44ff885f`), `CallerNotPositionManager()` (`0xabd80224`), `CallerNotUmbrella()` (`0xc45a7cdd`), `EModeCategoryReserved()` (`0x92842113`), `FailedCall()` (`0xd6bda275`), `InvalidAddressesProvider()` (`0x3b175b87`), `ReentrancyGuardReentrantCall()` (`0x3ee5aeb5`), `ZeroAddressNotValid()` (`0x3bf95ba7`).

## Appendix B — Compiler storage layout

Emitted by the compiler for the verified source. Slots are decimal; struct members are `slot+byte offset` relative to the struct base; packed offsets count from the least significant byte. Mappings use `keccak256(pad32(key) ‖ pad32(slot))` for Solidity.

### `aave_pool_eth_impl`

| Slot | Offset | Bytes | Variable | Type |
|---:|---:|---:|---|---|
| 0 | 0 | 32 | `lastInitializedRevision` | `uint256` |
| 1 | 0 | 1 | `initializing` | `bool` |
| 2 | 0 | 1600 | `______gap` | `uint256[50]` |
| 52 | 0 | 32 | `_reserves` | `mapping(address => struct DataTypes.ReserveData)` |
| 53 | 0 | 32 | `_usersConfig` | `mapping(address => struct DataTypes.UserConfigurationMap)` |
| 54 | 0 | 32 | `_reservesList` | `mapping(uint256 => address)` |
| 55 | 0 | 32 | `_eModeCategories` | `mapping(uint8 => struct DataTypes.EModeCategory)` |
| 56 | 0 | 32 | `_usersEModeCategory` | `mapping(address => uint8)` |
| 57 | 0 | 32 | `__DEPRECATED_bridgeProtocolFee` | `uint256` |
| 58 | 0 | 16 | `_flashLoanPremium` | `uint128` |
| 58 | 16 | 16 | `__DEPRECATED_flashLoanPremiumToProtocol` | `uint128` |
| 59 | 0 | 8 | `__DEPRECATED_maxStableRateBorrowSizePercent` | `uint64` |
| 59 | 8 | 2 | `_reservesCount` | `uint16` |
| 60 | 0 | 32 | `_positionManager` | `mapping(address => mapping(address => bool))` |

- `struct DataTypes.ReserveData` (320 bytes): `configuration` `struct DataTypes.ReserveConfigurationMap` @ 0+0, `liquidityIndex` `uint128` @ 1+0, `currentLiquidityRate` `uint128` @ 1+16, `variableBorrowIndex` `uint128` @ 2+0, `currentVariableBorrowRate` `uint128` @ 2+16, `deficit` `uint128` @ 3+0, `lastUpdateTimestamp` `uint40` @ 3+16, `id` `uint16` @ 3+21, `liquidationGracePeriodUntil` `uint40` @ 3+23, `aTokenAddress` `address` @ 4+0, `__deprecatedStableDebtTokenAddress` `address` @ 5+0, `variableDebtTokenAddress` `address` @ 6+0, `__deprecatedInterestRateStrategyAddress` `address` @ 7+0, `accruedToTreasury` `uint128` @ 8+0, `virtualUnderlyingBalance` `uint128` @ 8+16, `__deprecatedIsolationModeTotalDebt` `uint128` @ 9+0, `__deprecatedVirtualUnderlyingBalance` `uint128` @ 9+16.
- `struct DataTypes.UserConfigurationMap` (32 bytes): `data` `uint256` @ 0+0.
- `struct DataTypes.EModeCategory` (96 bytes): `ltv` `uint16` @ 0+0, `liquidationThreshold` `uint16` @ 0+2, `liquidationBonus` `uint16` @ 0+4, `collateralBitmap` `uint128` @ 0+6, `isolated` `bool` @ 0+22, `label` `string` @ 1+0, `borrowableBitmap` `uint128` @ 2+0, `ltvzeroBitmap` `uint128` @ 2+16.
- `struct DataTypes.ReserveConfigurationMap` (32 bytes): `data` `uint256` @ 0+0.
