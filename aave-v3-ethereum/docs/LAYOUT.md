# Bytecode layout: Aave v3 Pool (Ethereum)

This is the map of the two pinned runtime bytecodes: every entry point, every storage and external-call instruction, every
error that they raise themselves, and the regions that are not code. Not each `REVERT` has an entry of its own: those that refuse an argument, find no code
at an address or pass on the failure of a call are only described by their rule (3.3, 3.4). All program counters are byte offsets into `data/<contract>.runtime.hex`.

How far each part was checked:

| Mark | Meaning |
|---|---|
| **read** | Read in the disassembly. |
| **run** | Also seen in runs of the pinned bytes in EthLib's interpreter (`../rounds/mapper-prototypes/`, `../rounds/round-03/`, `../rounds/round-04/`). |

Unless a line says "read", it was both read and run. Section 5 says how to reproduce the tables. The control flow of both contracts is also
proved in Lean: for the proxy and for each of the 69 functions, the kernel finds the same tree of branches, reads, writes and calls (`docs/PLAN.md`, section 5.1).

The function rules F-n and invariants I-n are those of `docs/SPEC.md`. `G` is the reentrancy flag.

## 1. At a glance

```
caller ──CALL──► proxy 0x8787…fA4E2 ──DELEGATECALL 0x472──► implementation 0x4295…2fcb ──DELEGATECALL──► five logic libraries
                   storage and address of the Pool             69 functions, thin layer      (not enrolled)
```

| | `aave_pool_eth` (proxy) | `aave_pool_eth_impl` (implementation) |
|---|---|---|
| Size | 2,400 B | 21,814 B |
| Code | `0x000`–`0x929`, 981 instructions, then `INVALID` `0x92a` | `0x0000`–`0x5508`, 14,442 instructions, then `INVALID` `0x5509` |
| Data | none | `0x550a`–`0x5529`: the 32-byte slot number of `G`, read with `CODECOPY` |
| Metadata | `0x92b`–`0x95f` | `0x552a`–`0x5535` |
| Entry points | 5 functions and a payable fallback | 69 functions, no fallback, no receive |
| Calls out | 3 `DELEGATECALL` | 19 `STATICCALL`, 2 `CALL`, 17 `DELEGATECALL` |
| Storage | 3 `SLOAD`, 1 `SSTORE` | 85 `SLOAD`, 21 `SSTORE` |
| Transient storage | none | 4 `TLOAD`, 1 `TSTORE` |
| Not present | `CALL`, `STATICCALL`, `CREATE`, `CREATE2`, `CALLCODE`, `SELFDESTRUCT` | `CREATE`, `CREATE2`, `CALLCODE`, `SELFDESTRUCT`, `ORIGIN`, `BALANCE`, `SELFBALANCE`, `EXTCODEHASH` |

Ether: the implementation refuses all ether (`CALLVALUE` `0x0005`). So with this implementation behind the proxy, every call with ether
reverts, also one with empty calldata. The only exception is `upgradeToAndCall` by the admin, when the new code accepts it. While the proxy
has no implementation, `initialize(address,bytes)` and every delegated call take ether too, from anyone.

## 2. Proxy `aave_pool_eth`

### 2.1 Dispatcher

`CALLDATASIZE < 4` (`0x005`–`0x00c`) or an unknown selector goes to `0x05a` and from there to the fallback at `0x0fd`.

| Selector | Function | Compared at | Entry | Ether | Decoder | Body | If the caller is the admin | If not |
|---|---|---|---|---|---|---|---|---|
| `0x5c60da1b` | `implementation()` | `0x01f` | `0x097` | refused, `REVERT` `0x0a2` | — | `0x25a` | returns the slot, low 160 bits | delegated |
| `0xd1f57894` | `initialize(address,bytes)` | `0x02a` | `0x0d5` | accepted | `0x792` | `0x2cb` | reverts empty at `0x314` while the low 160 bits of the slot are not zero | the same |
| `0xf851a440` | `admin()` | `0x035` | `0x0e8` | refused, `REVERT` `0x0f3` | — | `0x3f7` | returns the constant | delegated |
| `0x3659cfe6` | `upgradeTo(address)` | `0x045` | `0x064` | refused, `REVERT` `0x06f` | `0x6be` | `0x137` | upgrades | delegated |
| `0x4f1ef286` | `upgradeToAndCall(address,bytes)` | `0x050` | `0x084` | accepted | `0x6e0` | `0x189` | upgrades, then `DELEGATECALL` | delegated |
| any other, or none | fallback | — | `0x05a` | accepted | — | `0x0fd` | reverts with "Cannot call fallback function from the proxy admin" | delegated |

The arguments are decoded **before** the caller is checked. So a badly encoded `upgradeTo` from a stranger reverts in the proxy and is
not delegated. None of the five selectors is also a selector of the implementation.

### 2.2 Regions

| PCs | What it does |
|---|---|
| `0x000`–`0x063` | Dispatcher. The one `STOP` is `0x063`; `0x0d4` returns one word. |
| `0x0fd`–`0x136` | Fallback: admin check `0x593`, `SLOAD` `0x12d`, `_delegate` `0x464`. |
| `0x137`–`0x188` | `upgradeTo`: `CALLER` `0x138`; admin → `0x488`, else → `0x0fd`. |
| `0x189`–`0x259` | `upgradeToAndCall`: `CALLER` `0x18a`; admin → `0x488`, then `DELEGATECALL` `0x205` with the given data, even if it is empty. A failure ends in `REVERT` `0x246` with empty data: the reason is copied to memory (`0x22f`) and dropped. |
| `0x25a`–`0x2ca` | `implementation()`: `CALLER` `0x25d`, `SLOAD` `0x2bd`. |
| `0x2cb`–`0x3f6` | `initialize`: `SLOAD` `0x2f2`; the low 160 bits must be zero, else `REVERT` `0x314`. Then `0x4d5` stores the address without an event, and `DELEGATECALL` `0x3b1` runs if the data is not empty (failure: `REVERT` `0x3f2`, empty). Nothing after `0x314` is reachable while there is an implementation. |
| `0x3f7`–`0x45b` | `admin()`: `CALLER` `0x3fa`, returns the immutable. |
| `0x464`–`0x487` | `_delegate`: `CALLDATACOPY` `0x469` of all calldata to memory 0, `DELEGATECALL` `0x472`, `RETURNDATACOPY` `0x477`, then `RETURN` `0x482` or `REVERT` `0x487` with exactly the reply. |
| `0x488`–`0x4d4` | `_upgradeTo`: `0x4d5`, then the event `Upgraded` (`LOG2` `0x4d2`, topic at `0x4ad`). |
| `0x4d5`–`0x592` | Code check `0x659`, then `SSTORE` `0x591`. Without code: Error "Cannot set a proxy implementation to a non-contract address", `REVERT` `0x56e`. |
| `0x593`–`0x658` | Admin check of the fallback: `CALLER` `0x594`; error text from `0x5d2`, `REVERT` `0x56e`. |
| `0x659`–`0x694` | "Is a contract": `EXTCODEHASH` `0x65d` is neither zero nor the hash of empty code (`0x65e`). |
| `0x695`–`0x6bd` | Address argument: more than 160 bits → `REVERT` `0x6b8`. |
| `0x6be`, `0x6e0`, `0x792` | Argument decoders. `0x792` copies the bytes to memory; a length near 2^64 gives Panic 0x41 (`REVERT` `0x791`) before the bounds check. |
| `0x872`–`0x881`, `0x8ef`–`0x929` | Copy the inner calldata for the two calls. |
| Dead code | `0x2c8`–`0x2ca` (after a jump that never comes back), `0x367`–`0x36d` with `0x8c0`–`0x8ee` (assertion on a constant, Panic 0x01), `0x88d`–`0x8ba` (underflow of a constant, Panic 0x11). |

The admin `0x2f39d218133afab8f2b819b1066c7e434ad94e9e` is an immutable. It stands in the code at `0x14e`, `0x1a0`, `0x273`, `0x410`,
`0x439` and `0x5aa`.

### 2.3 Storage and calls

The proxy touches one slot, `0x360894a1…382bbc` (EIP-1967 implementation). It reads the whole word and uses the low 160 bits. It writes
the whole word, so the 12 high bytes become zero. It uses no transient storage.

| PC | Call | Target | Calldata | Gas | Code check | If the call fails | If it succeeds |
|---|---|---|---|---|---|---|---|
| `0x472` | `DELEGATECALL` | implementation slot | all calldata, unchanged | all (63/64) | none | reverts with the reply | returns the reply |
| `0x205` | `DELEGATECALL` | the new implementation, already stored | the `bytes` argument | all (63/64) | before the store | reverts empty | stops, empty |
| `0x3b1` | `DELEGATECALL` | the new implementation, already stored | the `bytes` argument, if not empty | all (63/64) | before the store | reverts empty | stops, empty |

State at the calls: before `0x472` nothing is written. Before `0x205` and `0x3b1` the implementation slot is already new, so code that
calls back into the proxy already runs on the new implementation. Nothing is written after any of the three calls.

An implementation without code would make `0x472` succeed with an empty reply. The code check at `0x659` prevents that at every upgrade, with one exception:
an account that has only an EIP-7702 delegation passes it, and the delegation may name an address without code (`[WEIRD-4]`).

The check does not exclude the address of the proxy itself either. If the admin stores that, `0x472` delegates to the proxy again and again, until the gas is too low (`[WEIRD-16]`).

## 3. Implementation `aave_pool_eth_impl`

### 3.1 Entry

1. `0x0005`: ether → `REVERT` `0x000e`, empty. This comes before everything else.
2. `0x0011`–`0x0018`: `CALLDATASIZE < 4` → `0x03f5`, `REVERT` `0x03f8`, empty.
3. `0x0019`–`0x03f4`: binary search over 69 selectors. No match → `REVERT` with empty data at the end of the leaf, one of 16: `0x0083`,
   `0x00b3`, `0x00f9`, `0x0129`, `0x017a`, `0x01aa`, `0x01e5`, `0x0215`, `0x0271`, `0x02a1`, `0x02dc`, `0x030c`, `0x035d`, `0x038d`,
   `0x03c8`, `0x03f8`.

There is one `STOP` (`0x040d`) and one `RETURN` (`0x0428`). Shared return blocks: `0x040c` nothing, `0x0416` one word, `0x04c4` `uint128`,
`0x0463` address, `0x04a7` `bool`, `0x0658` struct of one word, `0x0705` `uint40`, `0x09dc` three `uint16`, `0x0a2f` six words, `0x4250`
`getReserveData`, `0x4634` `getEModeCategoryData`, `0x48fb` `bytes[]`, `0x49eb` `address[]`, `0x41c3` string or bytes.

### 3.2 Functions

"Compared at" is the `PUSH4` in the dispatcher. `liquidationCall` has a selector with a leading zero byte, so the compiler uses
`PUSH3 a718a9` at `0x03cb`. "Flag `G`": *sets* = checks and sets it at `0x3ac7`; *checks* = reverts if it is set, but does not set it.
"External calls" lists the PCs in the order in which one successful call reaches them.

| Selector | Function | Compared at | Entry | Decoder | Body | Flag `G` | Who | External calls | Own `SSTORE` |
|---|---|---|---|---|---|---|---|---|---|
| `0x00a718a9` | `liquidationCall(address,address,address,uint256,bool)` | `0x03cb` | `0x03f9` | `0x400d` | `0x0c5d` | sets | anyone | `0x0d30` `0x0df3` | — |
| `0x0148170e` | `POOL_REVISION()` | `0x03d5` | `0x040e` | — | in the entry | — | anyone | — | — |
| `0x02c205f0` | `supplyWithPermit(address,uint256,address,uint16,uint256,uint8,bytes32,bytes32)` | `0x03e0` | `0x0429` | `0x4092` | `0x0e15` | sets | anyone | `0x0e6f` `0x0faa` | — |
| `0x0542975c` | `ADDRESSES_PROVIDER()` | `0x03eb` | `0x043c` | — | in the entry | — | anyone | — | — |
| `0x05f68acb` | `getIsEModeCategoryIsolated(uint8)` | `0x039b` | `0x047b` | `0x410c` | in the entry | — | anyone | — | — |
| `0x074b2e43` | `FLASHLOAN_PREMIUM_TOTAL()` | `0x03a6` | `0x04b7` | — | in the entry | — | anyone | — | — |
| `0x10870f75` | `configureEModeCategoryLtvzeroBitmap(uint8,uint128)` | `0x03b1` | `0x04dc` | `0x413b` | `0x0fcf` | sets | pool configurator | `0x3b7e` | `0x102e` |
| `0x12772993` | `finalizeTransfer(address,address,address,uint256,uint256)` | `0x03bc` | `0x04ef` | `0x416c` | `0x103a` | sets | aToken of the asset | `0x1131` `0x0df3` | — |
| `0x1b8feb0e` | `RESERVE_INTEREST_RATE_STRATEGY()` | `0x0360` | `0x0502` | — | in the entry | — | anyone | — | — |
| `0x2083e183` | `getEModeCategoryLabel(uint8)` | `0x036b` | `0x0529` | `0x410c` | `0x1219` | — | anyone | — | — |
| `0x28530a47` | `setUserEMode(uint8)` | `0x0376` | `0x0549` | `0x410c` | `0x12bf` | sets | anyone | `0x1353` `0x13c3` | — |
| `0x2be29fa7` | `getBorrowLogic()` | `0x0381` | `0x055c` | — | in the entry | — | anyone | — | — |
| `0x2dad97d4` | `repayWithATokens(address,uint256,uint256)` | `0x0325` | `0x0576` | `0x4203` | `0x13e1` | sets | anyone | `0x151f` `0x15a8` | — |
| `0x348fde0f` | `getFlashLoanLogic()` | `0x0330` | `0x0589` | — | in the entry | — | anyone | — | — |
| `0x35ea6a75` | `getReserveData(address)` | `0x033b` | `0x05a3` | `0x4235` | `0x15ec` | — | anyone | `0x17b7` | — |
| `0x365090a0` | `getReserveVariableDebtToken(address)` | `0x0346` | `0x05c3` | `0x4235` | in the entry | — | anyone | — | — |
| `0x386497fd` | `getReserveNormalizedVariableDebt(address)` | `0x0351` | `0x05f1` | `0x4235` | `0x17ff` | — | anyone | — | — |
| `0x42b0b77c` | `flashLoanSimple(address,address,uint256,bytes,uint16)` | `0x02df` | `0x0604` | `0x4425` | `0x1825` | checks | anyone | `0x1983` | — |
| `0x4417a583` | `getUserConfiguration(address)` | `0x02ea` | `0x0617` | `0x4235` | in the entry | — | anyone | — | — |
| `0x4ba06814` | `setUserEModeOnBehalfOf(uint8,address)` | `0x02f5` | `0x0667` | `0x44a1` | `0x199f` | sets | position manager | `0x1a44` `0x1ab4` | — |
| `0x52751797` | `getReserveAddressById(uint16)` | `0x0300` | `0x067a` | `0x44d6` | in the entry | — | anyone | — | — |
| `0x573ade81` | `repay(address,uint256,uint256,address)` | `0x02af` | `0x06a6` | `0x44ef` | `0x1ad0` | sets | anyone | `0x1c0d` `0x1c99` | — |
| `0x5a3b74b9` | `setUserUseReserveAsCollateral(address,bool)` | `0x02ba` | `0x06b9` | `0x4536` | `0x1cde` | sets | anyone | `0x1d72` `0x1dfa` | — |
| `0x5c9a8b18` | `getLiquidationGracePeriod(address)` | `0x02c5` | `0x06cc` | `0x4235` | in the entry | — | anyone | — | — |
| `0x617ba037` | `supply(address,uint256,address,uint16)` | `0x02d0` | `0x071b` | `0x4562` | `0x1e15` | sets | anyone | `0x1f49` | — |
| `0x6302e0e4` | `configureEModeCategory(uint8,(uint16,uint16,uint16,bool,string))` | `0x0274` | `0x072e` | `0x45b0` | `0x1f6a` | sets | pool configurator | `0x3b7e` | `0x1fd4` `0x2014` `0x2056` `0x2091` `0x4f97` `0x4ff6` `0x5018` `0x5045` `0x5051` |
| `0x69328dec` | `withdraw(address,uint256,address)` | `0x027f` | `0x0741` | `0x45f5` | `0x20c7` | sets | anyone | `0x21d3` `0x15a8` | — |
| `0x6a99c036` | `FLASHLOAN_PREMIUM_TO_PROTOCOL()` | `0x028a` | `0x0754` | — | in the entry | — | anyone | — | — |
| `0x6c6f6ae1` | `getEModeCategoryData(uint8)` | `0x0295` | `0x075c` | `0x410c` | `0x2250` | — | anyone | — | — |
| `0x6fb07f96` | `getVirtualUnderlyingBalance(address)` | `0x0239` | `0x077c` | `0x4235` | in the entry | — | anyone | — | — |
| `0x71459c15` | `UMBRELLA()` | `0x0244` | `0x07b7` | — | in the entry | — | anyone | — | — |
| `0x72218d04` | `getReservesCount()` | `0x024f` | `0x07c9` | — | in the entry | — | anyone | — | — |
| `0x870e7744` | `getSupplyLogic()` | `0x025a` | `0x07dc` | — | in the entry | — | anyone | — | — |
| `0x903a2c71` | `getEModeCategoryBorrowableBitmap(uint8)` | `0x0265` | `0x07f6` | `0x410c` | in the entry | — | anyone | — | — |
| `0x911a3413` | `getLiquidationLogic()` | `0x01e8` | `0x0824` | — | in the entry | — | anyone | — | — |
| `0x92380ecb` | `configureEModeCategoryCollateralBitmap(uint8,uint128)` | `0x01f3` | `0x083e` | `0x413b` | `0x2360` | sets | pool configurator | `0x3b7e` | `0x23d5` |
| `0x932f12c8` | `initReserve(address,address,address)` | `0x01fe` | `0x0851` | `0x468a` | `0x23dd` | sets | pool configurator | `0x3b7e` `0x24e2` | `0x254e` |
| `0x972b35fa` | `setUserUseReserveAsCollateralOnBehalfOf(address,bool,address)` | `0x0209` | `0x0864` | `0x46c7` | `0x255e` | sets | position manager | `0x2603` `0x2694` | — |
| `0x98c7da4e` | `syncRatesState(address)` | `0x01b8` | `0x0877` | `0x4235` | `0x26b0` | sets | pool configurator | `0x3b7e` `0x13c3` | — |
| `0x9c1d5f00` | `updateFlashloanPremium(uint128)` | `0x01c3` | `0x088a` | `0x46f4` | `0x2743` | sets | pool configurator | `0x3b7e` | `0x276e` |
| `0x9cd19996` | `mintToTreasury(address[])` | `0x01ce` | `0x089d` | `0x474d` | `0x2776` | sets | anyone | `0x1dfa` | — |
| `0xa1d2f3c4` | `eliminateReserveDeficit(address,uint256)` | `0x01d9` | `0x08b0` | `0x478b` | `0x27ba` | sets | umbrella | `0x2826` `0x2947` | — |
| `0xa415bcad` | `borrow(address,uint256,uint256,uint16,address)` | `0x017d` | `0x08c3` | `0x47b5` | `0x2984` | sets | anyone | `0x2acb` `0x0df3` | — |
| `0xab2b51f6` | `syncIndexesState(address)` | `0x0188` | `0x08d6` | `0x4235` | `0x2b4b` | sets | pool configurator | `0x3b7e` `0x13c3` | — |
| `0xab9c4b5d` | `flashLoan(address,address[],uint256[],uint256[],address,bytes,uint16)` | `0x0193` | `0x08e9` | `0x4800` | `0x2bac` | checks | anyone | `0x2daa` `0x2e1f` `0x2ecb` | — |
| `0xac9650d8` | `multicall(bytes[])` | `0x019e` | `0x08fc` | `0x474d` | `0x2eec` | — | anyone | `0x3ca4` | — |
| `0xad57f436` | `configureEModeCategoryIsolated(uint8,bool)` | `0x0142` | `0x091c` | `0x495e` | `0x2fd1` | sets | pool configurator | `0x3b7e` | `0x302a` |
| `0xb0771dba` | `getEModeCategoryCollateralBitmap(uint8)` | `0x014d` | `0x092f` | `0x410c` | in the entry | — | anyone | — | — |
| `0xb1a99e26` | `setLiquidationGracePeriod(address,uint40)` | `0x0158` | `0x0964` | `0x4978` | `0x3032` | sets | pool configurator | `0x3b7e` `0x1dfa` | — |
| `0xb286f467` | `getEModeCategoryCollateralConfig(uint8)` | `0x0163` | `0x0977` | `0x410c` | in the entry | — | anyone | — | — |
| `0xb8caa7c5` | `approvePositionManager(address,bool)` | `0x016e` | `0x0a09` | `0x4536` | `0x311a` | — | anyone | — | `0x3183` |
| `0xbf92857c` | `getUserAccountData(address)` | `0x00fc` | `0x0a1c` | `0x4235` | `0x31f9` | — | anyone | `0x32c2` `0x3388` | — |
| `0xc44b11f7` | `getConfiguration(address)` | `0x0107` | `0x0a5c` | `0x4235` | in the entry | — | anyone | — | — |
| `0xc4d66de8` | `initialize(address)` | `0x0112` | `0x0a9d` | `0x4235` | `0x33cf` | — | anyone | — | `0x346e` `0x3472` `0x34d5` |
| `0xc952485d` | `getReserveDeficit(address)` | `0x011d` | `0x0ab0` | `0x4235` | in the entry | — | anyone | — | — |
| `0xcea9d26f` | `rescueTokens(address,address,uint256)` | `0x00c1` | `0x0ae4` | `0x49ad` | `0x34da` | checks | pool admin | `0x3d3c` `0x3db1` `0x3572` | — |
| `0xcff027d9` | `getReserveAToken(address)` | `0x00cc` | `0x0af7` | `0x4235` | in the entry | — | anyone | — | — |
| `0xd15e0053` | `getReserveNormalizedIncome(address)` | `0x00d7` | `0x0b25` | `0x4235` | `0x358a` | — | anyone | — | — |
| `0xd1946dbc` | `getReservesList()` | `0x00e2` | `0x0b38` | — | `0x35aa` | — | anyone | — | — |
| `0xd3350155` | `getPoolLogic()` | `0x00ed` | `0x0b4d` | — | in the entry | — | anyone | — | — |
| `0xe8eda9df` | `deposit(address,uint256,address,uint16)` | `0x0086` | `0x071b` | `0x4562` | `0x1e15` | sets | anyone | `0x1f49` | — |
| `0xeddf1b79` | `getUserEMode(address)` | `0x0091` | `0x0b67` | `0x4235` | in the entry | — | anyone | — | — |
| `0xee3e210b` | `repayWithPermit(address,uint256,uint256,address,uint256,uint8,bytes32,bytes32)` | `0x009c` | `0x0b92` | `0x4a36` | `0x369e` | sets | anyone | `0x36f9` `0x37fa` `0x38b1` | — |
| `0xf51e435b` | `setConfiguration(address,(uint256))` | `0x00a7` | `0x0ba5` | `0x4a77` | `0x38fb` | sets | pool configurator | `0x3b7e` | `0x39d1` |
| `0xf8119d51` | `MAX_NUMBER_RESERVES()` | `0x004b` | `0x0bb8` | — | in the entry | — | anyone | — | — |
| `0xf9c2bd87` | `isApprovedPositionManager(address,address)` | `0x0056` | `0x0bc7` | `0x4ab5` | in the entry | — | anyone | — | — |
| `0xfd89dee5` | `getEModeCategoryLtvzeroBitmap(uint8)` | `0x0061` | `0x0c02` | `0x410c` | in the entry | — | anyone | — | — |
| `0xfea149a6` | `renouncePositionManagerRole(address)` | `0x006c` | `0x0c37` | `0x4235` | `0x39d9` | — | anyone | — | `0x3a35` |
| `0xff72158a` | `configureEModeCategoryBorrowableBitmap(uint8,uint128)` | `0x0077` | `0x0c4a` | `0x413b` | `0x3a5f` | sets | pool configurator | `0x3b7e` | `0x3abf` |

`deposit` and `supply` share one entry. `FLASHLOAN_PREMIUM_TO_PROTOCOL` is the constant 10000, `MAX_NUMBER_RESERVES` 128, `POOL_REVISION` 12.

Order of the checks in one call: ether, calldata size, selector, arguments, `G`, role, zero or reserved id, other checks. So a badly encoded
call by a stranger reverts empty, and a reentrant call reverts with `ReentrancyGuardReentrantCall` whatever its role. Values inside of arrays and
structs are checked later than the other arguments, see 3.3.

### 3.3 Arguments

| Rule | Where |
|---|---|
| Too few argument bytes (signed compare of `CALLDATASIZE - 4`) → empty revert | start of each decoder |
| Bytes after the arguments are ignored | everywhere |
| Address with more than 160 bits → `REVERT` `0x3fef` | `0x3fdc` |
| `bool` that is not 0 or 1 → `REVERT` `0x400c` | `0x4000` |
| `uint16`, `uint8`, `uint128`, `uint40` with more bits → empty revert | `0x4071`, `0x4082`, `0x4125`, `0x499c` |
| Offsets and lengths above 2^64 − 1, or outside of the calldata → empty revert | `0x43e1` (bytes), `0x470d` (arrays) |
| Asset words of `mintToTreasury`: each one is checked, in the encoder | `0x5158` |
| Asset words of `flashLoan`: **not** checked. They are copied (`CALLDATACOPY` `0x2c31`) and the encoder cuts them to 160 bits (`AND` `0x526f`) | `0x524a` |
| Lengths of the three arrays of `flashLoan`, and its modes: **not** compared and **not** checked (`[WEIRD-15]`) | on the way to `0x2ecb` |
| Elements of `multicall` and the label of `configureEModeCategory`: the offset is a **signed** number, so it may point backwards, or lead outside of the calldata; the label or element is then empty (`[WEIRD-14]`) | `0x4f05`, `SLT` `0x4f12`, `SGT` `0x4f3e` |
| Members of the `configureEModeCategory` struct: checked one by one, between the writes. A bad one still undoes them all | `0x44d6`, `0x4eea` |
| `mode > 2` in `borrow`, `repay`, `repayWithATokens`, `repayWithPermit` → Panic 0x21 (`REVERT` `0x4d0b`). In `repayWithPermit` only after `permit` was called | `0x4cf8` |

### 3.4 External calls

All 38 calls forward all gas (`GAS`, so 63/64 of it) and no ether. At the moment of every call the Pool held no ether of its own in the runs.
In the "code check" column, *before* means `EXTCODESIZE` and an empty revert before the call.

**Questions to the provider and the ACL manager** (`STATICCALL`). There is no code check. A failure is passed on with its data. The reply must
have at least 32 bytes and hold a clean address (`0x4ad1`) or `bool` (`0x50e1`). So if there is no code at the address, the function fails: it
reverts at `0x4ae0` (address) or `0x50f0` (`bool`). With up to 141 gas less than that takes, it runs out of gas after the question, as with the libraries below.

| PC | Question | Function |
|---|---|---|
| `0x0d30` | `getPriceOracle()` | `liquidationCall` |
| `0x1131` | `getPriceOracle()` | `finalizeTransfer` |
| `0x1353` | `getPriceOracle()` | `setUserEMode` |
| `0x151f` | `getPriceOracle()` | `repayWithATokens` |
| `0x1a44` | `getPriceOracle()` | `setUserEModeOnBehalfOf` |
| `0x1c0d` | `getPriceOracle()` | `repay` |
| `0x1d72` | `getPriceOracle()` | `setUserUseReserveAsCollateral` |
| `0x21d3` | `getPriceOracle()` | `withdraw` |
| `0x2603` | `getPriceOracle()` | `setUserUseReserveAsCollateralOnBehalfOf` |
| `0x2acb` | `getPriceOracle()` | `borrow` |
| `0x32c2` | `getPriceOracle()` | `getUserAccountData` |
| `0x37fa` | `getPriceOracle()` | `repayWithPermit` |
| `0x17b7` | `getAddress("MOCK_STABLE_DEBT")` | `getReserveData` |
| `0x2826` | `getAddress("UMBRELLA")` | `eliminateReserveDeficit` |
| `0x3b7e` | `getPoolConfigurator()` | the 11 functions of the configurator |
| `0x2daa` | `getACLManager()` | `flashLoan` |
| `0x3d3c` | `getACLManager()` | `rescueTokens` |
| `0x2e1f` | ACL manager: `isFlashBorrower(caller)` | `flashLoan` |
| `0x3db1` | ACL manager: `isPoolAdmin(caller)` | `rescueTokens` |

**`permit`** (`CALL`, value 0, to the `asset` argument, any address with code). The outcome and the reply are ignored; only running out of gas matters.

| PC | Function | Code check | Arguments |
|---|---|---|---|
| `0x0e6f` | `supplyWithPermit` | before, `0x0e61` | `(caller, Pool, amount, deadline, v, r, s)` |
| `0x36f9` | `repayWithPermit` | before, `0x36eb` | the same |

**Libraries** (`DELEGATECALL`, so they run on the storage of the Pool). The addresses are constants. A failure is passed on with its data.

| PC | Library function | Function | Code check | Reply |
|---|---|---|---|---|
| `0x0faa` | `SupplyLogic.executeSupply` | `supplyWithPermit` | before | ignored |
| `0x1f49` | `SupplyLogic.executeSupply` | `supply`, `deposit` | before | ignored |
| `0x15a8` | `SupplyLogic.executeWithdraw` | `withdraw` | **none** | one word, `0x4dd7` |
| `0x15a8` | `BorrowLogic.executeRepay` | `repayWithATokens` | **none** | one word, `0x4dd7` |
| `0x1c99` | `BorrowLogic.executeRepay` | `repay` | **none** | one word, `0x4dd7` |
| `0x38b1` | `BorrowLogic.executeRepay` | `repayWithPermit` | **none** | one word, `0x4dd7` |
| `0x0df3` | `SupplyLogic.executeFinalizeTransfer` | `finalizeTransfer` | before | ignored |
| `0x0df3` | `BorrowLogic.executeBorrow` | `borrow` | before | ignored |
| `0x0df3` | `LiquidationLogic.executeLiquidationCall` | `liquidationCall` | before | ignored |
| `0x1dfa` | `SupplyLogic.executeUseReserveAsCollateral` | `setUserUseReserveAsCollateral` | before | ignored |
| `0x1dfa` | `PoolLogic.executeMintToTreasury` | `mintToTreasury` | before | ignored |
| `0x1dfa` | `PoolLogic.executeSetLiquidationGracePeriod` | `setLiquidationGracePeriod` | before | ignored |
| `0x2694` | `SupplyLogic.executeUseReserveAsCollateral` | `setUserUseReserveAsCollateralOnBehalfOf` | before | ignored |
| `0x13c3` | `SupplyLogic.executeSetUserEMode` | `setUserEMode` | before | ignored |
| `0x13c3` | `PoolLogic.executeSyncIndexesState` | `syncIndexesState` | before | ignored |
| `0x13c3` | `PoolLogic.executeSyncRatesState` | `syncRatesState` | before | ignored |
| `0x1ab4` | `SupplyLogic.executeSetUserEMode` | `setUserEModeOnBehalfOf` | before | ignored |
| `0x2ecb` | `FlashLoanLogic.executeFlashLoan` | `flashLoan` | before | ignored |
| `0x1983` | `FlashLoanLogic.executeFlashLoanSimple` | `flashLoanSimple` | before | ignored |
| `0x2947` | `LiquidationLogic.executeEliminateDeficit` | `eliminateReserveDeficit` | **none** | one word, `0x4dd7` |
| `0x24e2` | `PoolLogic.executeInitReserve` | `initReserve` | **none** | clean `bool`, `0x50e1` |
| `0x3388` | `PoolLogic.executeGetUserAccountData` | `getUserAccountData` | **none** | six words, `0x5476` |
| `0x3572` | `PoolLogic.executeRescueTokens` | `rescueTokens` | before | ignored |

Where the check is *none*, a library without code is noticed only afterwards, because the empty reply is too short: the run reverts at `0x4de6`, `0x50f0` or
`0x548a`. A small gas window lies between, in which the run ends out of gas instead (`[INACCURACY-2]`; the gas ranges are in `docs/SPEC_AMENDMENTS.md`).

**`multicall`** (`DELEGATECALL` `0x3ca4`, in the helper `0x3c7d`). The target is `ADDRESS` (`0x2f59`), the Pool itself, so each element passes through the
proxy code again with the original sender. Failure: the reply is passed on (`REVERT` in `0x3fb3`), or `FailedCall` (`0x3fc7`) if it is empty. Success with an empty
reply: `EXTCODESIZE` `0x3ed6` must not be zero, else `AddressEmptyCode` (`0x3ee1`).

### 3.5 What is written before and after each call

"Still to come" is what the enrolled code itself writes after the call returns. The implementation takes no ether and sends none. By the SPEC (line 22), user
funds are in the aTokens and not in the Pool.

| Function | Written before the call | Still to come | `G` during the call |
|---|---|---|---|
| `supply`, `deposit`, `supplyWithPermit`, `withdraw`, `borrow`, `repay`, `repayWithPermit`, `repayWithATokens`, `liquidationCall`, `finalizeTransfer`, the collateral flag and eMode functions, `mintToTreasury`, `eliminateReserveDeficit`, `syncIndexesState`, `syncRatesState`, `setLiquidationGracePeriod` | `G = 1` | `G = 0` | set |
| `initReserve`, call `0x3b7e` and `0x24e2` | `G = 1` | `_reservesCount` (`SSTORE` `0x254e`), `G = 0` | set |
| `setConfiguration`, call `0x3b7e` | `G = 1` | the configuration word (`SSTORE` `0x39d1`), `G = 0` | set |
| `updateFlashloanPremium`, call `0x3b7e` | `G = 1` | the premium (`SSTORE` `0x276e`), `G = 0` | set |
| the five eMode setters, call `0x3b7e` | `G = 1` | the category (see 3.6), `G = 0` | set |
| `flashLoan`, `flashLoanSimple`, `rescueTokens` | nothing | nothing | clear (checked at `0x2bbb`, `0x1834`, `0x34e9`) |
| `getReserveData`, `getUserAccountData` | nothing | nothing | as it was; not looked at |
| `multicall` | nothing | nothing | as it was; each element checks for itself |
| `initialize`, `approvePositionManager`, `renouncePositionManagerRole`, the other 33 views | — | — | these never call out |

Within one frame the implementation writes no storage before an external call. After a call that can change state it uses no storage value that it read
before: `initReserve`, for example, reads the count again (`0x251e`, `0x253d`) after its library call. Three functions do use one after a `STATICCALL`,
which cannot change state: `flashLoan` the premium (`0x2d36`), `getUserAccountData` the configuration of the user (`0x325d`), and `getReserveData` seven
words of the reserve (`0x168f` `0x1698` `0x16be` `0x16d5` `0x16fa` `0x1707` `0x173d`). A program checked this on every path of the proved trees
(`../rounds/round-03/tools/Flow.lean`). In a `multicall`, an earlier element may of course have written already.

**Reentrancy, as run.** There are 55 call sites, if a shared instruction counts once for each function that uses it. They were reached by 60 outer calls.
At each one the callee called 75 function variants: directly, through a second contract, and on the bare implementation. At the 26 library calls the
library's own code called them too, so that the Pool itself was the caller. Together these are 206 series of 75, or 15,450 runs. The caller held every
role. 8,881 inner calls succeeded, no deviation.

| `G` at the call | What a callee can do |
|---|---|
| set | All 27 guarded functions, `flashLoan`, `flashLoanSimple` and `rescueTokens` revert with `0x3ee5aeb5`, also inside `multicall`. `approvePositionManager`, `renouncePositionManagerRole` and the 35 views work. Not for the addresses provider, see below. |
| clear (libraries of `flashLoan`, `flashLoanSimple`, `rescueTokens`, `getUserAccountData`) | Everything works, as Q-2 says. Nothing of the outer call is half done in the enrolled code. |
| any, in a `STATICCALL` (provider, ACL manager) | Only what writes nothing: the views, `approvePositionManager` and `renouncePositionManagerRole` if they change nothing, and a `multicall` of these. With `G` clear also the flash-loan functions and `rescueTokens`, up to a write in a library. |
| any, proxy functions from inside | `initialize` reverts; the functions of the admin are delegated and revert. Not for the addresses provider, see below. |

**The addresses provider is the exception in every row**, because it is also the admin of the proxy. Each of its own calls to a function of the Pool, also to a view, ends in the proxy with "Cannot call fallback function from the proxy admin" (2.1).
Only the functions of the proxy itself answer it. In a `STATICCALL` these are `admin()` and `implementation()`; `upgradeTo` gets as far as the store and halts there (2.2). `supplyWithPermit` and `repayWithPermit` send a `CALL` to the `asset` that the caller names (`0x0e6f`, `0x36f9`). If that is the provider, and if its code then calls `upgradeTo` or `upgradeToAndCall` on the Pool, the upgrade succeeds in the middle of the guarded call. This was run with a small contract in the place of the provider, whose own code is not enrolled.
That gives the provider nothing new: as the admin it may upgrade at any time. Another contract that the provider calls is treated like everybody else.

The views ignore `G`, so a view that is called from inside a library sees half-updated data (`[WEIRD-1]` in `docs/FINDINGS.md`). A plain account and the same
account with forwarding code behaved the same in 166 pairs.

### 3.6 Storage

Slot formulas: `_reserves[x] = keccak(pad32(x) ‖ pad32(52))`, `_usersConfig[u]` with 53, `_reservesList[i]` with 54, `_eModeCategories[id]` with 55, `_usersEModeCategory[u]`
with 56, `_positionManager[u][m] = keccak(pad32(m) ‖ keccak(pad32(u) ‖ pad32(60)))`. The bits count from the lowest one.

| Slot | Field (bits) | Read at | Written at |
|---|---|---|---|
| `0` | `lastInitializedRevision` | `0x33ea` | `0x3472` |
| `1` | `initializing` (0–7) | `0x33d2` `0x3458` `0x3466` `0x34cf` | `0x346e` `0x34d5` |
| `_reserves[x]+0` | configuration | `0x0a98` `0x168f` | `0x39d1` |
| `_reserves[x]+1` | liquidity index (0–127), liquidity rate (128–255) | `0x1698` `0x3e23` `0x3e34` | never |
| `_reserves[x]+2` | variable borrow index (0–127), rate (128–255) | `0x16be` `0x3bfa` `0x3c0b` | never |
| `_reserves[x]+3` | deficit (0–127), last update (128–167), id (168–183), grace period (184–223) | `0x06f4` `0x0ad8` `0x16d5` `0x305d` `0x394d` `0x3bdd` `0x3e06` | never |
| `_reserves[x]+4` | aToken (0–159) | `0x0b21` `0x105e` `0x16fa` | never |
| `_reserves[x]+6` | variable debt token (0–159) | `0x05ed` `0x1707` | never |
| `_reserves[x]+8` | accrued to treasury (0–127), virtual balance (128–255) | `0x07a4` `0x173d` | never |
| `_usersConfig[u]` | collateral and borrow bits | `0x0653` `0x325d` | never |
| `_reservesList[i]` | address (0–159) | `0x069a` `0x309a` `0x3619` `0x3635` `0x398a` | never |
| `_eModeCategories[id]+0` | ltv (0–15), threshold (16–31), bonus (32–47), collateral bitmap (48–175), isolated (176–183) | `0x049c` `0x094e` `0x09b3` `0x1fc1` `0x1ff8` `0x2037` `0x2079` `0x2293` `0x23a6` `0x3017` | `0x1fd4` `0x2014` `0x2056` `0x2091` `0x23d5` `0x302a` |
| `_eModeCategories[id]+1` | label: short text, or length for a long one | `0x122f` `0x125f` `0x127c` `0x22c8` `0x22fc` `0x2319` `0x4fbf` | `0x4ff6` `0x5051` |
| `keccak(_eModeCategories[id]+1) + i` | words of a long label | `0x1298` `0x2335` | `0x4f97` (clears old words) `0x5018` `0x5045` |
| `_eModeCategories[id]+2` | borrowable bitmap (0–127), ltvzero bitmap (128–255) | `0x0818` `0x0c24` `0x1018` `0x3aa8` | `0x102e` `0x3abf` |
| `_usersEModeCategory[u]` | category (0–7) | `0x0b8c` `0x0d85` `0x0f62` `0x1186` `0x1570` `0x1c61` `0x1db6` `0x1f01` `0x2224` `0x2650` `0x2b1f` `0x3317` `0x384d` | never |
| `58` | flash-loan premium (0–127) | `0x04ba` `0x190f` `0x2757` `0x2d36` | `0x276e` |
| `59` | reserves count (64–79) | `0x07cc` `0x2449` `0x251e` `0x253d` `0x35ad` | `0x254e` |
| `_positionManager[u][m]` | approved (0–7) | `0x0bfc` `0x313d` `0x3174` `0x39fc` `0x3a2f` `0x3c5d` | `0x3183` `0x3a35` |

"Never" means: never by the enrolled code; the libraries write there. Every write of part of a word keeps the other bits. Every instruction in the table also ran, on the slot that the table
gives. At `0x309a` and `0x398a` the slot is the constant `0x4cb2b152…ae92e00`, which is `_reservesList[0]` (recomputed with Keccak).

**Transient storage.** `G` is slot `0x9b779b17…5f00`, copied from the data at `0x550a` (`CODECOPY` `0x3ad0`, `0x3b02`, `0x3b1d`, `0x182e`, `0x2bb5`, `0x34e3`). `TLOAD` `0x3ad6` in the guard, and
`TLOAD` `0x2bbb`, `0x1834`, `0x34e9` in the three functions that only check. `TSTORE` `0x3e5a` is the only write: 1 on entry (`0x3ac7`), 0 on exit (`0x3b10`). Any
non-zero word counts as set. A run that fails undoes the write.

### 3.7 Helpers

| PC | Helper | Fails with |
|---|---|---|
| `0x3ac7` | Guard, enter | `ReentrancyGuardReentrantCall`, `REVERT` `0x3af3` |
| `0x3b10` | Guard, leave | — |
| `0x3b27` | Caller is the pool configurator | `CallerNotPoolConfigurator` (`0x3bc3`), `REVERT` `0x3bd7` |
| `0x3cef` | Caller is a pool admin | `CallerNotPoolAdmin` (`0x3dec`) |
| `0x3c3a` | Caller is a position manager of `u` | `CallerNotPositionManager`, `REVERT` `0x3c7c` |
| `0x3c7d` | `DELEGATECALL` to itself for `multicall`; `0x3eac` judges the outcome | see 3.4 |
| `0x3bd8` | F-25, with `0x3f44` for the compounded interest | Panic 0x11 if the last update is after the block; empty (`0x3e89`) if a `rayMul` overflows, also one inside the polynomial (`[INACCURACY-10]`) |
| `0x3e01` | F-24, with `0x3f08` for the linear interest | Panic 0x11 if the last update is after the block; empty (`0x3e89`) if its one `rayMul` overflows |
| `0x3e6a` | `rayMul`, rounds half up | `REVERT` `0x3e89`, empty, on overflow |
| `0x4c81` | Length of a string in storage | Panic 0x22 (`REVERT` `0x4cb2`) if its encoding is broken |
| `0x4f5b`, `0x4f9f` | Clear the old label, store the new one | — |
| `0x5110` | `uint16 + 1` for the reserves count | Panic 0x11 at 65535 |
| `0x0dda`, `0x13aa`, `0x159c`, `0x1de1` | Shared tails: library call, clear `G`, return | the reply of the library |

Encoders of the library arguments: `0x4bed` supply, `0x5058` withdraw, `0x5179` borrow, `0x4d2c` repay, `0x4aec` liquidation, `0x4cb3` eMode, `0x4e9a` collateral flag, `0x4dee` simple
flash loan, `0x52bd` flash loan, `0x5130` mint to treasury. The other library calls encode in the body. In every run the arguments were those of the `poolScript` in `Spec/PoolModel.lean`.

### 3.8 Errors, panics and events

| Error | Selector | In code at | Raised by |
|---|---|---|---|
| `ReentrancyGuardReentrantCall` | `0x3ee5aeb5` | `0x183d` `0x2bc4` `0x34f2` `0x3adf` | guard, and the three functions that only check |
| `CallerNotPoolConfigurator` | `0x44ff885f` | `0x3bc3` | the 11 functions of the configurator |
| `CallerNotPoolAdmin` | `0xcdd36a97` | `0x3dec` | `rescueTokens` |
| `CallerNotUmbrella` | `0xc45a7cdd` | `0x286b` | `eliminateReserveDeficit` |
| `CallerNotAToken` | `0x93b9ef1f` | `0x1069` | `finalizeTransfer` |
| `CallerNotPositionManager` | `0xabd80224` | shifted constant in `0x3c3a` | the two `OnBehalfOf` functions |
| `EModeCategoryReserved` | `0x92842113` | `0x0fed` `0x1f88` `0x237e` `0x2fef` `0x3a7d` | the five eMode setters, `id == 0` |
| `AssetNotListed` | `0xb77e1e0f` | `0x30b1` `0x39a1` | `setLiquidationGracePeriod`, `setConfiguration` |
| `ZeroAddressNotValid` | `0x3bf95ba7` | `0x391d` | `setConfiguration` |
| `InvalidAddressesProvider` | `0x3b175b87` | `0x34b0` | `initialize` |
| `AddressEmptyCode(address)` | `0x9996b315` | `0x3ee1` | `multicall` on an account without code |
| `FailedCall` | `0xd6bda275` | `0x3fc7` | `multicall`, element fails without data |
| "Contract instance has already been initialized" | `0x08c379a0` | `REVERT` `0x3454` | `initialize` |

| Panic | At | Reachable |
|---|---|---|
| 0x11 overflow | `0x50fc` | yes: count 65535 in `initReserve`; last update after the block time |
| 0x21 enum | `0x4cf8` | yes: `mode > 2` |
| 0x21 enum, second copy | `0x4d15` | no: the mode was already checked |
| 0x22 string encoding | `0x4ca0` | only on a broken label word in storage |
| 0x32 index | `0x542c` | no |
| 0x41 memory size | `0x4f47` | no: lengths are already below 2^64 |

The implementation emits only `PositionManagerApproved` (`LOG3` `0x31bc`) and `PositionManagerRevoked` (`LOG3` `0x31f5`, `0x3a5c`). All other events of its ABI come from the libraries. The
proxy emits only `Upgraded` (2.2).

### 3.9 Dead code

Found by coverage, then confirmed by reading. No input reaches these instructions: `0x14ae`–`0x14b4`, `0x1b9d`–`0x1ba3`, `0x2a5f`–`0x2a65`, `0x378a`–`0x3790`, `0x4d15`–`0x4d27` (second checks of
the mode); `0x2f0e`–`0x2f14`, `0x35ce`–`0x35d4`, `0x4faf`–`0x4fb5` and `0x4f47`–`0x4f5a` (Panic 0x41); `0x2f64`–`0x2f6a`, `0x2faf`–`0x2fb5`, `0x3652`–`0x3658` and `0x542c`–`0x543f` (Panic 0x32); `0x3ebc`–`0x3ec0` (after a
helper that always reverts); `0x3f61`–`0x3f74` (interest for zero seconds, handled earlier); `0x4aa4`–`0x4aa6`, `0x4ef7`–`0x4ef9` (size checks that an earlier one implies); `0x54c6`–`0x54cc`, `0x54ef`–`0x54f5`, `0x5502`–`0x5508` (overflows
that the widths of the operands exclude).

All other instructions of the implementation were executed.

### 3.10 Control flow and loops

A static walk (`tools/loops.py`) follows both ways of every branch, with only the pushed jump destinations known. It resolves **every** jump: each goes to a constant that is a
`JUMPDEST`, never into the data or into the argument of a `PUSH`. The implementation has 953 basic blocks, or 1,967 if a helper counts once for each place it returns to.
The only `JUMPDEST` that the walk does not reach is the dead `0x3ebc`. All other dead code of 3.9 is dead because of values, not because of the control flow.

There are 12 loops. All other code is straight lines and branches.

| Loop at | Function | What one turn does | Number of turns |
|---|---|---|---|
| `0x2f33` | `multicall` | puts an empty result into the list | elements |
| `0x2f4d` | `multicall` | finds one element (`0x5440`), sends it (`0x3ca4`), stores the result | elements |
| `0x4921` | `multicall` | encodes one result | elements |
| `0x5149` | `mintToTreasury` | checks one asset (`0x5158`) and copies it | assets |
| `0x525c` | `flashLoan` | copies one asset, cut to 160 bits (`0x526f`) | assets |
| `0x529f` | `flashLoan` | copies one word; the encoder runs it for the amounts, then for the modes | amounts, modes |
| `0x4f8c` | `configureEModeCategory` | clears one word of the old label | old words − new words |
| `0x500a` | `configureEModeCategory` | stores one full word of the new label | bytes / 32 |
| `0x1296` | `getEModeCategoryLabel` | copies one word of the label to memory | words, if the label has 32 bytes or more |
| `0x2333` | `getEModeCategoryData` | the same | the same |
| `0x3603` | `getReservesList` | reads one entry, skips it if it is zero | `_reservesCount` |
| `0x4a04` | `getReservesList` | encodes one address | entries that are not zero |

The proxy has 125 basic blocks and one loop, `0x8f6`, which copies the data of `initialize`. It is not reachable while there is an implementation.

## 4. Gas

Least gas for success, measured with small test libraries. So these are the costs of the enrolled code, without the work of the real libraries. As in a transaction that calls the Pool, the Pool is warm,
and once the proxy has called the implementation, so is that. The storage and all other accounts are cold.

The first column is the code of the implementation on the account of the Pool, that is, the frame that the proxy opens. The second is the same call through the proxy, which costs 10,597 to 42,813 more.
In the two rows with `multicall`, each element goes through the proxy in both columns. Sent to the implementation contract itself, these two batches need only 2,000,746 and 495,876 gas. Compared with that, the proxy costs 187,994 and 158,430.

| What | Implementation's code on the Pool's account | Through the proxy |
|---|---:|---:|
| `multicall` of 13 `getReservesList` and 243 small elements | 2,145,927 | 2,188,740 |
| `flashLoan`, arrays and params sharing 2,000 words | 887,337 | 926,353 |
| `configureEModeCategory`, new label of 1 KiB without a zero word | 760,775 | 778,095 |
| `multicall`, 256 elements of 256 bytes that share their bytes | 639,444 | 654,306 |
| `mintToTreasury`, 2,045 assets | 366,172 | 397,460 |
| `getReservesList`, 128 reserves | 352,116 | 362,713 |
| `flashLoan`, 2,000 assets | 265,202 | 294,385 |

All of these are far below the 15,000,000 gas that the `_complete` statements may ask for.

## 5. How to reproduce

From `../rounds/mapper-prototypes/`:

| Table | Command |
|---|---|
| 2.3, 3.4: calls, code checks, reply decoders | `python3 tools/calls.py` |
| 3.2: functions | `python3 tools/layout.py md` |
| 3.5: writes around the calls | `sh harness/run.sh <built copy> <out> Reenter sites`, saved in `results/sites.txt` |
| 3.6: slot of each storage opcode | `sh harness/run.sh <built copy> <out> Slots`, saved in `results/slots.txt` |
| 3.8: selectors, topics and hashes | `python3 tools/abi.py` |
| 3.10: loops and jumps | `python3 tools/loops.py aave_pool_eth_impl`, and the same with `aave_pool_eth` |
| any range of code | `python3 tools/ops.py aave_pool_eth_impl 3ac7 3b10` |

The sentences that round 3 added or corrected have their programs in `../rounds/round-03/tools/`. The `README.md` there says how to run them.

| Place | Program | Saved in `../rounds/round-03/results/` |
|---|---|---|
| 1: ether; 3.4: a provider or ACL manager without code; 3.5: static calls | `Static3.lean` | `static.txt` |
| 3.1: unknown selectors; 3.7: F-24 and F-25 | `Aud3.lean` | `aud3.txt` |
| 3.5: storage values used after a call | `Flow.lean` | `flow.txt` |
| 3.8: errors and events of each function | `Claims.lean` | `claims.txt` |

Round 4 ran more with `../rounds/round-04/tools/Aud4.lean`: an implementation that delegates to an address without code (2.3), the arrays of `flashLoan` (3.3), offsets of 2^255 or more (3.3), the `upgradeTo` of the addresses provider (3.5), and the six storage
instructions that `slots.txt` does not have (3.6): the `SLOAD`s `0x3174`, `0x3bfa`, `0x3e34` and `0x398a`, and the `SSTORE`s `0x3183` and `0x4f97`. The output is in `../rounds/round-04/results/aud4.txt`.

Round 5 measured the table of section 4 with `../rounds/round-05/tools/Aud5.lean`, and ran the proxy as its own implementation (2.3). The output is in `../rounds/round-05/results/aud5.txt`.
In round 3 no account was warm. Then the two rows with `multicall` need 5,000 more in the first column and about 2,540 more in the second.

`docs/MAP.md` is generated by the harness and lists 68 selectors for the implementation; it misses `liquidationCall` (`[INACCURACY-4]`).
