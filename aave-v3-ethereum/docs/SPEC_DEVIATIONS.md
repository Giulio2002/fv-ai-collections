# Deviations between the Documents and the Bytecode: `aave-v3-ethereum`

Section 1 lists the places in the documents that say something else than the pinned bytecode does. Section 2 lists the limits under which the
theorems of `AaveV3EthereumVerify/Summary.lean` hold, and what these theorems leave open. The reasons are in the cards of `docs/FINDINGS.md`. As far as the two enrolled contracts go, no entry lets an outsider reach the funds of users.

## 1. Places to correct

### 1.1 Documents written by people

`docs/SPEC.md` and `docs/THREAT_MODEL.md` are pinned in `harness_manifest.json`, so they are unchanged. Whoever holds the lock can take the column "Text to use".

| # | Place | It says | The bytecode | Text to use | Card |
|---:|---|---|---|---|---|
| 1 | `SPEC.md:24`–`34` | The table names all callees that are not enrolled | The proxy also calls the new implementation (`DELEGATECALL` `0x205`, `0x3b1`) | New row: "The new implementation, `DELEGATECALL`, F-1 (`upgradeToAndCall`) and F-3" | `[INACCURACY-7]` |
| 2 | `SPEC.md:36` | "A library address without code makes the call revert." | With just too little gas, the run ends out of gas instead | "… makes the call revert or run out of gas." | `[INACCURACY-2]` |
| 3 | `SPEC.md:54` | "badly encoded arguments revert" | It accepts some bad encodings (section 1.3): dirty asset words of `flashLoan`, offsets that point back, a label offset that leads out of the calldata, extra or shared bytes, and odd padding | Add: "Exceptions: `flashLoan` ignores the upper 96 bits of each word of `assets`. The offsets of the elements of `multicall` and of the label of `configureEModeCategory` are signed numbers, so they may point back. A label whose offset is 2^255 or more and leads out of the calldata is read as empty. Arrays, and the elements of an array, may share bytes. Extra bytes after the arguments, and missing or non-zero padding of `bytes` and `string`, are ignored." | `[INACCURACY-1]`, `[WEIRD-3]`, `[WEIRD-14]`, `[WEIRD-12]` |
| 4 | `SPEC.md:59` (F-2) | From anyone but the admin "all calldata … is delegated unchanged" | The proxy answers `initialize(address,bytes)` itself | Add: "except `initialize(address,bytes)` (F-3)" | `[INACCURACY-7]` |
| 5 | `SPEC.md:64` (F-4) | It reverts "unless `lastInitializedRevision < 12` or `initializing` is true". The effect is `lastInitializedRevision = 12` | It also passes on an account without code. While `initializing` is true, it succeeds and writes nothing | Add: "or the account has no code. While `initializing` is true, it changes nothing." | `[INACCURACY-3]` |
| 6 | `SPEC.md:105` (I-3) | "`lastInitializedRevision` never decreases. Once it is at least 12, F-4 always reverts." | Both fail on an account without code, and the second also while `initializing` is true | Add: "This is for an account with code, outside of an initialisation." | `[INACCURACY-3]` |
| 7 | `SPEC.md:208` | The selector of `liquidationCall` is in the code: "yes" | Only the three bytes `a718a9` are there (`0x03cb`) | "no" | `[INACCURACY-4]` |
| 8 | `THREAT_MODEL.md:18` | The configurator can "Set configuration, eModes, premium, new reserves, grace periods" | It can also call `syncIndexesState` and `syncRatesState` | Add: "and sync indexes and rates" | `[INACCURACY-7]` |
| 9 | `THREAT_MODEL.md:22` | The proxy admin must never be able to "Use the Pool through the proxy" | It can, with an "upgrade" to the present implementation and the call as data | "Use the Pool through the fallback of the proxy" | `[INACCURACY-6]` |
| 10 | `SPEC.md:116` | The interest polynomial in F-25 "is unchecked, but cannot overflow with a 128-bit rate and a 40-bit time difference" | Its second `rayMul` can overflow, and then the view reverts | "The interest polynomial in F-25 multiplies with `rayMul`, so it reverts if a product does not fit. Its additions are unchecked and cannot wrap." | `[INACCURACY-10]` |
| 11 | `THREAT_MODEL.md:24` | A compromised configurator "cannot move funds with one Pool call" | One `multicall` can raise a limit, borrow against it and put the limit back | "A compromised configurator can set unsafe risk parameters. With `multicall` it can also use them and put them back in the same call, so treat it as able to take funds." | `[INACCURACY-11]` |
| 12 | `SPEC.md:60` (F-3) | `initialize` reverts "while the implementation slot is non-zero" | It looks at the low 160 bits only | "while the low 160 bits of the implementation slot are not zero" | `[INACCURACY-12]` |
| 13 | `SPEC.md:103` (I-1) | The implementation slot "changes only in F-1 with `msg.sender` equal to the immutable admin" | While there is no implementation, anyone can set one with `initialize(address,bytes)` | Add: "or in F-3, while there is no implementation" | `[INACCURACY-13]` |
| 14 | `SPEC.md:106` (I-4) | The restricted functions "reach no write" before the role check | All of them but `rescueTokens` set the flag `G` before it | "reach no write but that of `G`" | `[INACCURACY-13]` |

**Not wrong, but short**:

- Q-2 (`THREAT_MODEL.md:60`) names `flashLoan` and `flashLoanSimple` as functions that do not set `G`. `rescueTokens` does not set it either (F-19), so the Pool can be entered again while its library runs (`DELEGATECALL` `0x3572`).
  The view `getUserAccountData` does not even look at `G`, and it calls a library too (`0x3388`).
- Q-3 (`THREAT_MODEL.md:61`) names three functions that are not guarded. Of the functions that may write, `initialize(address)` does not look at the flag either. It calls nobody
  (`quiet_functions_never_call`), so nobody can enter the Pool again from inside of it.
- Q-6 (`THREAT_MODEL.md:64`) names the reserve configuration and the flash-loan premium as values without a range check. The same goes for the eMode categories: `configureEModeCategory` and the three bitmap functions store every value that fits its type.
  Examples that succeed: LTV 65,535 with threshold 1 and bonus 0, and a bitmap with all 128 bits for a category that was never set up.
- Q-7 (`THREAT_MODEL.md:65`) speaks of the modes of `borrow`. `flashLoan` passes on any mode, and lists of different lengths (`[WEIRD-15]`).

The runs for Q-2 and Q-6 are in `../rounds/round-05/results/aud5.txt`.

**Not checkable here** is what the documents say about code outside of this project. Nothing here confirms or refutes it, and no statement uses it, except A-1 for the flag `G`. The main places:

| Place | It is about |
|---|---|
| `SPEC.md:16` | the Aave Pool on Polygon |
| `SPEC.md:22` | the aTokens, which hold the funds |
| `SPEC.md:48` | the flag bits that the libraries use in the configuration of a reserve |
| `SPEC.md:73`, `SPEC.md:128` | the debt token, which checks credit delegations |
| `SPEC.md:120` (A-1) | which words the libraries do not write. For `G`, three statements assume it: `flag_stays_set`, `flag_held_during_calls` and `flag_balanced` (2.3) |
| `SPEC.md:127`, `SPEC.md:128` (A-2, A-3) | that the provider, the ACL manager and the aTokens are honest |
| `SPEC.md:116`, last sentence, and `SPEC.md:121` to `126` | how the libraries round, and what they check |
| `THREAT_MODEL.md:62`, `65`, `66`, `69` (Q-4, Q-7, Q-8, Q-11) | that a call can go on with an older allowance, that the library refuses the modes 0 and 1, where the premium goes, and that the eMode flag `isolated` has nothing to do with the old isolation mode |

**Comments in the locked Lean files.** Fifteen of them claim too much. No statement depends on them.

| Place | It says | What is right | See |
|---|---|---|---|
| `Spec/AavePoolEth.lean:12` | "Each call of the proxy falls in exactly one of these cases" | Not `initialize(address,bytes)` while there is no implementation. No statement says what that call does | `[INACCURACY-13]` |
| `Spec/AavePoolEth.lean:159` | "a call from anyone but the admin is one DELEGATECALL" | Only the calls of `IsDelegated`. The proxy itself refuses `initialize(address,bytes)` (`0x314`), and calls of the admin functions with bad arguments (for example `0x6b8`, `0x6cf`) or with ether (for example `0xf3`) | `[INACCURACY-7]`, `[WEIRD-8]` |
| `Spec/AavePoolEth.lean:168` | "the admin cannot use the Pool through the proxy" | It cannot through the fallback. It can with `upgradeToAndCall` | `[INACCURACY-6]` |
| `Spec/AavePoolEthImpl.lean:16` | The invariants are "for any calldata" and "do not depend on the scripts" | Not `i10_failed_permit_changes_nothing`. It is for well-formed calls, and it compares the run with `poolScript` | 2.1 |
| `Spec/AavePoolEthImpl.lean:38` | Each function does what its script says "in any state" | In the states that fit the conditions of 2.2 | 2.2 |
| `Spec/AavePoolEthImpl.lean:59` | `initialize` "sets the revision to 12" | While `initializing` is true, the statement leaves that open, and the bytecode writes nothing | `[INACCURACY-3]`, 2.5 |
| `Spec/AavePoolEthImpl.lean:184` | "A `multicall` fails if one of its elements leaves the calldata" | Not stated for offsets of 2^255 or more (`PointsBack`). In the tests such a batch failed too | `[WEIRD-3]`, `[WEIRD-14]` |
| `Spec/AavePoolEthImpl.lean:204` | `configureEModeCategory` fails "if the label leaves the calldata" | Not if the offset of the label is 2^255 or more. The statement itself leaves these calls out (`PointsBack`) | `[WEIRD-14]` |
| `Spec/AavePoolEthImpl.lean:219` | "from revision 12 on, `initialize` never succeeds" | Only on an account with code, outside of an initialisation | `[INACCURACY-3]` |
| `Spec/PoolInterface.lean:12` | The assets of `flashLoan` are "the one exception" to the rule that badly encoded arguments revert | The bytecode accepts more: offsets that point back, a label that leads out of the calldata, arrays that share bytes, and odd padding. `Spec/AavePoolEthImpl.lean:179` has the same words, but about a shorter list, and there they are right | `[WEIRD-3]`, `[WEIRD-12]`, `[WEIRD-14]` |
| `Spec/PoolModel.lean:502` | "The live Pool meets it." | Known only in part, and from the chain, not from a proof. The Pool has code, `initializing` was 0, the labels were valid, and no reserve was last updated in the future. Nobody has read the bytes of the position managers, or the unused bytes after a label | `[CHECK-13]` |
| `Spec/System.lean:131` | `pool_refuses` covers all "calldata that is no call of the implementation" | Only calldata that `Framed` refuses. Not covered are a bad element of `multicall`, a bad asset of `mintToTreasury` and a bad member of `configureEModeCategory`. For these, the three statements with `_checks_` speak about the implementation. For the Pool it follows together with `i2_others_only_delegate` and `i2_others_never_administer`. Lean accepts that proof (`../rounds/round-05/tools/BadInside.lean`), but it is not part of the package | `[CHECK-11]` |
| `Spec/System.lean:145` | Each element of a batch is a call of the Pool. "So `pool_call` says what it does" | Only if the element is well formed and the sender is not the admin of the proxy. The admin can send a batch with `upgradeToAndCall`. Then the proxy answers each element itself (`f1_admin_functions`, `f2_admin_cannot_fall_back`) | `[INACCURACY-6]` |
| `Spec/System.lean:208` | The proxy has an implementation: "only an upgrade by the admin could take it away" | No upgrade can, since the proxy stores only an address with code. Only code that is not enrolled could | `[INACCURACY-13]` |
| `Spec/System.lean:352` | Each of the 14 witness runs "meets the premises of the statements above all at once" | `NonVacuousWitnesses` says this only for `CallOf`, `Ready` and `Live`. For the other premises it was tested on these runs, not proved. `extra_premises_hold_together` proves it for one more transaction, and there also for `AsSent`, `LibrariesKeepFlag`, `WellFormed`, `Affordable`, `Modest` and `ModestInAll` | `[CHECK-15]` |

Other comments are right, but leave out a condition or an exception. The main ones:

- The proxy needs an implementation: `Spec/AavePoolEth.lean:193`, `:219`, `:234`, `:250`.
- The libraries must not write `G`: `Spec/Layout.lean:127`, `Spec/System.lean:15`, `:283`, `:309`, and `Spec/AavePoolEthImpl.lean:327`.
- The calldata has less than 2^255 bytes: `Spec/Run.lean:554`.
- A run may also stop early at a write in a static call: `Spec/Run.lean:15`.
- The end of `configureEModeCategory` is not fixed word by word: `Spec/Run.lean:429`.
- A `DELEGATECALL` keeps the value of the calling frame. Only the other calls of a script have the value 0: `Spec/Run.lean:407`.
- The two witness runs with a new implementation go through the proxy only, and not through the enrolled implementation: `Spec/System.lean:455`.

### 1.2 Generated files

| Place | It says | The bytecode | Card |
|---|---|---|---|
| `docs/MAP.md:11` and its table of selectors | The implementation has 68 functions | 69. The selector of `liquidationCall`, `0x00a718a9`, starts with a zero byte, so the code pushes only three bytes, and the scan for `PUSH4` misses it | `[INACCURACY-4]` |
| `Proofs/Dispatch.lean`, and its lines in `Test/Axioms.lean` | One lemma for each entry point | The lemma for `liquidationCall` (entry `0x03f9`) is missing, for the same reason. No obligation uses these lemmas | `[INACCURACY-4]` |
| `docs/MAP.md:11`, `57` | 21,802 bytes of the implementation are executable | The code ends at `0x5508`, after 21,769 bytes. `INVALID` at `0x5509` and the 32 bytes of the slot of `G` follow | `[INACCURACY-5]` |

### 1.3 The ABI

The ABI describes one encoding for each call. The bytecode accepts more, and as far as proved or tested, such a call does the same as in its usual encoding. Tools that decode strictly may reject or hide it.

| Encoding | Accepted by | Card |
|---|---|---|
| Asset words with bits above the address | `flashLoan` only. `mintToTreasury` and all single addresses reject them | `[INACCURACY-1]` |
| Extra bytes after the arguments | every function | `[WEIRD-12]` |
| Arrays or elements that share the same bytes | every function with an array | `[WEIRD-12]` |
| An offset that points back, before the array | the elements of `multicall`, and the label of `configureEModeCategory` | `[WEIRD-3]` |
| An offset of 2^255 or more that leads outside of the calldata. The label is then empty | the label of `configureEModeCategory`. In `multicall` the element is an empty call, and the batch fails | `[WEIRD-14]` |
| `bytes` without padding, or with padding that is not zero | `flashLoan`, `flashLoanSimple`, `configureEModeCategory`, `multicall`; on the proxy `upgradeToAndCall` and `initialize(address,bytes)` | `[WEIRD-12]` |

## 2. Limits of the theorems

Each limit is part of a locked statement. "Who can leave it" means: who can bring about a call or a state for which the statement says nothing.

The tables 2.1 to 2.4 name every condition that limits a locked statement. Other conditions only say what a statement is about; the line below the table in 2.1 names them. The tables in 2.5 name every place where a script of the specification, or a statement about a refused call, allows more than one outcome.
Two programs in `../rounds/round-04/tools/` take both from the locked definitions: `Hyps.lean` the conditions, and `Open.lean` the open places. `limits.py` there compares them with the tables.

Names for groups of statements:

- **Behaviour**: what a function does. For the proxy `f1_admin_functions`, `f2_delegation` and `f2_admin_cannot_fall_back`; for the implementation the 24 statements `f4_initialize` to `f28_getters`; for both together `pool_call`.
- **Liveness**: with enough gas the call gets to its end. These are the 34 statements with `_complete` or `_reverts`.
- **Refusals**: a call never succeeds and sends nothing. These are the four statements with `_rejected`, and `nonpayable`, `i3_initialize_locked` and `guarded_functions_need_writes`.
- **Whole runs**: `code_never_changes`, `pool_writers`, `pool_code`, `flag_stays_set`, `flag_held_during_calls`, `flag_balanced`.

### 2.1 The call

| Limit | In Lean | Statements | Who can leave it |
|---|---|---|---|
| It is a call, not a creation. The code does not run at the address of a precompile, and the precompiles have their usual addresses. Gas below 2^256, calldata below 2^255 bytes | `CallOf` | all but the whole runs and `NonVacuousWitnesses`, which has no conditions | Nobody. Only the simulation call `eth_simulateV1` moves precompiles |
| The same, but the run may also be a creation, if it is not at one of the two addresses | `AsSent` | the whole runs | Nobody, since both addresses have code |
| Gas below 2^64 and calldata below 2^48 bytes. A larger call may also revert, and then it changes nothing. For a larger call, `i8_direct_write_set` and `pool_writers` allow one more write: a zero into a word of an old label | `RealSize` | behaviour, `i10_failed_permit_changes_nothing`, `i8_direct_write_set`, `pool_writers` | Nobody: no call in a transaction has more than 16,756,216 gas (`Proofs.Both.every_frame`), and so much calldata would cost far more |
| Calldata below 2^48 bytes | `Undecodable` | `multicall_checks_elements`, `mint_to_treasury_checks_assets`, `configure_emode_checks_members` | Nobody, for the same reason |
| The run may end early: no gas left, or a write in a static call. Then it changes nothing | `StoppedEarly` | behaviour, refusals, `i10_failed_permit_changes_nothing` | Everybody, for a call of their own |
| The calldata encodes the arguments correctly, and there is no ether | `WellFormed` | behaviour and liveness of the 24 functions, `i10_failed_permit_changes_nothing`, `pool_call`, `pool_call_complete` | The sender. Such a call fails: `nonpayable`, `malformed_rejected`, `pool_refuses` and the three statements with `_checks_`. For the Pool, these three apply only together with `i2_others_only_delegate` and `i2_others_never_administer` (1.1). The next row is the exception |
| No offset of 2^255 or more inside of an array or a struct. Read as a signed number it points back, and it may lead outside of the calldata | `PointsBack`, `Decodes` | `f5_multicall`, `f22_configuration`, both with `_complete`, `pool_call`, `pool_call_complete`, `multicall_checks_elements`, `configure_emode_checks_members` | The sender, for a batch of their own, and the configurator, for a label. `multicall_undone_if_one_fails`, `pool_batch`, `i8_direct_write_set` and `i9_outgoing_calls` hold for these calls too |
| The sender is not the admin of the proxy | written out | `f2_delegation`, `f2_delegation_complete`, `i2_others_only_delegate`, `i2_others_never_administer`, `pool_call`, `pool_call_complete`, `pool_refuses` | Only the addresses provider. The proxy answers it itself: `f1_admin_functions`, `f2_admin_cannot_fall_back`, `i2_admin_never_delegates` |
| The call is not `multicall` | written out | `i5_caller_is_named`, `i5_user_consents` | The sender. But each element is a call of its own by the same sender (`pool_batch`), and the two statements hold for it |
| The Pool is called at a depth below 1,024, or below 1,023 | written out | `pool_call`, or `pool_call_complete` | Nobody: the gas of a transaction runs out long before |

The other conditions only say which call, or which moment of a run, a statement is about: its function, its sender, the Pool as the account, ether, bad calldata, a static call, a set `G`, a `permit` that has failed on a token with code, a role that nobody has confirmed yet (`i4_role_gating`), a batch in which a call has failed (`multicall_undone_if_one_fails`), or a call that succeeded (`i2_others_never_administer`).

### 2.2 The state

"Code that is not enrolled" means here: one of the five libraries, another implementation that the admin installs, or what these run there in turn. A stranger cannot bring in other code (`pool_code`).
The last column is about the Pool. The statements about one contract hold for every account that runs its code. Anyone can also run that code on an account of their own, with `DELEGATECALL`, and choose the state of that account.

| Limit | In Lean | Statements | Who can leave it |
|---|---|---|---|
| The two codes are in place, and the proxy points to the enrolled implementation. On the chain it was so at block 26758247 (`[CHECK-13]`) | `Live` | `pool_call`, `pool_call_complete`, `pool_refuses`, `pool_code` | The proxy admin, by an upgrade (`i1_upgrade_authority`, `code_never_changes`); code that is not enrolled, by a write to the slot |
| The two codes are in place | `SystemDeployed` | `code_never_changes` | Nobody: the statement itself says so |
| The Pool holds the code of the proxy, or some code | `HoldsCode`, `HasCode` | `pool_batch`, or `pool_writers` | Nobody (`code_never_changes`) |
| The proxy has an implementation: the low 160 bits of its slot are not zero. While it has none, anyone can set one (`[INACCURACY-13]`) | `HasImplementation` | `i1_upgrade_authority`, the three `i2_` statements, both `f3_` statements, `pool_writers` | Only code that is not enrolled. The proxy stores only addresses with code |
| `G` is 0 or 1, if the function looks at it | `WellFormed` | as for `WellFormed` in 2.1 | Only code that is not enrolled |
| `G` is 0 or 1 at the start, or it is 1 | written out | `flag_balanced`, or `flag_stays_set` | The same |
| "`G` is set" means that the word is 1, and "`G` is clear" that it is any other word. The code takes every word but 0 as set: with seven other words, all 30 functions refused | `Entered` | `i7_reentry_rejected`, `i7_reentry_reverts`, `i7_flag_held_at_calls`, or `i7_flag_clear_at_flash_loans` | The same |
| The account that `initialize(address)` runs on has code, and its byte of `initializing` is 0 or 1 | `Assumes` | `f4_initialize`, `f4_initialize_complete`, `pool_call`, `pool_call_complete`. For `i3_initializing_ends_as_it_began` only the byte | The same |
| The account has code and a revision of 12 or more, and is not in the middle of an initialisation. On the chain it was so at block 26758247 (`[CHECK-13]`) | `CallsInitializeAgain` | `i3_initialize_locked`, `i3_initialize_reverts` | The same. What happens otherwise: below revision 12 `f4_initialize` says it, during an initialisation see 2.5, and without code `[INACCURACY-3]` |
| The stored byte of the position manager is 0 or 1. Not read from the chain. In tests, every byte but 0 counted as 1 (`[CHECK-13]`) | `Assumes` | `f6_position_managers`, `f6_position_managers_complete`, `pool_call`, `pool_call_complete` | The same |
| The stored label is a valid string of less than 2^32 bytes, with zeros after its end. On the chain it was so at block 26759344, as far as a view shows it (`[CHECK-13]`) | `Assumes` | `f22_configuration`, `f28_getters`, both with `_complete`, `pool_call`, `pool_call_complete` | The same |
| The words of a label do not meet the three slots of its category | `LabelApart` | `f22_configuration`, `f22_configuration_complete`, `pool_call`, `pool_call_complete` | Nobody. Computed for all 256 categories: the nearest slot is more than 2^246 words away (`../rounds/round-03/tools/label_apart.py`). For the slot of the label itself Lean proves it for the first 2^65 words (`Proofs.Pool.far_apart`) |
| The block time is below 2^40, and the last update of the reserve is not after it. On the chain it was so at block 26759344, for all 69 reserves (`[CHECK-13]`) | `Assumes` | `f24_normalized_income`, `f25_normalized_debt`, both with `_complete`, `pool_call`, `pool_call_complete` | Only code that is not enrolled, by storing a time in the future |
| EthLib gives the run an outcome | `Completed`, `Runs`, `EndsAs` | all that say how a call ends, but not the liveness ones, which prove it | Nobody. EthLib gives up only on a state that no chain has: the code of an account is missing, or a number does not fit its word |

### 2.3 Other code in the same run

| Limit | In Lean | Statements | Who can leave it |
|---|---|---|---|
| Code that is not enrolled does not write `G` | `LibrariesKeepFlag` | `flag_stays_set`, `flag_held_during_calls`, `flag_balanced` | Only that code |
| The earlier callees of the same function left `G` set | written out | `i7_flag_held_at_calls` | The same. For the Pool, `flag_held_during_calls` proves it under the limit above |
| What code that is not enrolled writes or calls on the storage of the Pool is left open | `Foreign` | `pool_writers`, `pool_code` | The same |
| No call in the run puts out a different code with the Keccak-256 hash of one of the two codes | `NoCollision` | `code_never_changes`, `pool_code` | Whoever finds a collision |

A real run can meet the first limit, and that is proved. In the transaction of `extra_premises_hold_together`, a small test library runs on the storage of the Pool, calls back into the Pool, and does not write `G`. Whether the five real libraries leave `G` alone is open (`[CHECK-13]`).

### 2.4 Only for liveness

| Limit | In Lean | Statements | Who can leave it |
|---|---|---|---|
| At least 15,000,000 gas, at most 64 KiB of calldata, a free level of calls, and a state that is complete as every real one | `CALL_GAS`, `Ready` | all 34 | The sender, for that call. A transaction can give that much (`Proofs.Both.transaction_gives_enough`) |
| All callees but the last use at most 2^22 gas together; each answers with at most 64 KiB | `Modest` | 30 of them | The sender, and a callee that burns gas |
| All callees together use at most 2^22 gas and answer with at most 64 KiB | `ModestInAll` | the other four: `f5_multicall_complete`, `f15_flash_loan_complete`, `f22_configuration_complete`, `pool_call_complete` | The same. `extra_pool_call_complete_heavy` narrows this to three functions (`[CHECK-16]`) |
| No static call, if the function may write | `Affordable`, and written out for the proxy | the 24 with `_complete` about the implementation, `pool_call_complete`, `f1_admin_functions_complete` | Whoever calls with `STATICCALL`. The behaviour statements hold for these calls too |
| At most 256 elements with 64 KiB in total, labels of at most 1 KiB, at most 128 reserves | `Affordable` | `f5_multicall_complete`, `f22_configuration_complete`, `f28_getters_complete`, `pool_call_complete` | The sender for a batch, the configurator for a label, and for the reserves only a library: it gets the limit of 128 and has to keep it |

The same transaction meets `CALL_GAS`, `Ready` and `Affordable`, and the two calls that the implementation sends in it are `Modest` and `ModestInAll`.

### 2.5 What the statements leave open

In the places below, a statement allows more than one outcome, mostly because the documents do not decide what happens. The bytecode does one definite thing each time. The last column says which. It comes from test runs
(`../rounds/round-04/results/aud4.txt`) unless it says otherwise. The statements in the same row do not prove it.

**The effect or the calls are open:**

| Open point | In Lean | Statements | What the bytecode does |
|---|---|---|---|
| `initialize(address)` while `initializing` is true: the revision becomes 12 or stays as it is, and from revision 12 on the call may also revert, with any data | `initialising`, `MayInitialise` | `f4_initialize`, `pool_call`, both with `_complete`, `i8_direct_write_set`, `pool_writers` | With the right provider it succeeds and writes nothing, at every revision. With another one it reverts with `InvalidAddressesProvider()` |
| The 12 high bytes of the implementation slot after an upgrade: zero, or as they were | `upgrade` | `f1_admin_functions` with `_complete`, `i1_upgrade_authority`, `pool_writers` | Zero (`SSTORE` `0x591`) |
| The words of an old label that the new label does not use: zero, or as they were | `Configured` | `f22_configuration`, `pool_call`, both with `_complete` | Zero (`SSTORE` `0x4f97`) |
| A mode above 2: the call is refused before the questions and the `permit` that come ahead of the library call, or after them | `checkingMode` | `f10_borrow`, `f11_repay`, `pool_call`, all with `_complete`, and `i10_failed_permit_changes_nothing` | Before the question. In `repayWithPermit` after `permit` (`CALL` `0x36f9`) |
| A callee that is needed has no code: the call is refused before this callee is called, or after it, with any data | `CodeRule`, `ask`, `library`, `permitting`, `batching` | `f5_multicall`, `f7_supply` to `f19_rescue_tokens`, `f21_init_reserve` to `f23_configurator_calls`, `f26_account_data`, `f27_reserve_data`, `pool_call`, all with `_complete`, and `i10_failed_permit_changes_nothing` | Before it for `permit` and for the libraries whose answer is ignored. After it for the provider, the ACL manager, the other library calls and the elements of a batch (`docs/LAYOUT.md`, 3.4). No data, but `AddressEmptyCode(address)` for a batch |
| How the proxy tells whether a new implementation has code: by its size or by its hash. Where the two disagree, the upgrade succeeds or reverts | `ifCode`, `AuthorisedUpgrade` | `f1_admin_functions` with `_complete`, `i1_upgrade_authority`, `pool_writers` | By its hash (`EXTCODEHASH` `0x65d`). Read, not run: on a real chain the two never disagree |

**Only the data of the revert is open:**

| The call reverts because | In Lean | Statements | Data in the bytecode |
|---|---|---|---|
| The provider or the ACL manager fails, or its answer is too short or not of the right type | `ask` | `f8_withdraw` to `f15_flash_loan`, `f18_eliminate_deficit`, `f19_rescue_tokens`, `f21_init_reserve` to `f23_configurator_calls`, `f26_account_data`, `f27_reserve_data`, `pool_call`, all with `_complete`, and `i10_failed_permit_changes_nothing` | The data of the failed call. None for a bad answer |
| `G` is set in `flashLoan`, `flashLoanSimple` or `rescueTokens` | `unentered` | `f15_flash_loan`, `f16_flash_loan_simple`, `f19_rescue_tokens`, `pool_call`, all with `_complete` | `ReentrancyGuardReentrantCall()` |
| The answer of a library is too short, or not the `bool` that `initReserve` needs | `closingWith`, `poolScript`, `viewScript` | `f8_withdraw`, `f11_repay`, `f18_eliminate_deficit`, `f21_init_reserve`, `f26_account_data`, `pool_call`, all with `_complete`, and `i10_failed_permit_changes_nothing` | None |
| The mode is above 2 in `repay`, `repayWithPermit` or `repayWithATokens` | `checkingMode`, `repaying` | `f11_repay`, `pool_call`, both with `_complete`, and `i10_failed_permit_changes_nothing` | `Panic(0x21)` |
| The count of reserves is 65,535 and `initReserve` adds one | `poolScript` | `f21_init_reserve`, `pool_call`, both with `_complete` | `Panic(0x11)` |
| An interest view gets a product that does not fit | `viewScript` | `f24_normalized_income`, `f25_normalized_debt`, `pool_call`, all with `_complete` | None |
| The new implementation has no code | `ifCode` | `f1_admin_functions` with `_complete` | "Cannot set a proxy implementation to a non-contract address" |
| The whole call is refused: ether, bad calldata, `G` is set, `initialize` for a second time, a failing batch. A guarded function in a static call is different, see below | `Rejects`, `RevertsWithGas`, `Fails` | refusals, the six with `_reverts`, the three with `_checks_`, `multicall_undone_if_one_fails`, `pool_refuses` | None, with the exceptions below |

The exceptions in the last row:

- While `G` is set: `ReentrancyGuardReentrantCall()`. For `initialize(address)`: "Contract instance has already been initialized". Ether and badly encoded arguments are noticed before both, and then there is no data.
- A batch passes on the data of the element that failed, or gives `FailedCall()` if there is none.
- The proxy's `initialize(address,bytes)` gives `Panic(0x41)` if the length of its `bytes` is 2^64 − 191 or more.
- A bad element, asset or struct member is noticed late. So an earlier check can fail first, with its own data.

For well-formed calls, the behaviour statements prove the first two of these points. Only for `flashLoan`, `flashLoanSimple` and `rescueTokens` they leave the data open too (second row).

**Further points:**

- `guarded_functions_need_writes` says that a guarded function in a static call never succeeds, sends nothing and changes nothing. It leaves open whether the call halts or reverts. In the bytecode it halts at the `TSTORE` `0x3e5a`: there is no data, and no gas is left. Bad arguments or a set `G` make it revert before that.
- `multicall_checks_elements`, `mint_to_treasury_checks_assets`, `configure_emode_checks_members`, `multicall_undone_if_one_fails` and `pool_refuses` say that the call never succeeds and changes nothing. They do not say that it reverts as soon as it has enough gas. In the tests it did.
- For offsets of 2^255 or more (`PointsBack`, 2.1), no statement says which elements of a batch run, with which results and logs, or which label is stored. In the tests the code took the bytes that the signed offset names and did with them what F-5 and F-22 say. If the length there is 2^64 or more, or the bytes end after the calldata, it reverted without data. Before the start of the calldata, an element or label is empty. An empty element makes the batch fail.
- `i8_direct_write_set` says where the code may write, and `i9_outgoing_calls` whom it may call. Mostly they leave the value that is written and the input of the call open. For well-formed calls, the behaviour statements fix both, except for the open points in the first table of this section.
- No statement says that a failed call leaves no logs (`SPEC.md:54`). The EVM sees to that: the caller drops the logs of a failed call, and so does the transaction. For the calls that the Pool itself sends, the statements do say it (`OutCall.reply`). In EthLib the last frame of a failed call can still hold logs, for example that of a batch whose second element fails (`../rounds/round-06/results/aud6.txt`). Nobody gets to see them.
- No statement says how much gas a run uses. None speaks of gas refunds, or of the lists of accounts and storage keys that a transaction has used.

## 3. The specification itself

The specifier never saw the bytecode. But the specification was tested on it, and the specifier corrected it twice from written notes. An independent checker, also blind, accepted the result. So the specification is
no longer purely blind, and every report about it must say so. `docs/SPEC_AMENDMENTS.md` has the notes and the diffs; `docs/PLAN.md`, section 1, has the overview.
