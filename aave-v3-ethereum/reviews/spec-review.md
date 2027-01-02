# Specification and Intent Review, Round 6: `aave-v3-ethereum`

## 1. Executive Summary

**Verdict: ALIGNED.** The 97 locked statements in `AaveV3EthereumVerify/Spec/` say what `docs/SPEC.md` and `docs/THREAT_MODEL.md` ask for. `Summary.lean` proves exactly these statements. Wherever a statement differs from the two documents, `docs/FINDINGS.md` says so, or the tables in `docs/SPEC_DEVIATIONS.md` that it points to.

| Severity | Count | What it means here |
|---|---:|---|
| Critical (P0) | 0 | A statement that hides a bug, or proves something else than it claims |
| Major (P1) | 0 | A requirement that is missing, a condition nobody documents, or a premise that cannot hold |
| Minor (P2) | 5 | Wording, pointers and optional additions (section 7). None is a defect of a statement, and none affects the verdict |

What a reader has to know to use this verdict:

- **Fourteen places in the two intent documents are wrong about the bytecode.** In these places the statements follow the bytecode or leave the point open. All fourteen are listed with the right text (`docs/SPEC_DEVIATIONS.md:14`–`27`) and have a card `[INACCURACY-n]`. Whoever holds the lock on the documents should take them over. Until then, "aligned" means: aligned up to these fourteen corrections.
- **The specification is no longer purely blind.** It was tested on the bytecode and corrected twice before the proofs. Before that, 17 of the 97 statements were false. I undid both corrections in a copy and compared: one statement is gone, which was false (`flash_loan_checks_assets`), and one is new (`multicall_undone_if_one_fails`). No requirement got lost.
- **Reentrancy protection rests on one assumption about other code**: the five libraries do not write the flag `G` (A-1, `docs/SPEC.md:120`). The documents make this assumption themselves. It has not been checked here for the real libraries. The operator reports draft proofs from another project (`[CHECK-13]`).
- **Lending safety is not covered**: health factors, interest accrual, liquidation limits and flash-loan repayment are in code that is not enrolled (`docs/SPEC.md:133`).

**New in this round**: the package leaves two facts open that concern vacuity, and I have now proved both with proofs of my own (section 5). The premise `NoCollision` can hold in a real transaction, and for each of the 69 functions some call meets all premises at once.

Words used here: **the Pool** is the proxy together with the implementation behind it. **The admin** is the admin of the proxy, which is the addresses provider. **`G`** is the reentrancy flag in transient storage. **The 30 functions** are the 27 guarded ones, which set `G` while they run, and `flashLoan`, `flashLoanSimple` and `rescueTokens`, which only check it.

### The checklist at a glance

| # | Question | Answer | Section |
|---:|---|---|---|
| 1 | Was the specification bent to fit the bytecode? | No hidden case. Every place where it follows the bytecode against the text has an entry. No jump target and no measured gas count is in `Spec/` | 2, 6 |
| 2 | Are there sneaky preconditions? | No. All conditions that limit a statement are listed in `docs/SPEC_DEVIATIONS.md`, 2.1 to 2.4. A call with which an attacker leaves them is proved to fail or to change nothing, or it has one of two odd encodings, which are documented | 3 |
| 2 | Is reentrancy covered? | Yes, for each outgoing call, for any callee and any depth. Only A-1 for `G` is assumed | 4 |
| 3 | Is anything vacuous? | No. Every group of premises can hold | 5 |
| 4 | Does `Summary.lean` prove the definitions of `Spec/`? | Yes, all 97, compared as Lean types | 6 |
| 5 | Are the obligations complete, and is an exclusion justified? | 97 obligations cover F-1 to F-28 and I-1 to I-10. Nothing is excluded | 6 |
| 6 | Is every requirement and threat covered? | Yes. No row below is `MISSING_OR_WEAKENED` | 2 |

## 2. Intent Traceability Matrix

Files in the second column are in `AaveV3EthereumVerify/Spec/`. Numbers after a theorem are lines of `AaveV3EthereumVerify/Summary.lean`. Each `f…` statement says what a function does for any amount of gas. The statement with `_complete` adds that the call gets to its end when it has enough.

- `PROVED`: the statement says what the document says. Points that it leaves open are named.
- `DEVIATION_DOCUMENTED`: the document and the bytecode differ, or no statement covers a part. The named entry says so.
- `MISSING_OR_WEAKENED`: a part is missing, and no document says so.

### 2.1 Architecture and common rules

| Requirement | `Spec/` definition | `Summary.lean` theorem | Status | Notes |
|---|---|---|---|---|
| Table of callees that are not enrolled (`SPEC.md:24`–`34`) | `AavePoolEthImpl.lean:504` `AllowedCall`, `:530` `i9_outgoing_calls`; `System.lean:237` `pool_code` | `AavePoolEthImpl_i9_outgoing_calls` (:271), `System_pool_code` (:297) | DEVIATION_DOCUMENTED | The table leaves out the call of the proxy to a new implementation: `[INACCURACY-7]` |
| Fixed provider, rate strategy and libraries. A failed library call passes on its data. A library without code makes the call revert (`SPEC.md:36`) | `Layout.lean:29` `PROVIDER`, `:35` `STRATEGY`, `:44` `LIBRARIES`; `PoolModel.lean:69` `library`; `Run.lean:390` `CodeRule` | `AavePoolEthImpl_f7_supply` (:79) to `AavePoolEthImpl_f19_rescue_tokens` (:151), `AavePoolEthImpl_f21_init_reserve` (:157), `AavePoolEthImpl_f23_configurator_calls` (:169), `AavePoolEthImpl_f26_account_data` (:187) | DEVIATION_DOCUMENTED | Without library code the run can also end out of gas: `[INACCURACY-2]` |
| Implementation slot, immutable admin, transient `G` (`SPEC.md:42`–`44`) | `Layout.lean:69` `IMPLEMENTATION_SLOT`, `:32` `PROXY_ADMIN`, `:73` `GUARD_SLOT` | `AavePoolEth_f1_admin_functions` (:17), `AavePoolEth_i1_upgrade_authority` (:47), `System_pool_writers` (:294) | PROVED | |
| When a reserve is listed (`SPEC.md:50`) | `Layout.lean:181` `Listed` | `AavePoolEthImpl_f22_configuration` (:163), `AavePoolEthImpl_f23_configurator_calls` (:169) | PROVED | The zero address counts as listed while the list is empty: `[WEIRD-10]` |
| Every function of the implementation is non-payable (`SPEC.md:54`) | `AavePoolEthImpl.lean:173` `nonpayable`, `:174` `nonpayable_reverts` | `AavePoolEthImpl_nonpayable` (:205), `AavePoolEthImpl_nonpayable_reverts` (:208) | PROVED | |
| Unknown selectors, short calldata and bad encodings revert (`SPEC.md:54`) | `AavePoolEthImpl.lean:181` `malformed_rejected`, `:182` `malformed_reverts`, `:185` `multicall_checks_elements`, `:201` `mint_to_treasury_checks_assets`, `:206` `configure_emode_checks_members`; `AavePoolEth.lean:147` `f1_malformed_rejected`, `:150` `f1_malformed_reverts` | `AavePoolEthImpl_malformed_rejected` (:211), `AavePoolEthImpl_malformed_reverts` (:214), `AavePoolEthImpl_multicall_checks_elements` (:217), `AavePoolEthImpl_mint_to_treasury_checks_assets` (:223), `AavePoolEthImpl_configure_emode_checks_members` (:226), `AavePoolEth_f1_malformed_rejected` (:23), `AavePoolEth_f1_malformed_reverts` (:26) | DEVIATION_DOCUMENTED | The bytecode accepts some bad encodings: `[INACCURACY-1]`, `[WEIRD-3]`, `[WEIRD-12]`, `[WEIRD-14]` |
| A failed call leaves all **state** unchanged (`SPEC.md:54`) | `Run.lean:416` `StoppedEarly`, `:422` `Reverted`, `:555` `Rejects`, `:571` `Fails`; `AavePoolEthImpl.lean:193` `multicall_undone_if_one_fails`; `System.lean:134` `pool_refuses` | All statements about behaviour and refusals; `AavePoolEthImpl_multicall_undone_if_one_fails` (:220), `System_pool_refuses` (:285) | PROVED | |
| A failed call leaves all **logs** unchanged (`SPEC.md:54`) | `Run.lean:380` `OutCall.reply`, for the calls that the Pool sends | None for the failed call itself | DEVIATION_DOCUMENTED | The EVM drops the logs of a failed call, whatever the code does. Named since this round in `FINDINGS.md:29` and `SPEC_DEVIATIONS.md:225` |
| Guarded: revert if `G` is set, set it, run, clear it, all before any role check (`SPEC.md:54`) | `PoolModel.lean:75` `guarded`, `:85` `closing`, `:95` `configuring` | `AavePoolEthImpl_i7_reentry_rejected` (:247), `AavePoolEthImpl_i7_reentry_reverts` (:250), and the theorems of F-7 to F-14, F-17, F-18 and F-21 to F-23 | PROVED | |
| Arithmetic (`SPEC.md:116`) | `PoolModel.lean:230` `rayMul`, `:234` `normalizedIncome`, `:238` `normalizedDebt`, `:249` `World.reservesList` | `AavePoolEthImpl_f24_normalized_income` (:175), `AavePoolEthImpl_f25_normalized_debt` (:181), `AavePoolEthImpl_f28_getters` (:199), `AavePoolEthImpl_f21_init_reserve` (:157) | DEVIATION_DOCUMENTED | The polynomial of F-25 can overflow, and then the view reverts: `[INACCURACY-10]` |

### 2.2 Functional requirements

A line of `PoolModel.lean` without a name is the start of the reference script of that function.

| Requirement | `Spec/` definition | `Summary.lean` theorem | Status | Notes |
|---|---|---|---|---|
| F-1 Admin functions (`SPEC.md:58`) | `AavePoolEth.lean:106` `adminScript`, `:133` `f1_admin_functions`, `:139` `f1_admin_functions_complete`, `:147` `f1_malformed_rejected`, `:150` `f1_malformed_reverts` | `AavePoolEth_f1_admin_functions` (:17), `AavePoolEth_f1_admin_functions_complete` (:20), `AavePoolEth_f1_malformed_rejected` (:23), `AavePoolEth_f1_malformed_reverts` (:26) | PROVED | Open and listed: the 12 high bytes of the slot, and size against hash as the test for code (`SPEC_DEVIATIONS.md:191`, `:195`) |
| F-2 Delegation (`SPEC.md:59`) | `AavePoolEth.lean:161` `f2_delegation`, `:165` `f2_delegation_complete`, `:169` `f2_admin_cannot_fall_back`, `:175` `f2_admin_cannot_fall_back_complete`; `System.lean:87` `pool_call`, `:108` `pool_call_complete`, `:134` `pool_refuses` | `AavePoolEth_f2_delegation` (:29), `AavePoolEth_f2_delegation_complete` (:32), `AavePoolEth_f2_admin_cannot_fall_back` (:35), `AavePoolEth_f2_admin_cannot_fall_back_complete` (:38), `System_pool_call` (:279), `System_pool_call_complete` (:282), `System_pool_refuses` (:285) | DEVIATION_DOCUMENTED | The proxy answers `initialize(address,bytes)` itself: `[INACCURACY-7]` |
| F-3 Proxy `initialize(address,bytes)` (`SPEC.md:60`) | `AavePoolEth.lean:184` `f3_initialize_rejected`, `:188` `f3_initialize_reverts` | `AavePoolEth_f3_initialize_rejected` (:41), `AavePoolEth_f3_initialize_reverts` (:44) | DEVIATION_DOCUMENTED | It looks only at the low 160 bits of the slot: `[INACCURACY-12]` |
| F-4 `initialize(provider)` (`SPEC.md:64`) | `PoolModel.lean:168` `initialising`; `AavePoolEthImpl.lean:63` `f4_initialize`, `:64` `f4_initialize_complete`, `:220` `i3_initialize_locked`, `:221` `i3_initialize_reverts`, `:229` `i3_initializing_ends_as_it_began` | `AavePoolEthImpl_f4_initialize` (:61), `AavePoolEthImpl_f4_initialize_complete` (:64), `AavePoolEthImpl_i3_initialize_locked` (:229), `AavePoolEthImpl_i3_initialize_reverts` (:232), `AavePoolEthImpl_i3_initializing_ends_as_it_began` (:235) | DEVIATION_DOCUMENTED | It also passes on an account without code, and writes nothing while `initializing` is set: `[INACCURACY-3]`. That the bare implementation is at revision 12 is a fact about the chain: `[CHECK-13]` |
| F-5 `multicall` (`SPEC.md:65`) | `PoolModel.lean:185` `batching`; `AavePoolEthImpl.lean:68` `f5_multicall`, `:69` `f5_multicall_complete`, `:185` `multicall_checks_elements`, `:193` `multicall_undone_if_one_fails`; `System.lean:147` `pool_batch` | `AavePoolEthImpl_f5_multicall` (:67), `AavePoolEthImpl_f5_multicall_complete` (:70), `AavePoolEthImpl_multicall_checks_elements` (:217), `AavePoolEthImpl_multicall_undone_if_one_fails` (:220), `System_pool_batch` (:288) | DEVIATION_DOCUMENTED | For offsets of 2^255 or more no statement says what the elements do. Rollback, sender, writes and calls are proved for them too: `[WEIRD-3]`, `SPEC_DEVIATIONS.md:129` |
| F-6 Position managers (`SPEC.md:66`) | `PoolModel.lean:340`, `:345`; `AavePoolEthImpl.lean:74` `f6_position_managers`, `:75` `f6_position_managers_complete` | `AavePoolEthImpl_f6_position_managers` (:73), `AavePoolEthImpl_f6_position_managers_complete` (:76) | PROVED | The stored byte has to be 0 or 1 (`SPEC_DEVIATIONS.md:152`) |
| F-7 `supply`, `deposit`, `supplyWithPermit` (`SPEC.md:70`) | `PoolModel.lean:350`, `:352`, `:121` `supplying`, `:102` `permitting`; `AavePoolEthImpl.lean:78` `f7_supply`, `:79` `f7_supply_complete` | `AavePoolEthImpl_f7_supply` (:79), `AavePoolEthImpl_f7_supply_complete` (:82) | PROVED | |
| F-8 `withdraw` (`SPEC.md:71`) | `PoolModel.lean:356`; `AavePoolEthImpl.lean:82` `f8_withdraw`, `:83` `f8_withdraw_complete` | `AavePoolEthImpl_f8_withdraw` (:85), `AavePoolEthImpl_f8_withdraw_complete` (:88) | PROVED | The debited account is always the caller |
| F-9 `finalizeTransfer` (`SPEC.md:72`) | `PoolModel.lean:363`; `AavePoolEthImpl.lean:86` `f9_finalize_transfer`, `:87` `f9_finalize_transfer_complete` | `AavePoolEthImpl_f9_finalize_transfer` (:91), `AavePoolEthImpl_f9_finalize_transfer_complete` (:94) | PROVED | |
| F-10 `borrow` (`SPEC.md:73`) | `PoolModel.lean:374`; `AavePoolEthImpl.lean:90` `f10_borrow`, `:91` `f10_borrow_complete` | `AavePoolEthImpl_f10_borrow` (:97), `AavePoolEthImpl_f10_borrow_complete` (:100) | PROVED | Open and listed: whether a mode above 2 is refused before or after the question for the oracle (`SPEC_DEVIATIONS.md:193`) |
| F-11 `repay`, `repayWithPermit`, `repayWithATokens` (`SPEC.md:74`) | `PoolModel.lean:384`, `:386`, `:389`, `:130` `repaying`; `AavePoolEthImpl.lean:95` `f11_repay`, `:96` `f11_repay_complete` | `AavePoolEthImpl_f11_repay` (:103), `AavePoolEthImpl_f11_repay_complete` (:106) | PROVED | As in F-10; `[WEIRD-6]` says what the code does |
| F-12 `liquidationCall` (`SPEC.md:75`) | `PoolModel.lean:392`; `AavePoolEthImpl.lean:99` `f12_liquidation_call`, `:100` `f12_liquidation_call_complete` | `AavePoolEthImpl_f12_liquidation_call` (:109), `AavePoolEthImpl_f12_liquidation_call_complete` (:112) | PROVED | The generated map misses this function, the statements do not: `[INACCURACY-4]` |
| F-13 `setUserUseReserveAsCollateral` and `…OnBehalfOf` (`SPEC.md:76`) | `PoolModel.lean:400`, `:402`, `:142` `settingCollateral`, `:115` `managing`; `AavePoolEthImpl.lean:103` `f13_collateral_flag`, `:104` `f13_collateral_flag_complete` | `AavePoolEthImpl_f13_collateral_flag` (:115), `AavePoolEthImpl_f13_collateral_flag_complete` (:118) | PROVED | |
| F-14 `setUserEMode` and `…OnBehalfOf` (`SPEC.md:77`) | `PoolModel.lean:405`, `:406`, `:150` `settingEMode`; `AavePoolEthImpl.lean:107` `f14_user_emode`, `:108` `f14_user_emode_complete` | `AavePoolEthImpl_f14_user_emode` (:121), `AavePoolEthImpl_f14_user_emode_complete` (:124) | PROVED | |
| F-15 `flashLoan` (`SPEC.md:78`) | `PoolModel.lean:409`, `:80` `unentered`; `AavePoolEthImpl.lean:114` `f15_flash_loan`, `:115` `f15_flash_loan_complete`, `:339` `i7_flag_clear_at_flash_loans` | `AavePoolEthImpl_f15_flash_loan` (:127), `AavePoolEthImpl_f15_flash_loan_complete` (:130), `AavePoolEthImpl_i7_flag_clear_at_flash_loans` (:256), `extra_flash_loan_takes_an_unclean_asset` (:324) | DEVIATION_DOCUMENTED | Asset words with bits above the address are cut, not refused: `[INACCURACY-1]`. Liveness needs cheap callees: `[INACCURACY-9]` |
| F-16 `flashLoanSimple` (`SPEC.md:79`) | `PoolModel.lean:421`; `AavePoolEthImpl.lean:118` `f16_flash_loan_simple`, `:119` `f16_flash_loan_simple_complete` | `AavePoolEthImpl_f16_flash_loan_simple` (:133), `AavePoolEthImpl_f16_flash_loan_simple_complete` (:136) | PROVED | |
| F-17 `mintToTreasury` (`SPEC.md:80`) | `PoolModel.lean:429`; `AavePoolEthImpl.lean:122` `f17_mint_to_treasury`, `:123` `f17_mint_to_treasury_complete`, `:201` `mint_to_treasury_checks_assets` | `AavePoolEthImpl_f17_mint_to_treasury` (:139), `AavePoolEthImpl_f17_mint_to_treasury_complete` (:142), `AavePoolEthImpl_mint_to_treasury_checks_assets` (:223) | PROVED | |
| F-18 `eliminateReserveDeficit` (`SPEC.md:84`) | `PoolModel.lean:433`; `AavePoolEthImpl.lean:126` `f18_eliminate_deficit`, `:127` `f18_eliminate_deficit_complete`, `:265` `i4_role_gating` | `AavePoolEthImpl_f18_eliminate_deficit` (:145), `AavePoolEthImpl_f18_eliminate_deficit_complete` (:148), `AavePoolEthImpl_i4_role_gating` (:238) | PROVED | |
| F-19 `rescueTokens` (`SPEC.md:85`) | `PoolModel.lean:442`; `AavePoolEthImpl.lean:130` `f19_rescue_tokens`, `:131` `f19_rescue_tokens_complete`, `:265` `i4_role_gating` | `AavePoolEthImpl_f19_rescue_tokens` (:151), `AavePoolEthImpl_f19_rescue_tokens_complete` (:154), `AavePoolEthImpl_i4_role_gating` (:238) | PROVED | |
| F-20 Configurator role (`SPEC.md:86`) | `PoolModel.lean:95` `configuring`; `AavePoolEthImpl.lean:265` `i4_role_gating` | `AavePoolEthImpl_f21_init_reserve` (:157), `AavePoolEthImpl_f22_configuration` (:163), `AavePoolEthImpl_f23_configurator_calls` (:169), `AavePoolEthImpl_i4_role_gating` (:238) | PROVED | |
| F-21 `initReserve` (`SPEC.md:87`) | `PoolModel.lean:450`; `AavePoolEthImpl.lean:136` `f21_init_reserve`, `:137` `f21_init_reserve_complete` | `AavePoolEthImpl_f21_init_reserve` (:157), `AavePoolEthImpl_f21_init_reserve_complete` (:160) | PROVED | |
| F-22 Direct configuration writes (`SPEC.md:88`) | `PoolModel.lean:463`, `:196` `settingCategory`, `:206` `Configured`; `AavePoolEthImpl.lean:140` `f22_configuration`, `:141` `f22_configuration_complete`, `:206` `configure_emode_checks_members` | `AavePoolEthImpl_f22_configuration` (:163), `AavePoolEthImpl_f22_configuration_complete` (:166), `AavePoolEthImpl_configure_emode_checks_members` (:226) | DEVIATION_DOCUMENTED | Left open: a label offset of 2^255 or more (`[WEIRD-14]`), and whether the unused words of an old label become zero (`[CHECK-10]`) |
| F-23 Other configurator calls (`SPEC.md:89`) | `PoolModel.lean:482`; `AavePoolEthImpl.lean:144` `f23_configurator_calls`, `:145` `f23_configurator_calls_complete` | `AavePoolEthImpl_f23_configurator_calls` (:169), `AavePoolEthImpl_f23_configurator_calls_complete` (:172) | PROVED | |
| F-24 `getReserveNormalizedIncome` (`SPEC.md:93`) | `PoolModel.lean:234` `normalizedIncome`; `AavePoolEthImpl.lean:151` `f24_normalized_income`, `:152` `f24_normalized_income_complete` | `AavePoolEthImpl_f24_normalized_income` (:175), `AavePoolEthImpl_f24_normalized_income_complete` (:178) | PROVED | Times: `SPEC_DEVIATIONS.md:155` |
| F-25 `getReserveNormalizedVariableDebt` (`SPEC.md:94`) | `PoolModel.lean:238` `normalizedDebt`; `AavePoolEthImpl.lean:155` `f25_normalized_debt`, `:156` `f25_normalized_debt_complete` | `AavePoolEthImpl_f25_normalized_debt` (:181), `AavePoolEthImpl_f25_normalized_debt_complete` (:184) | DEVIATION_DOCUMENTED | The formula is right. It reverts on an overflow that the SPEC rules out: `[INACCURACY-10]` |
| F-26 `getUserAccountData` (`SPEC.md:95`) | `PoolModel.lean:308`; `AavePoolEthImpl.lean:159` `f26_account_data`, `:160` `f26_account_data_complete` | `AavePoolEthImpl_f26_account_data` (:187), `AavePoolEthImpl_f26_account_data_complete` (:190) | PROVED | |
| F-27 `getReserveData` (`SPEC.md:96`) | `PoolModel.lean:287`; `AavePoolEthImpl.lean:163` `f27_reserve_data`, `:164` `f27_reserve_data_complete` | `AavePoolEthImpl_f27_reserve_data` (:193), `AavePoolEthImpl_f27_reserve_data_complete` (:196) | PROVED | |
| F-28 Other getters (`SPEC.md:97`) | `PoolModel.lean:255` `viewScript`; `AavePoolEthImpl.lean:167` `f28_getters`, `:168` `f28_getters_complete` | `AavePoolEthImpl_f28_getters` (:199), `AavePoolEthImpl_f28_getters_complete` (:202) | PROVED | |

### 2.3 Security invariants

| Requirement | `Spec/` definition | `Summary.lean` theorem | Status | Notes |
|---|---|---|---|---|
| I-1 Upgrade authority (`SPEC.md:103`) | `AavePoolEth.lean:207` `i1_upgrade_authority`; `System.lean:210` `pool_writers`, `:188` `code_never_changes` | `AavePoolEth_i1_upgrade_authority` (:47), `System_pool_writers` (:294), `System_code_never_changes` (:291) | DEVIATION_DOCUMENTED | While the slot is empty, anyone can fill it: `[INACCURACY-13]` |
| I-2 Admin separation (`SPEC.md:104`) | `AavePoolEth.lean:223` `i2_admin_never_delegates`, `:238` `i2_others_only_delegate`, `:252` `i2_others_never_administer` | `AavePoolEth_i2_admin_never_delegates` (:50), `AavePoolEth_i2_others_only_delegate` (:53), `AavePoolEth_i2_others_never_administer` (:56) | PROVED | |
| I-3 One-time initialisation (`SPEC.md:105`) | `AavePoolEthImpl.lean:220` `i3_initialize_locked`, `:229` `i3_initializing_ends_as_it_began`, `:441` `revision_never_falls`, `:487` `i8_direct_write_set` | `AavePoolEthImpl_i3_initialize_locked` (:229), `AavePoolEthImpl_i3_initialize_reverts` (:232), `AavePoolEthImpl_i3_initializing_ends_as_it_began` (:235), `AavePoolEthImpl_i8_direct_write_set` (:268), `extra_revision_never_falls` (:335) | DEVIATION_DOCUMENTED | Holds for an account with code, outside of an initialisation: `[INACCURACY-3]`. "False between top-level calls" follows from several theorems: SR6-3 |
| I-4 Role gating (`SPEC.md:106`) | `AavePoolEthImpl.lean:265` `i4_role_gating`, `:250` `Authorised` | `AavePoolEthImpl_i4_role_gating` (:238) | DEVIATION_DOCUMENTED | `G` is written before the role check: `[INACCURACY-13]` |
| I-5 Caller binding (`SPEC.md:107`) | `AavePoolEthImpl.lean:287` `i5_caller_is_named`, `:302` `i5_user_consents`; `System.lean:147` `pool_batch` | `AavePoolEthImpl_i5_caller_is_named` (:241), `AavePoolEthImpl_i5_user_consents` (:244), `System_pool_batch` (:288), and the theorems of F-7 to F-14 | PROVED | Also for calldata that is badly encoded |
| I-6 Position-manager integrity (`SPEC.md:108`) | `AavePoolEthImpl.lean:429` `OwnWrite.approve`, `:432` `OwnWrite.renounce`, `:487` `i8_direct_write_set`, `:302` `i5_user_consents`; `System.lean:210` `pool_writers` | `AavePoolEthImpl_i8_direct_write_set` (:268), `AavePoolEthImpl_i5_user_consents` (:244), `System_pool_writers` (:294), `AavePoolEthImpl_f6_position_managers` (:73) | PROVED | See SR6-2 and SR6-3 |
| I-7 Reentrancy (`SPEC.md:109`) | `AavePoolEthImpl.lean:317` `i7_reentry_rejected`, `:329` `i7_flag_held_at_calls`, `:339` `i7_flag_clear_at_flash_loans`, `:351` `i7_no_write_before_a_call`, `:363` `quiet_functions_never_call`, `:371` `guarded_functions_need_writes`; `System.lean:288` `flag_stays_set`, `:299` `flag_held_during_calls`, `:313` `flag_balanced` | `AavePoolEthImpl_i7_reentry_rejected` (:247), `AavePoolEthImpl_i7_reentry_reverts` (:250), `AavePoolEthImpl_i7_flag_held_at_calls` (:253), `AavePoolEthImpl_i7_flag_clear_at_flash_loans` (:256), `AavePoolEthImpl_i7_no_write_before_a_call` (:259), `AavePoolEthImpl_quiet_functions_never_call` (:262), `AavePoolEthImpl_guarded_functions_need_writes` (:265), `System_flag_stays_set` (:300), `System_flag_held_during_calls` (:303), `System_flag_balanced` (:306) | PROVED | Whole runs under A-1 for `G`, as the SPEC says. Section 4 |
| I-8 Direct write set (`SPEC.md:110`) | `AavePoolEthImpl.lean:383` `OwnWrite`, `:487` `i8_direct_write_set`; `System.lean:210` `pool_writers` | `AavePoolEthImpl_i8_direct_write_set` (:268), `System_pool_writers` (:294) | PROVED | See SR6-2 |
| I-9 No custody by the entry layer (`SPEC.md:111`) | `AavePoolEthImpl.lean:504` `AllowedCall`, `:530` `i9_outgoing_calls`; `System.lean:237` `pool_code` | `AavePoolEthImpl_i9_outgoing_calls` (:271), `System_pool_code` (:297) | PROVED | |
| I-10 Permit is optional (`SPEC.md:112`) | `AavePoolEthImpl.lean:549` `i10_failed_permit_changes_nothing`, `:522` `AllowedCall.permit` | `AavePoolEthImpl_i10_failed_permit_changes_nothing` (:274), `AavePoolEthImpl_i9_outgoing_calls` (:271) | PROVED | |

### 2.4 Assumptions

For an assumption, `PROVED` means: the statements assume no more than the document allows, and where they do assume something, a proved run shows that it can hold.

| Assumption | How `Spec/` uses it | Witness in `Summary.lean` | Status | Notes |
|---|---|---|---|---|
| A-1 Logic libraries (`SPEC.md:120`) | Assumed only for `G`: `System.lean:263` `LibrariesKeepFlag`. Writes of other code are left open by name: `:179` `Foreign` | `extra_premises_hold_together` (:330), `System_NonVacuousWitnesses` (:309) | PROVED | The context in `SPEC.md:121`–`126` is in no statement, as the SPEC asks |
| A-2 Provider and ACL manager (`SPEC.md:127`) | Nothing is assumed. The scripts take whatever word comes back: `PoolModel.lean:56` `ask` | `System_NonVacuousWitnesses` (:309): `System.lean:402` `provider_witness`, `:412` `acl_manager_witness` | PROVED | |
| A-3 Tokens (`SPEC.md:128`) | Nothing is assumed | None needed | PROVED | F-9 and F-10 say what the Pool passes on |
| A-4 `permit` may do anything (`SPEC.md:129`) | Any callee, any gas, any reentry: `PoolModel.lean:102` `permitting`, `System.lean:299` `flag_held_during_calls` | `System_NonVacuousWitnesses` (:309): `System.lean:425` `permit_witness` | PROVED | |

### 2.5 Assets and actors

| Actor or asset | What `THREAT_MODEL.md` demands | `Summary.lean` theorem | Status | Notes |
|---|---|---|---|---|
| Control of the code (`:5`) | Only the admin changes it | `AavePoolEth_i1_upgrade_authority` (:47), `System_code_never_changes` (:291), `System_pool_code` (:297) | DEVIATION_DOCUMENTED | As I-1 |
| Authority over aTokens and debt tokens (`:6`) | Nobody makes the Pool send a token call of their choice | `AavePoolEthImpl_i9_outgoing_calls` (:271), `System_pool_code` (:297) | PROVED | |
| User configuration, eMode, approvals, risk settings (`:7`–`8`) | No foreign write | `AavePoolEthImpl_i8_direct_write_set` (:268), `System_pool_writers` (:294) | PROVED | |
| Arguments for the libraries (`:9`) | They are right | The theorems of F-7 to F-19, F-21, F-23 and F-26 | PROVED | |
| Any account or contract (`:15`) | Never acts as another sender, changes configuration, or upgrades | `AavePoolEthImpl_i5_caller_is_named` (:241), `System_pool_batch` (:288), `AavePoolEthImpl_i4_role_gating` (:238), `AavePoolEth_i2_others_never_administer` (:56) | PROVED | |
| Position manager of `u` (`:16`) | Never withdraws or borrows for `u`, or grants roles | `AavePoolEthImpl_i5_caller_is_named` (:241), `AavePoolEthImpl_f8_withdraw` (:85), `AavePoolEthImpl_f10_borrow` (:97), `AavePoolEthImpl_i8_direct_write_set` (:268) | PROVED | It takes several theorems together: SR6-3 |
| aToken (`:17`) | Only for its own asset | `AavePoolEthImpl_f9_finalize_transfer` (:91) | PROVED | |
| Pool configurator (`:18`) | Never changes user positions directly, the implementation or the initialiser | `AavePoolEthImpl_i8_direct_write_set` (:268), `AavePoolEth_i1_upgrade_authority` (:47), `AavePoolEthImpl_i3_initialize_locked` (:229) | DEVIATION_DOCUMENTED | It can do two things more than the row says: `[INACCURACY-7]` |
| Pool admin (`:19`) | Never configures reserves | `AavePoolEthImpl_i4_role_gating` (:238), `AavePoolEthImpl_f19_rescue_tokens` (:151) | PROVED | |
| Umbrella (`:20`) | Never acts for another account | `AavePoolEthImpl_f18_eliminate_deficit` (:145), `AavePoolEthImpl_i5_caller_is_named` (:241) | PROVED | |
| Flash borrower (`:21`) | Never skips the premium of `flashLoanSimple` | `AavePoolEthImpl_f16_flash_loan_simple` (:133), `AavePoolEthImpl_f15_flash_loan` (:127) | PROVED | Repayment is up to the library (A-1) |
| Proxy admin (`:22`) | Never uses the Pool through the proxy | `AavePoolEth_i2_admin_never_delegates` (:50), `AavePoolEth_f2_admin_cannot_fall_back` (:35) | DEVIATION_DOCUMENTED | It can, with an "upgrade" to the present implementation: `[INACCURACY-6]` |
| A compromised configurator (`:24`) | Cannot move funds with one Pool call | None, since the sentence is false | DEVIATION_DOCUMENTED | One batch can: `[INACCURACY-11]` |

### 2.6 Threats

| Threat (`THREAT_MODEL.md`) | `Spec/` definition | `Summary.lean` theorem | Status | Notes |
|---|---|---|---|---|
| T-1 Unauthorised upgrade (`:36`) | `AavePoolEth.lean:207` `i1_upgrade_authority`, `:184` `f3_initialize_rejected`; `System.lean:134` `pool_refuses`, `:210` `pool_writers`, `:237` `pool_code` | `AavePoolEth_i1_upgrade_authority` (:47), `AavePoolEth_f3_initialize_rejected` (:41), `System_pool_refuses` (:285), `System_pool_writers` (:294), `System_pool_code` (:297) | DEVIATION_DOCUMENTED | `[INACCURACY-13]` |
| T-2 Re-initialisation (`:37`) | `AavePoolEthImpl.lean:220` `i3_initialize_locked`, `:441` `revision_never_falls` | `AavePoolEthImpl_i3_initialize_locked` (:229), `AavePoolEthImpl_i3_initialize_reverts` (:232), `extra_revision_never_falls` (:335) | DEVIATION_DOCUMENTED | `[INACCURACY-3]` |
| T-3 Wrong account debited (`:38`) | `AavePoolEthImpl.lean:82` `f8_withdraw`, `:95` `f11_repay`, `:287` `i5_caller_is_named`, `:302` `i5_user_consents` | `AavePoolEthImpl_f8_withdraw` (:85), `AavePoolEthImpl_f11_repay` (:103), `AavePoolEthImpl_i5_caller_is_named` (:241), `AavePoolEthImpl_i5_user_consents` (:244) | PROVED | |
| T-4 Wrong eMode or configuration slot (`:39`) | `AavePoolEthImpl.lean:78` `f7_supply`, `:86` `f9_finalize_transfer`, `:90` `f10_borrow`, `:99` `f12_liquidation_call` | `AavePoolEthImpl_f7_supply` (:79), `AavePoolEthImpl_f9_finalize_transfer` (:91), `AavePoolEthImpl_f10_borrow` (:97), `AavePoolEthImpl_f12_liquidation_call` (:109) | PROVED | |
| T-5 Sender spoofing in batches (`:40`) | `System.lean:147` `pool_batch`; `AavePoolEthImpl.lean:68` `f5_multicall` | `System_pool_batch` (:288), `AavePoolEthImpl_f5_multicall` (:67) | PROVED | `pool_batch` holds for every calldata |
| T-6 Configuration by a stranger (`:41`) | `AavePoolEthImpl.lean:265` `i4_role_gating`, `:487` `i8_direct_write_set` | `AavePoolEthImpl_i4_role_gating` (:238), `AavePoolEthImpl_i8_direct_write_set` (:268), `System_pool_writers` (:294) | PROVED | |
| T-7 Forged transfer hook (`:42`) | `AavePoolEthImpl.lean:86` `f9_finalize_transfer` | `AavePoolEthImpl_f9_finalize_transfer` (:91) | PROVED | |
| T-8 Reentrancy (`:43`) | I-7 | The theorems of I-7 | PROVED | Section 4 |
| T-9 Position-manager escalation (`:44`) | `PoolModel.lean:115` `managing`; `AavePoolEthImpl.lean:302` `i5_user_consents`, `:429` `OwnWrite.approve`, `:432` `OwnWrite.renounce` | `AavePoolEthImpl_f6_position_managers` (:73), `AavePoolEthImpl_f13_collateral_flag` (:115), `AavePoolEthImpl_f14_user_emode` (:121), `AavePoolEthImpl_i5_user_consents` (:244), `AavePoolEthImpl_i8_direct_write_set` (:268) | PROVED | |
| T-10 Fee waiver abuse (`:45`) | `PoolModel.lean:409`, `:421`; `AavePoolEthImpl.lean:515` `AllowedCall.aclManager` | `AavePoolEthImpl_f15_flash_loan` (:127), `AavePoolEthImpl_f16_flash_loan_simple` (:133), `AavePoolEthImpl_i9_outgoing_calls` (:271) | PROVED | |
| T-11 Permit misuse (`:46`) | `AavePoolEthImpl.lean:549` `i10_failed_permit_changes_nothing`, `:522` `AllowedCall.permit` | `AavePoolEthImpl_i10_failed_permit_changes_nothing` (:274), `AavePoolEthImpl_i9_outgoing_calls` (:271) | PROVED | |
| T-12 Library argument corruption (`:47`) | `PoolModel.lean:331` `poolScript` | The theorems of F-7 to F-19, F-21, F-23 and F-26 | PROVED | I compared all 18 library calls with the SPEC word by word |
| T-13 Direct token call (`:48`) | `AavePoolEthImpl.lean:504` `AllowedCall` | `AavePoolEthImpl_i9_outgoing_calls` (:271) | PROVED | |

### 2.7 Known quirks

| Quirk (`THREAT_MODEL.md`) | Where the statements keep it | Status |
|---|---|---|
| Q-1 No risk checks here (`:59`) | No statement speaks about them | PROVED, nothing to state |
| Q-2 Flash loans do not set `G` (`:60`) | `AavePoolEthImpl_i7_flag_clear_at_flash_loans` (:256). `rescueTokens` does not set it either: `SPEC_DEVIATIONS.md:31` | PROVED |
| Q-3 Functions without a guard (`:61`) | `PoolInterface.lean:271` `GUARDED` leaves them out; `AavePoolEthImpl_f5_multicall` (:67), `AavePoolEthImpl_f6_position_managers` (:73) | PROVED |
| Q-4 A failed `permit` is ignored, and an asset without code reverts (`:62`) | `PoolModel.lean:102` `permitting` with the rule `.required`; `AavePoolEthImpl_i10_failed_permit_changes_nothing` (:274) | PROVED |
| Q-5 A user is not its own manager (`:63`) | `PoolModel.lean:115` `managing` makes no exception for the user | PROVED |
| Q-6 No range checks (`:64`) | `AavePoolEthImpl_f22_configuration` (:163) | PROVED |
| Q-7 `borrow` accepts modes 0 and 1 (`:65`) | `AavePoolEthImpl_f10_borrow` (:97) | PROVED |
| Q-8 Constant of 100 % (`:66`) | `PoolModel.lean:261`; `AavePoolEthImpl_f28_getters` (:199) | PROVED |
| Q-9 Zeros and a mock token in `getReserveData` (`:67`) | `PoolModel.lean:287`; `AavePoolEthImpl_f27_reserve_data` (:193) | PROVED |
| Q-10 Immutable admin, `admin()` by others reverts (`:68`) | `System_pool_refuses` (:285), `AavePoolEth_f2_delegation` (:29) | PROVED |
| Q-11 Meaning of `isolated` (`:69`) | A matter of names. The field is in `AavePoolEthImpl_f22_configuration` (:163) | PROVED, nothing to state |
| Q-12 Approving the current value does nothing (`:70`) | `PoolModel.lean:341`; `AavePoolEthImpl_f6_position_managers` (:73) | PROVED |

## 3. Preconditions

A program listed the hypotheses of all 97 statements, and I read every one. Each one that limits a statement has a row in `docs/SPEC_DEVIATIONS.md`, and `docs/FINDINGS.md:24` points there. The others only say which call or which moment a statement is about, as `SPEC_DEVIATIONS.md:134` explains.

### 3.1 Who can leave the conditions

| Condition | In Lean | Who can leave it | What holds then | Line in `SPEC_DEVIATIONS.md` |
|---|---|---|---|---|
| Arguments are encoded correctly, and there is no ether | `WellFormed` | Any sender | The call fails: `nonpayable`, `malformed_rejected`, `pool_refuses` and the three statements with `_checks_` | `:128` |
| No offset of 2^255 or more inside of an array or struct | `PointsBack` | Any sender, for a batch of their own. The configurator, for a label | Sender, rollback, writes and targets are still proved: `pool_batch`, `multicall_undone_if_one_fails`, `i8_direct_write_set`, `i9_outgoing_calls` | `:129` |
| The run does not stop early | `StoppedEarly` | Any sender, with too little gas or in a static call | Nothing has changed. This is part of the statements themselves | `:127` |
| The call is not `multicall` (for I-5) | written out | Any sender | Each element is a call of its own by the same sender: `pool_batch` | `:131` |
| The sender is not the admin | written out | Only the addresses provider | `f1_admin_functions`, `f2_admin_cannot_fall_back`, `i2_admin_never_delegates` | `:130` |
| Enough gas, small calldata, cheap callees, no static call | `CALL_GAS`, `Ready`, `Modest`, `ModestInAll`, `Affordable` | The sender, or a callee that burns gas | Only the 34 liveness statements ask for it. All safety statements hold without it. For most functions `extra_pool_call_complete_heavy` (:319) asks for less | `:173`–`177` |
| The message is one that the EVM can send | `CallOf`, `AsSent`, `RealSize`, `Undecodable`, depth | Nobody | | `:123`–`126`, `:132` |
| The codes and the implementation slot are in place | `Live`, `SystemDeployed`, `HoldsCode`, `HasCode`, `HasImplementation` | The admin, by an upgrade, or code that is not enrolled | `i1_upgrade_authority`, `code_never_changes` and `pool_code` say how it can happen | `:143`–`146` |
| The storage is as Solidity leaves it: flags are 0 or 1, labels are valid, times are not in the future | `WellFormed`, `Entered`, `Assumes`, `LabelApart`, `CallsInitializeAgain` | Only code that is not enrolled | | `:147`–`155` |
| Other code leaves `G` alone | `LibrariesKeepFlag`, and the earlier callees in `i7_flag_held_at_calls` | Only the libraries, or what the admin installs | This is A-1 | `:162`, `:163` |
| No other code has the Keccak-256 hash of one of the two codes | `NoCollision` | Whoever finds a collision | | `:165` |
| EthLib gives the run an outcome | `Completed`, `Runs`, `EndsAs` | Nobody | The liveness statements prove it | `:156` |

### 3.2 What an attacker might try

| Input | What the statements say |
|---|---|
| Short calldata, unknown selector | Fails and sends nothing: `malformed_rejected`, `pool_refuses` |
| `msg.value != 0` | Fails: `nonpayable`, `f1_malformed_rejected`, `pool_refuses`. Only `upgradeToAndCall` takes ether |
| Bits above an address, a `uint16` or a `bool` | Fails: `malformed_rejected`, `mint_to_treasury_checks_assets`, `configure_emode_checks_members`. One exception: the assets of `flashLoan` (`[INACCURACY-1]`) |
| Equal addresses: sender and recipient, caller and user, user and manager | Covered. No statement asks that two of them differ |
| A contract as the sender, or the Pool itself | Covered. No statement says what kind of account the sender is. Only the admin is treated apart |
| A callee without code (`extcodesize == 0`) | For the calls of the implementation: it never counts as done. That includes `permit` (Q-4). See `Run.lean:390` `CodeRule` and `[CHECK-2]` |
| A reply that is not 32 bytes long, or not of the right type | Too short or wrong: the call reverts. Extra bytes are ignored: `Abi.lean:140`, `:144`, `:148`, `:152` |
| Too little gas for a callee | The callee gets all but one part in 64 (`Run.lean:325`). A `permit` that fails for that reason is ignored like any other, as F-7 and Q-4 say |
| The limit of the call depth | The call counts as failed: `Run.lean:459` |
| Overflow | `rayMul` and the count of reserves revert: `PoolModel.lean:230`, `:457` |
| A static call | No write gets through: `StoppedEarly`, `guarded_functions_need_writes` |
| Reentrancy | Section 4 |

## 4. Reentrancy

None of the theorems below assumes that a callee stays quiet, that the sender is an ordinary account, or that a callee gets little gas. A callee can be any code, gets all but one part in 64 of the gas, and can come back at any depth. The only assumption is that the libraries do not write `G` (A-1). `SPEC.md:120` and `THREAT_MODEL.md:28` make it themselves, and `extra_premises_hold_together` (:330) proves that a real run can meet it, even one in which a library calls back into the Pool.

| Outgoing call | Sent by | What protects assets and permissions meanwhile | Theorems |
|---|---|---|---|
| Proxy to the implementation, `DELEGATECALL` | Every call from anyone but the admin | Only enrolled code runs. The proxy writes nothing before or after | `AavePoolEth_i2_others_only_delegate` (:53), `System_pool_call` (:279), `System_pool_writers` (:294) |
| Proxy to a new implementation, `DELEGATECALL` | `upgradeToAndCall` of the admin | The admin is trusted with this (`THREAT_MODEL.md:22`). The slot already holds the new address | `AavePoolEth_i2_admin_never_delegates` (:50), `AavePoolEth_f1_admin_functions` (:17), `System_pool_code` (:297) |
| Provider, `STATICCALL`. `asset.permit`, `CALL`. Four of the libraries, `DELEGATECALL` | The 27 guarded functions | `G` is set in every frame below, and none of the 30 functions succeeds there | `System_flag_held_during_calls` (:303), `System_flag_stays_set` (:300), `AavePoolEthImpl_i7_flag_held_at_calls` (:253), `AavePoolEthImpl_i7_reentry_rejected` (:247) |
| Provider and ACL manager, `STATICCALL`. FlashLoanLogic, `DELEGATECALL`, and through it the receiver | `flashLoan`, `flashLoanSimple` | Coming back is intended (F-15, Q-2). The Pool's own code has written nothing before the call and writes nothing after it, so it leaves no half-done state. Each call back is an ordinary call with the rights of its own sender | `AavePoolEthImpl_i7_flag_clear_at_flash_loans` (:256), `AavePoolEthImpl_i7_no_write_before_a_call` (:259), `AavePoolEthImpl_i8_direct_write_set` (:268), `System_pool_writers` (:294), `System_flag_balanced` (:306) |
| Provider and ACL manager, `STATICCALL`. PoolLogic, `DELEGATECALL`, and through it a token | `rescueTokens` | Only a pool admin gets to the library. F-19 says that `G` stays clear. The Pool's own code writes nothing | `AavePoolEthImpl_i4_role_gating` (:238), `AavePoolEthImpl_i7_flag_clear_at_flash_loans` (:256), `AavePoolEthImpl_i8_direct_write_set` (:268), `System_pool_writers` (:294) |
| The Pool itself, `DELEGATECALL` | `multicall` | Not guarded (Q-3). Each element is a call by the same sender, and one failure undoes them all | `System_pool_batch` (:288), `AavePoolEthImpl_multicall_undone_if_one_fails` (:220), `AavePoolEthImpl_i8_direct_write_set` (:268) |
| Provider, `STATICCALL`. PoolLogic, `DELEGATECALL` | The views `getReserveData` and `getUserAccountData` | The Pool's own code writes nothing. During another call, a view can show what a library has half done: `[WEIRD-1]` | `AavePoolEthImpl_i7_no_write_before_a_call` (:259), `AavePoolEthImpl_i8_direct_write_set` (:268), `AavePoolEthImpl_i9_outgoing_calls` (:271) |
| None | The other 36 functions of the implementation | They never call out | `AavePoolEthImpl_quiet_functions_never_call` (:262) |
| None | Everything else that the proxy answers itself | It never calls out | `AavePoolEth_i2_admin_never_delegates` (:50), `AavePoolEth_f3_initialize_rejected` (:41), `AavePoolEth_f1_malformed_rejected` (:23) |

**What a callback can still do while `G` is set.** Some functions do not look at `G`. None of them gives a callee more than it already has:

- `approvePositionManager` and `renouncePositionManagerRole` change only the callee's own approvals, or a role that it holds itself (`System_pool_writers`).
- `initialize(address)` fails (`AavePoolEthImpl_i3_initialize_locked`).
- `multicall` is a list of calls by the callee (`System_pool_batch`).
- Views only read, and every function of the proxy fails for anyone but the admin (`System_pool_refuses`).

**`initReserve` writes after its library call**: it raises `_reservesCount` by 1. The script reads the count again after the call (`PoolModel.lean:456`), and `G` is set in between, so nothing is counted twice.

**What the threat model excludes**, and so no theorem covers:

- whether the five libraries leave `G` alone (A-1, `THREAT_MODEL.md:28`; open in `[CHECK-13]`);
- what a library leaves half done when it hands control to a token or to the receiver of a flash loan (`THREAT_MODEL.md:29`, `:74`).

## 5. Vacuity

No premise is contradictory, and there is no placeholder such as `True` in place of a statement. `Spec/` has no `axiom`, `opaque` or `sorry`.

| Premises | Shown to hold by | In the package |
|---|---|---|
| `CallOf`, `Ready`, `Live` in 14 concrete runs, with small contracts in place of each kind of outside code: libraries, provider, ACL manager, a token with `permit`, a new implementation | `System_NonVacuousWitnesses` (:309) | Yes |
| `AsSent`, `LibrariesKeepFlag`, `WellFormed`, `Affordable`, `Modest`, `ModestInAll`, and a set `G`, in one transaction in which the library calls back | `extra_premises_hold_together` (:330) | Yes |
| `NoCollision` for both codes, together with `AsSent`, `Live` and `SystemDeployed`: all premises of `code_never_changes` and `pool_code` | My proof `whole_run_premises_hold`: a transaction that calls `POOL_REVISION()` on the live Pool. Both statements apply to it word for word. `audit.md` reports the same for another transaction | No: SR6-1 |
| For each of the 69 functions: all premises of `pool_call` and `pool_call_complete`, and those of the statements about the implementation (F-4 to F-28) | My proof `premises_for_every_function`, with one concrete call for each function on one live state | No: SR6-1 |
| The calls that are refused: ether, no selector, a bad element, asset or struct member, a second `initialize`, a static call, a set `G` | My proof `refusals_speak_of_real_calls` | No, and not needed: each is a plain example |

**Outside contracts.** The statements assume two things about what code that is not enrolled does in a call: it leaves `G` alone (A-1), and, for liveness only, it leaves the Pool enough gas (`Modest`, `ModestInAll`). The run of `extra_premises_hold_together` meets both, and that is proved in `Proofs/` and exported. `LiquidationLogic` has no run of its own among the witnesses, but no statement assumes anything special about it.

`NoCollision` is not about an outside contract. It says that no frame of the run puts out a code that has the Keccak-256 hash of one of the two pinned codes but is a different one. `docs/FINDINGS.md:561` says openly that the package only tested it. Since it does hold, I count the missing export as an optional addition and not as a defect.

## 6. From the specification to the proofs

**`Summary.lean` proves the definitions of `Spec/`.** A Lean program compared the types of all 102 theorems. 97 of them are, each for itself, exactly one of the 97 obligations. The other five are `all_pinned_code_sizes` (:12) and the four extras (:319, :324, :330, :335), which are no obligations.

**Obligations.** `Spec/obligations.json` names 97 statements. Each requirement from F-1 to F-28 and from I-1 to I-10 has at least two. I compared each statement with the requirements that it names: it says what they say, up to the deviations in section 2. `excluded` is empty, so there is no reason to judge. One entry looks odd at first: `i5_user_consents` is listed for F-8 and would let a position manager withdraw. It follows the words of I-5 (`SPEC.md:107`). The stricter rule of F-8 is in `f8_withdraw` and `i5_caller_is_named`.

**No hidden fit to the bytecode.**

- Of the 146 hexadecimal constants in `Spec/`, only three kinds are not in the intent documents: the two standard selectors `Error(string)` and `Panic(uint256)`, five test addresses, and the opcodes of the small test contracts. No jump target and no instruction address is among them.
- `CALL_GAS` (`Run.lean:224`) is no measured gas count. It is a round upper limit: so much a transaction can still hand over after it has paid for itself and for 64 KiB of calldata (`callGas_fits`, `:228`).
- Where the text and the bytecode differ, the scripts either allow both outcomes (`Script.either`) or follow the bytecode, and each place has an entry (`SPEC_DEVIATIONS.md:190`–`195`, `:201`–`208`).

**The two corrections of the specification** are in `docs/SPEC_AMENDMENTS.md` with notes and diffs. I undid both in a copy. The diffs reverse without a gap, and an older patch fits the result, so I see no change that they leave out. Together they remove one statement and add one. The reasons have cards: `[INACCURACY-1]`, `[INACCURACY-2]`, `[INACCURACY-8]`, `[INACCURACY-9]`. They also made some claims stronger: "enough gas" went from 2^24 down to 15,000,000, and `Live` asks for less than before.

**Intent documents.** `docs/SPEC.md` and `docs/THREAT_MODEL.md` have the hashes in `harness_manifest.json`, and they are older than the first file of the specification. I saw no moved goalpost. Where they are wrong, they were left as they are and the deviation was written down, which is the right way round.

**Gates.** All ten gates of `gate-report.md` pass, among them `spec_lock` and `spec_proof_separation`.

## 7. Spec-Integrity Findings

### P0 (critical)

None.

### P1 (major)

None.

### P2 (minor, optional)

None of these changes what is proved, and none has to be settled before `VERIFIED`. SR6-1 to SR6-3 need no change in `Spec/`. SR6-4 and SR6-5 can wait until the lock is opened for another reason.

**SR6-1: two witnesses are not in the package.** This is the same as AUD-25 in `audit.md`.

- **Where**: `docs/FINDINGS.md:561`, `:562`, `docs/PLAN.md:331`, `docs/SPEC_DEVIATIONS.md:72`. The premise is in `Spec/System.lean:191` and `:241`.
- **What**: the package does not prove that `NoCollision` can hold, nor that some call of each of the 69 functions meets all premises. Both are true: I have proved them (section 5), and `audit.md` reports separate proofs, which I could not see.
- **Suggestion**: export both. The audit names a patch in `/tmp/audit/lean/aud25.patch`. That folder does not exist in my environment, so the patch should be stored under `rounds/` before it is lost.

**SR6-2: two storage entries could share a slot, and the cards say so only for I-1 and I-3.**

- **Where**: said in `docs/FINDINGS.md:497` and `:504`, and in general in `docs/PLAN.md:359`–`360` and `Spec/System.lean:203`–`204`. Not said in `docs/FINDINGS.md:124` (T-9) and `:486`–`491` (`[CHECK-6]`), which rest on I-6 and I-8.
- **What**: the slots of mappings are Keccak-256 hashes. `i8_direct_write_set` and `pool_writers` say which **slots** the code writes. I-6 and I-8 speak about **names**, for example "never writes a user configuration". To get from one to the other, one needs the usual assumption that two entries do not share a slot.
- **A related detail**: the second case of the rule `label` (`Spec/AavePoolEthImpl.lean:408`) lets the code write any word of an old label, however long the storage says it is. If that length is absurd, more than 2^59 words, such a word could be part of another entry. The Pool's own code cannot store such a length, and no real call has the gas to get that far. But `docs/SPEC_DEVIATIONS.md:125` mentions only the rule `wipe`.
- **Why it is no defect**: `SPEC.md:46` defines the entries by the same hashes, and no hypothesis hides anything.
- **Suggestion**: add to `[CHECK-6]`: "For a whole run, I-6 and I-8 also need that no two storage entries share a slot."

**SR6-3: three claims need several theorems, and the findings do not put them together.**

| Claim | Theorems that give it together | What is missing |
|---|---|---|
| A position manager never withdraws for `u` (`THREAT_MODEL.md:16`) | `i5_caller_is_named`, `f8_withdraw`. `i5_user_consents` alone would allow it, since `Spec/AavePoolEthImpl.lean:298` lists `executeWithdraw` | `docs/FINDINGS.md:118` and `:124` do not say which theorem rules it out |
| `initializing` is false between top-level calls (`SPEC.md:105`) | `i3_initializing_ends_as_it_began`, `quiet_functions_never_call`, `i8_direct_write_set`, and A-1 | The argument is only in a comment (`Spec/AavePoolEthImpl.lean:226`–`228`), not in `[CHECK-8]` |
| I-6 and I-8 hold for whole calls (`SPEC.md:120`) | `pool_writers`, and A-1 | `docs/FINDINGS.md:497` explains this step for I-1 only |

- **Why it is no defect**: each theorem is exported, and the last step is one line of reasoning.
- **Suggestion**: put this table into `docs/FINDINGS.md`.

**SR6-4: fifteen comments in the locked files claim too much.**

- **Where**: `docs/SPEC_DEVIATIONS.md:58`–`72` lists them with the right text. Examples are `Spec/AavePoolEth.lean:168`, `Spec/AavePoolEthImpl.lean:219` and `Spec/System.lean:208`.
- **Why it is no defect**: no statement depends on a comment. But whoever reads only `Spec/` gets these points wrong.
- **Suggestion**: correct them when the lock is opened next.

**SR6-5: eight small proofs are in `Spec/`.**

- **Where**: `Spec/Layout.lean:61`, `Spec/Run.lean:109`, `:138`, `:228`, `:296`, `:335`, `:357`, `Spec/AavePoolEthImpl.lean:441`.
- **What**: `AGENTS.md` wants all proofs in `Proofs/`. The gate looks only at imports, and passes.
- **Why it is no defect**: none of them is a premise of a statement, and they use only the allowed axioms. I checked each.
- **Suggestion**: move them when the lock is opened next, or name the exception in `docs/PLAN.md`.

### Findings of round 5

| Finding | Status | How |
|---|---|---|
| SR-1: no witness for `LibrariesKeepFlag` and the other premises of whole runs | Closed | `extra_premises_hold_together` (:330). I had Lean apply five statements to this run word for word |
| SR-2: nothing was said about the logs of a failed call | Closed | `docs/SPEC_DEVIATIONS.md:225`, `docs/FINDINGS.md:29` |
| SR-3: "the revision never decreases" was not exported | Closed | `extra_revision_never_falls` (:335) |
| SR-4, AUD-24: a sentence in `[WEIRD-17]` | Closed | `docs/FINDINGS.md:440` |

## 8. What I checked, and what I did not

| Check | Result |
|---|---|
| SHA-256 of the 13 immutable and the 9 locked files, against `harness_manifest.json` | Equal. There is no extra file in `Spec/` |
| Build from scratch in a copy, `lake build --wfail` | 5,702 jobs, exit code 0, no warning |
| `Test/Axioms.lean` | 186 theorems, only `propext`, `Classical.choice` and `Quot.sound` |
| `Test/Hash.lean` | Both codes have the pinned Keccak-256 hash |
| Forbidden words in `Spec/`, `Code/`, `Evm/`, `Test/` and `Summary.lean`; imports of `Proofs/` in `Spec/` | None |
| `Spec/` read in full three times against both intent documents, and the reference scripts a fourth time | No mismatch beyond the entries named above |
| 69 selectors, argument types, storage slots, struct offsets, 3 events and 11 errors, against Appendix A and B | Equal |
| All 18 library calls, argument by argument | Equal |
| My own proofs (section 5) | Accepted by Lean with warnings as errors, and only the three allowed axioms |
| The workspace, before and after this review | Unchanged: 181 files with the same SHA-256 |

My proofs are in `/tmp/sr6/scratch` of this container, outside of the project, and go away with it unless somebody copies them:

| File | Proves | SHA-256 |
|---|---|---|
| `Collide.lean`, with `Stays.lean` | `whole_run_premises_hold` | `add73c883bc42ff65eb25b4a1ce188d878130eefd7f3705be7bc5a4ffb4f5979` |
| `SFinal.lean`, with `SBase`, `D1`–`D3` and `T1`–`T4` | `premises_for_every_function` | `e284710bb58dcbb628633a772da743e18cb87186f4a13098ebb9010dec06cf35` |
| `RFinal.lean`, with `RBase` and `R1`–`R6` | `refusals_speak_of_real_calls` | `b0d999431efbde96a12c106ecc634dcbd234bb91146d323ba9d812c51302c336` |

**Not checked, or not possible here:**

- **The chain.** I had no network. That the deployed codes, the implementation slot, revision 12 and the eMode labels are as assumed comes from the operator, who read two blocks on 1 January 2027 (`[CHECK-13]`).
- **The five libraries.** Their code is not here, so I could not check A-1.
- **EthLib.** I take its model of the EVM as given. I did not compare it with a client.
- **The test suites** of the prover and the auditors. I read their results but did not run them again.
- **The original blind specification.** It is not stored as a file or a hash. I could only rebuild it from the two diffs.
- **`docs/REPORT_GUIDELINES.md`** does not exist, so this report follows the format in the task.

SPEC_VERDICT: ALIGNED
