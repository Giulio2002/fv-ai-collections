import AaveV3EthereumVerify.Proofs.System

/-!
# Verification Summary for `aave-v3-ethereum`

Export every final theorem (system-wide proofs, per-contract specs, security invariants,
and counterexample refutations) from `Proofs/` here, and list EVERY theorem in `Test/Axioms.lean`.
-/

namespace AaveV3EthereumVerify.Summary

theorem all_pinned_code_sizes : AaveV3EthereumVerify.Code.AavePoolEth.CODE.size = AaveV3EthereumVerify.Code.AavePoolEth.CODE_SIZE ∧ AaveV3EthereumVerify.Code.AavePoolEthImpl.CODE.size = AaveV3EthereumVerify.Code.AavePoolEthImpl.CODE_SIZE :=
  AaveV3EthereumVerify.Proofs.System.all_pinned_code_sizes

/-! ## `Spec/AavePoolEth.lean`: the proxy by itself (F-1 to F-3, I-1, I-2) -/

theorem AavePoolEth_f1_admin_functions : AaveV3EthereumVerify.Spec.AavePoolEth.f1_admin_functions :=
  AaveV3EthereumVerify.Proofs.Proxy.f1_admin_functions

theorem AavePoolEth_f1_admin_functions_complete : AaveV3EthereumVerify.Spec.AavePoolEth.f1_admin_functions_complete :=
  AaveV3EthereumVerify.Proofs.Proxy.f1_admin_functions_complete

theorem AavePoolEth_f1_malformed_rejected : AaveV3EthereumVerify.Spec.AavePoolEth.f1_malformed_rejected :=
  AaveV3EthereumVerify.Proofs.Proxy.f1_malformed_rejected

theorem AavePoolEth_f1_malformed_reverts : AaveV3EthereumVerify.Spec.AavePoolEth.f1_malformed_reverts :=
  AaveV3EthereumVerify.Proofs.Proxy.f1_malformed_reverts

theorem AavePoolEth_f2_delegation : AaveV3EthereumVerify.Spec.AavePoolEth.f2_delegation :=
  AaveV3EthereumVerify.Proofs.Proxy.f2_delegation

theorem AavePoolEth_f2_delegation_complete : AaveV3EthereumVerify.Spec.AavePoolEth.f2_delegation_complete :=
  AaveV3EthereumVerify.Proofs.Proxy.f2_delegation_complete

theorem AavePoolEth_f2_admin_cannot_fall_back : AaveV3EthereumVerify.Spec.AavePoolEth.f2_admin_cannot_fall_back :=
  AaveV3EthereumVerify.Proofs.Proxy.f2_admin_cannot_fall_back

theorem AavePoolEth_f2_admin_cannot_fall_back_complete : AaveV3EthereumVerify.Spec.AavePoolEth.f2_admin_cannot_fall_back_complete :=
  AaveV3EthereumVerify.Proofs.Proxy.f2_admin_cannot_fall_back_complete

theorem AavePoolEth_f3_initialize_rejected : AaveV3EthereumVerify.Spec.AavePoolEth.f3_initialize_rejected :=
  AaveV3EthereumVerify.Proofs.Proxy.f3_initialize_rejected

theorem AavePoolEth_f3_initialize_reverts : AaveV3EthereumVerify.Spec.AavePoolEth.f3_initialize_reverts :=
  AaveV3EthereumVerify.Proofs.Proxy.f3_initialize_reverts

theorem AavePoolEth_i1_upgrade_authority : AaveV3EthereumVerify.Spec.AavePoolEth.i1_upgrade_authority :=
  AaveV3EthereumVerify.Proofs.Proxy.i1_upgrade_authority

theorem AavePoolEth_i2_admin_never_delegates : AaveV3EthereumVerify.Spec.AavePoolEth.i2_admin_never_delegates :=
  AaveV3EthereumVerify.Proofs.Proxy.i2_admin_never_delegates

theorem AavePoolEth_i2_others_only_delegate : AaveV3EthereumVerify.Spec.AavePoolEth.i2_others_only_delegate :=
  AaveV3EthereumVerify.Proofs.Proxy.i2_others_only_delegate

theorem AavePoolEth_i2_others_never_administer : AaveV3EthereumVerify.Spec.AavePoolEth.i2_others_never_administer :=
  AaveV3EthereumVerify.Proofs.Proxy.i2_others_never_administer

/-! ## `Spec/AavePoolEthImpl.lean`: the implementation by itself (F-4 to F-28, I-3 to I-10) -/

theorem AavePoolEthImpl_f4_initialize : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f4_initialize :=
  AaveV3EthereumVerify.Proofs.Pool.f4_initialize

theorem AavePoolEthImpl_f4_initialize_complete : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f4_initialize_complete :=
  AaveV3EthereumVerify.Proofs.Pool.f4_initialize_complete

theorem AavePoolEthImpl_f5_multicall : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f5_multicall :=
  AaveV3EthereumVerify.Proofs.Pool.f5_multicall

theorem AavePoolEthImpl_f5_multicall_complete : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f5_multicall_complete :=
  AaveV3EthereumVerify.Proofs.Pool.f5_multicall_complete

theorem AavePoolEthImpl_f6_position_managers : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f6_position_managers :=
  AaveV3EthereumVerify.Proofs.Pool.f6_position_managers

theorem AavePoolEthImpl_f6_position_managers_complete : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f6_position_managers_complete :=
  AaveV3EthereumVerify.Proofs.Pool.f6_position_managers_complete

theorem AavePoolEthImpl_f7_supply : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f7_supply :=
  AaveV3EthereumVerify.Proofs.Pool.f7_supply

theorem AavePoolEthImpl_f7_supply_complete : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f7_supply_complete :=
  AaveV3EthereumVerify.Proofs.Pool.f7_supply_complete

theorem AavePoolEthImpl_f8_withdraw : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f8_withdraw :=
  AaveV3EthereumVerify.Proofs.Pool.f8_withdraw

theorem AavePoolEthImpl_f8_withdraw_complete : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f8_withdraw_complete :=
  AaveV3EthereumVerify.Proofs.Pool.f8_withdraw_complete

theorem AavePoolEthImpl_f9_finalize_transfer : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f9_finalize_transfer :=
  AaveV3EthereumVerify.Proofs.Pool.f9_finalize_transfer

theorem AavePoolEthImpl_f9_finalize_transfer_complete : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f9_finalize_transfer_complete :=
  AaveV3EthereumVerify.Proofs.Pool.f9_finalize_transfer_complete

theorem AavePoolEthImpl_f10_borrow : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f10_borrow :=
  AaveV3EthereumVerify.Proofs.Pool.f10_borrow

theorem AavePoolEthImpl_f10_borrow_complete : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f10_borrow_complete :=
  AaveV3EthereumVerify.Proofs.Pool.f10_borrow_complete

theorem AavePoolEthImpl_f11_repay : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f11_repay :=
  AaveV3EthereumVerify.Proofs.Pool.f11_repay

theorem AavePoolEthImpl_f11_repay_complete : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f11_repay_complete :=
  AaveV3EthereumVerify.Proofs.Pool.f11_repay_complete

theorem AavePoolEthImpl_f12_liquidation_call : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f12_liquidation_call :=
  AaveV3EthereumVerify.Proofs.Pool.f12_liquidation_call

theorem AavePoolEthImpl_f12_liquidation_call_complete : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f12_liquidation_call_complete :=
  AaveV3EthereumVerify.Proofs.Pool.f12_liquidation_call_complete

theorem AavePoolEthImpl_f13_collateral_flag : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f13_collateral_flag :=
  AaveV3EthereumVerify.Proofs.Pool.f13_collateral_flag

theorem AavePoolEthImpl_f13_collateral_flag_complete : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f13_collateral_flag_complete :=
  AaveV3EthereumVerify.Proofs.Pool.f13_collateral_flag_complete

theorem AavePoolEthImpl_f14_user_emode : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f14_user_emode :=
  AaveV3EthereumVerify.Proofs.Pool.f14_user_emode

theorem AavePoolEthImpl_f14_user_emode_complete : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f14_user_emode_complete :=
  AaveV3EthereumVerify.Proofs.Pool.f14_user_emode_complete

theorem AavePoolEthImpl_f15_flash_loan : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f15_flash_loan :=
  AaveV3EthereumVerify.Proofs.Pool.f15_flash_loan

theorem AavePoolEthImpl_f15_flash_loan_complete : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f15_flash_loan_complete :=
  AaveV3EthereumVerify.Proofs.Pool.f15_flash_loan_complete

theorem AavePoolEthImpl_f16_flash_loan_simple : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f16_flash_loan_simple :=
  AaveV3EthereumVerify.Proofs.Pool.f16_flash_loan_simple

theorem AavePoolEthImpl_f16_flash_loan_simple_complete : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f16_flash_loan_simple_complete :=
  AaveV3EthereumVerify.Proofs.Pool.f16_flash_loan_simple_complete

theorem AavePoolEthImpl_f17_mint_to_treasury : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f17_mint_to_treasury :=
  AaveV3EthereumVerify.Proofs.Pool.f17_mint_to_treasury

theorem AavePoolEthImpl_f17_mint_to_treasury_complete : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f17_mint_to_treasury_complete :=
  AaveV3EthereumVerify.Proofs.Pool.f17_mint_to_treasury_complete

theorem AavePoolEthImpl_f18_eliminate_deficit : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f18_eliminate_deficit :=
  AaveV3EthereumVerify.Proofs.Pool.f18_eliminate_deficit

theorem AavePoolEthImpl_f18_eliminate_deficit_complete : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f18_eliminate_deficit_complete :=
  AaveV3EthereumVerify.Proofs.Pool.f18_eliminate_deficit_complete

theorem AavePoolEthImpl_f19_rescue_tokens : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f19_rescue_tokens :=
  AaveV3EthereumVerify.Proofs.Pool.f19_rescue_tokens

theorem AavePoolEthImpl_f19_rescue_tokens_complete : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f19_rescue_tokens_complete :=
  AaveV3EthereumVerify.Proofs.Pool.f19_rescue_tokens_complete

theorem AavePoolEthImpl_f21_init_reserve : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f21_init_reserve :=
  AaveV3EthereumVerify.Proofs.Pool.f21_init_reserve

theorem AavePoolEthImpl_f21_init_reserve_complete : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f21_init_reserve_complete :=
  AaveV3EthereumVerify.Proofs.Pool.f21_init_reserve_complete

theorem AavePoolEthImpl_f22_configuration : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f22_configuration :=
  AaveV3EthereumVerify.Proofs.Pool.f22_configuration

theorem AavePoolEthImpl_f22_configuration_complete : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f22_configuration_complete :=
  AaveV3EthereumVerify.Proofs.Pool.f22_configuration_complete

theorem AavePoolEthImpl_f23_configurator_calls : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f23_configurator_calls :=
  AaveV3EthereumVerify.Proofs.Pool.f23_configurator_calls

theorem AavePoolEthImpl_f23_configurator_calls_complete : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f23_configurator_calls_complete :=
  AaveV3EthereumVerify.Proofs.Pool.f23_configurator_calls_complete

theorem AavePoolEthImpl_f24_normalized_income : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f24_normalized_income :=
  AaveV3EthereumVerify.Proofs.Pool.f24_normalized_income

theorem AavePoolEthImpl_f24_normalized_income_complete : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f24_normalized_income_complete :=
  AaveV3EthereumVerify.Proofs.Pool.f24_normalized_income_complete

theorem AavePoolEthImpl_f25_normalized_debt : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f25_normalized_debt :=
  AaveV3EthereumVerify.Proofs.Pool.f25_normalized_debt

theorem AavePoolEthImpl_f25_normalized_debt_complete : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f25_normalized_debt_complete :=
  AaveV3EthereumVerify.Proofs.Pool.f25_normalized_debt_complete

theorem AavePoolEthImpl_f26_account_data : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f26_account_data :=
  AaveV3EthereumVerify.Proofs.Pool.f26_account_data

theorem AavePoolEthImpl_f26_account_data_complete : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f26_account_data_complete :=
  AaveV3EthereumVerify.Proofs.Pool.f26_account_data_complete

theorem AavePoolEthImpl_f27_reserve_data : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f27_reserve_data :=
  AaveV3EthereumVerify.Proofs.Pool.f27_reserve_data

theorem AavePoolEthImpl_f27_reserve_data_complete : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f27_reserve_data_complete :=
  AaveV3EthereumVerify.Proofs.Pool.f27_reserve_data_complete

theorem AavePoolEthImpl_f28_getters : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f28_getters :=
  AaveV3EthereumVerify.Proofs.Pool.f28_getters

theorem AavePoolEthImpl_f28_getters_complete : AaveV3EthereumVerify.Spec.AavePoolEthImpl.f28_getters_complete :=
  AaveV3EthereumVerify.Proofs.Pool.f28_getters_complete

theorem AavePoolEthImpl_nonpayable : AaveV3EthereumVerify.Spec.AavePoolEthImpl.nonpayable :=
  AaveV3EthereumVerify.Proofs.Pool.nonpayable

theorem AavePoolEthImpl_nonpayable_reverts : AaveV3EthereumVerify.Spec.AavePoolEthImpl.nonpayable_reverts :=
  AaveV3EthereumVerify.Proofs.Pool.nonpayable_reverts

theorem AavePoolEthImpl_malformed_rejected : AaveV3EthereumVerify.Spec.AavePoolEthImpl.malformed_rejected :=
  AaveV3EthereumVerify.Proofs.Pool.malformed_rejected

theorem AavePoolEthImpl_malformed_reverts : AaveV3EthereumVerify.Spec.AavePoolEthImpl.malformed_reverts :=
  AaveV3EthereumVerify.Proofs.Pool.malformed_reverts

theorem AavePoolEthImpl_multicall_checks_elements : AaveV3EthereumVerify.Spec.AavePoolEthImpl.multicall_checks_elements :=
  AaveV3EthereumVerify.Proofs.Pool.multicall_checks_elements

theorem AavePoolEthImpl_multicall_undone_if_one_fails : AaveV3EthereumVerify.Spec.AavePoolEthImpl.multicall_undone_if_one_fails :=
  AaveV3EthereumVerify.Proofs.Pool.multicall_undone_if_one_fails

theorem AavePoolEthImpl_mint_to_treasury_checks_assets : AaveV3EthereumVerify.Spec.AavePoolEthImpl.mint_to_treasury_checks_assets :=
  AaveV3EthereumVerify.Proofs.Pool.mint_to_treasury_checks_assets

theorem AavePoolEthImpl_configure_emode_checks_members : AaveV3EthereumVerify.Spec.AavePoolEthImpl.configure_emode_checks_members :=
  AaveV3EthereumVerify.Proofs.Pool.configure_emode_checks_members

theorem AavePoolEthImpl_i3_initialize_locked : AaveV3EthereumVerify.Spec.AavePoolEthImpl.i3_initialize_locked :=
  AaveV3EthereumVerify.Proofs.Pool.i3_initialize_locked

theorem AavePoolEthImpl_i3_initialize_reverts : AaveV3EthereumVerify.Spec.AavePoolEthImpl.i3_initialize_reverts :=
  AaveV3EthereumVerify.Proofs.Pool.i3_initialize_reverts

theorem AavePoolEthImpl_i3_initializing_ends_as_it_began : AaveV3EthereumVerify.Spec.AavePoolEthImpl.i3_initializing_ends_as_it_began :=
  AaveV3EthereumVerify.Proofs.Pool.i3_initializing_ends_as_it_began

theorem AavePoolEthImpl_i4_role_gating : AaveV3EthereumVerify.Spec.AavePoolEthImpl.i4_role_gating :=
  AaveV3EthereumVerify.Proofs.Pool.i4_role_gating

theorem AavePoolEthImpl_i5_caller_is_named : AaveV3EthereumVerify.Spec.AavePoolEthImpl.i5_caller_is_named :=
  AaveV3EthereumVerify.Proofs.Pool.i5_caller_is_named

theorem AavePoolEthImpl_i5_user_consents : AaveV3EthereumVerify.Spec.AavePoolEthImpl.i5_user_consents :=
  AaveV3EthereumVerify.Proofs.Pool.i5_user_consents

theorem AavePoolEthImpl_i7_reentry_rejected : AaveV3EthereumVerify.Spec.AavePoolEthImpl.i7_reentry_rejected :=
  AaveV3EthereumVerify.Proofs.Pool.i7_reentry_rejected

theorem AavePoolEthImpl_i7_reentry_reverts : AaveV3EthereumVerify.Spec.AavePoolEthImpl.i7_reentry_reverts :=
  AaveV3EthereumVerify.Proofs.Pool.i7_reentry_reverts

theorem AavePoolEthImpl_i7_flag_held_at_calls : AaveV3EthereumVerify.Spec.AavePoolEthImpl.i7_flag_held_at_calls :=
  AaveV3EthereumVerify.Proofs.Pool.i7_flag_held_at_calls

theorem AavePoolEthImpl_i7_flag_clear_at_flash_loans : AaveV3EthereumVerify.Spec.AavePoolEthImpl.i7_flag_clear_at_flash_loans :=
  AaveV3EthereumVerify.Proofs.Pool.i7_flag_clear_at_flash_loans

theorem AavePoolEthImpl_i7_no_write_before_a_call : AaveV3EthereumVerify.Spec.AavePoolEthImpl.i7_no_write_before_a_call :=
  AaveV3EthereumVerify.Proofs.Pool.i7_no_write_before_a_call

theorem AavePoolEthImpl_quiet_functions_never_call : AaveV3EthereumVerify.Spec.AavePoolEthImpl.quiet_functions_never_call :=
  AaveV3EthereumVerify.Proofs.Pool.quiet_functions_never_call

theorem AavePoolEthImpl_guarded_functions_need_writes : AaveV3EthereumVerify.Spec.AavePoolEthImpl.guarded_functions_need_writes :=
  AaveV3EthereumVerify.Proofs.Pool.guarded_functions_need_writes

theorem AavePoolEthImpl_i8_direct_write_set : AaveV3EthereumVerify.Spec.AavePoolEthImpl.i8_direct_write_set :=
  AaveV3EthereumVerify.Proofs.Pool.i8_direct_write_set

theorem AavePoolEthImpl_i9_outgoing_calls : AaveV3EthereumVerify.Spec.AavePoolEthImpl.i9_outgoing_calls :=
  AaveV3EthereumVerify.Proofs.Pool.i9_outgoing_calls

theorem AavePoolEthImpl_i10_failed_permit_changes_nothing : AaveV3EthereumVerify.Spec.AavePoolEthImpl.i10_failed_permit_changes_nothing :=
  AaveV3EthereumVerify.Proofs.Pool.i10_failed_permit_changes_nothing

/-! ## `Spec/System.lean`: both contracts together, and whole runs -/

theorem System_pool_call : AaveV3EthereumVerify.Spec.System.pool_call :=
  AaveV3EthereumVerify.Proofs.Both.pool_call

theorem System_pool_call_complete : AaveV3EthereumVerify.Spec.System.pool_call_complete :=
  AaveV3EthereumVerify.Proofs.Both.pool_call_complete

theorem System_pool_refuses : AaveV3EthereumVerify.Spec.System.pool_refuses :=
  AaveV3EthereumVerify.Proofs.Both.pool_refuses

theorem System_pool_batch : AaveV3EthereumVerify.Spec.System.pool_batch :=
  AaveV3EthereumVerify.Proofs.Both.pool_batch

theorem System_code_never_changes : AaveV3EthereumVerify.Spec.System.code_never_changes :=
  AaveV3EthereumVerify.Proofs.Both.code_never_changes

theorem System_pool_writers : AaveV3EthereumVerify.Spec.System.pool_writers :=
  AaveV3EthereumVerify.Proofs.Both.pool_writers

theorem System_pool_code : AaveV3EthereumVerify.Spec.System.pool_code :=
  AaveV3EthereumVerify.Proofs.Both.pool_code

theorem System_flag_stays_set : AaveV3EthereumVerify.Spec.System.flag_stays_set :=
  AaveV3EthereumVerify.Proofs.Both.flag_stays_set

theorem System_flag_held_during_calls : AaveV3EthereumVerify.Spec.System.flag_held_during_calls :=
  AaveV3EthereumVerify.Proofs.Both.flag_held_during_calls

theorem System_flag_balanced : AaveV3EthereumVerify.Spec.System.flag_balanced :=
  AaveV3EthereumVerify.Proofs.Both.flag_balanced

theorem System_NonVacuousWitnesses : AaveV3EthereumVerify.Spec.System.NonVacuousWitnesses :=
  AaveV3EthereumVerify.Proofs.Both.NonVacuousWitnesses

/-! ## Extras, which are no obligations

`Spec/` is locked, so the statements of the first three are in `Proofs/Both/HeavyLibraries.lean`, `Proofs/Both/UncleanAsset.lean` and
`Proofs/Both/PremisesHold.lean`. The last one is a theorem of `Spec/AavePoolEthImpl.lean`. -/

/-- `pool_call_complete` also holds if the library uses all the gas that it gets, for all functions but `multicall`, `flashLoan` and
`configureEModeCategory`. -/
theorem extra_pool_call_complete_heavy : AaveV3EthereumVerify.Proofs.Both.PoolCallCompleteHeavy :=
  AaveV3EthereumVerify.Proofs.Both.pool_call_complete_heavy

/-- `[INACCURACY-1]` in `docs/FINDINGS.md`: a transaction to the two contracts, with an asset word that is no address, succeeds. Small
test contracts stand in for the provider, the ACL manager and the library. -/
theorem extra_flash_loan_takes_an_unclean_asset : AaveV3EthereumVerify.Proofs.Both.FlashLoanTakesAnUncleanAsset :=
  AaveV3EthereumVerify.Proofs.Both.flash_loan_takes_an_unclean_asset

/-- The premises `LibrariesKeepFlag`, `AsSent`, `WellFormed`, `Affordable`, `Modest` and `ModestInAll` hold in a real run. They all hold
in one transaction to the two contracts, in which the supply library calls back into the Pool. Small test contracts stand in for the
token and the library. -/
theorem extra_premises_hold_together : AaveV3EthereumVerify.Proofs.Both.PremisesHoldTogether :=
  AaveV3EthereumVerify.Proofs.Both.premises_hold_together

/-- I-3: no write of `initialize` lowers the revision of an account with code. `OwnWrite` lists the writes, by `i8_direct_write_set` and
`pool_writers`. `settled` leaves out a revision above 12 with an initialisation in progress, and no such write leads there. -/
theorem extra_revision_never_falls {message : AaveV3EthereumVerify.Spec.Msg} {w after : AaveV3EthereumVerify.Spec.World}
    (write : AaveV3EthereumVerify.Spec.AavePoolEthImpl.OwnWrite message w after)
    (function : AaveV3EthereumVerify.Spec.HasSelector message.calldata AaveV3EthereumVerify.Spec.INITIALIZE)
    (code : AaveV3EthereumVerify.Spec.HasCode w.base message.currentTarget)
    (settled : w.revision ≤ AaveV3EthereumVerify.Spec.REVISION ∨ ¬w.Initializing) :
    w.revision ≤ after.revision ∧ (after.revision ≤ AaveV3EthereumVerify.Spec.REVISION ∨ ¬after.Initializing) :=
  AaveV3EthereumVerify.Spec.AavePoolEthImpl.revision_never_falls write function code settled

end AaveV3EthereumVerify.Summary
