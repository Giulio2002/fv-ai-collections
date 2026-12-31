import Weth9Verify.Summary

/-!
# Axiom Audit

Every theorem in `Summary.lean` must appear below and depend ONLY on
`propext`, `Classical.choice`, and `Quot.sound`.
-/

#print axioms Weth9Verify.Code.Weth9.size_CODE
#print axioms Weth9Verify.Code.Weth9.isValidJumpDest_CODE
#print axioms Weth9Verify.Proofs.Dispatch.Weth9.dest_name
#print axioms Weth9Verify.Proofs.Dispatch.Weth9.dest_approve
#print axioms Weth9Verify.Proofs.Dispatch.Weth9.dest_totalSupply
#print axioms Weth9Verify.Proofs.Dispatch.Weth9.dest_transferFrom
#print axioms Weth9Verify.Proofs.Dispatch.Weth9.dest_withdraw
#print axioms Weth9Verify.Proofs.Dispatch.Weth9.dest_decimals
#print axioms Weth9Verify.Proofs.Dispatch.Weth9.dest_balanceOf
#print axioms Weth9Verify.Proofs.Dispatch.Weth9.dest_symbol
#print axioms Weth9Verify.Proofs.Dispatch.Weth9.dest_transfer
#print axioms Weth9Verify.Proofs.Dispatch.Weth9.dest_deposit
#print axioms Weth9Verify.Proofs.Dispatch.Weth9.dest_allowance
#print axioms Weth9Verify.Summary.all_pinned_code_sizes
#print axioms Weth9Verify.Summary.Weth9_common_failure_changes_nothing
#print axioms Weth9Verify.Summary.Weth9_common_rejects_value
#print axioms Weth9Verify.Summary.Weth9_f1_deposit_effect
#print axioms Weth9Verify.Summary.Weth9_f1_deposit_succeeds
#print axioms Weth9Verify.Summary.Weth9_f2_fallback_effect
#print axioms Weth9Verify.Summary.Weth9_f2_fallback_succeeds
#print axioms Weth9Verify.Summary.Weth9_f3_withdraw_effect
#print axioms Weth9Verify.Summary.Weth9_f3_withdraw_rejects
#print axioms Weth9Verify.Summary.Weth9_f3_withdraw_follows_payment
#print axioms Weth9Verify.Summary.Weth9_f4_approve_effect
#print axioms Weth9Verify.Summary.Weth9_f4_approve_succeeds
#print axioms Weth9Verify.Summary.Weth9_f5_transferFrom_effect
#print axioms Weth9Verify.Summary.Weth9_f5_transferFrom_rejects
#print axioms Weth9Verify.Summary.Weth9_f5_transferFrom_succeeds
#print axioms Weth9Verify.Summary.Weth9_f6_transfer_effect
#print axioms Weth9Verify.Summary.Weth9_f6_transfer_rejects
#print axioms Weth9Verify.Summary.Weth9_f6_transfer_succeeds
#print axioms Weth9Verify.Summary.Weth9_f7_words_effect
#print axioms Weth9Verify.Summary.Weth9_f7_strings_effect
#print axioms Weth9Verify.Summary.Weth9_f7_getters_succeed
#print axioms Weth9Verify.Summary.System_i1_documented_runtime
#print axioms Weth9Verify.Summary.System_i1_base_case
#print axioms Weth9Verify.Summary.System_i1_solvency_preserved
#print axioms Weth9Verify.Summary.System_i1_solvency_during_run
#print axioms Weth9Verify.Summary.System_i1_solvency_reachable
#print axioms Weth9Verify.Summary.System_i2_exact_flow
#print axioms Weth9Verify.Summary.System_i2_flow_by_function
#print axioms Weth9Verify.Summary.System_i3_no_unauthorised_debit
#print axioms Weth9Verify.Summary.System_i3_storage_confined
#print axioms Weth9Verify.Summary.System_i4_allowance_integrity
#print axioms Weth9Verify.Summary.System_i4_allowance_by_function
#print axioms Weth9Verify.Summary.System_i5_debits_before_paying
#print axioms Weth9Verify.Summary.System_i5_writes_nothing_after_paying
#print axioms Weth9Verify.Summary.System_i5_solvent_with_any_callee
#print axioms Weth9Verify.Summary.System_i6_no_overflow
#print axioms Weth9Verify.Summary.System_i7_redeemable
#print axioms Weth9Verify.Summary.System_i7_plain_account_redeems
#print axioms Weth9Verify.Summary.System_i7_no_lockout
#print axioms Weth9Verify.Summary.System_NonVacuousWitnesses
#print axioms Weth9Verify.Summary.ledger_is_trace
#print axioms Weth9Verify.Summary.i7_redeemable_actual
#print axioms Weth9Verify.Summary.i7_no_lockout_actual
#print axioms Weth9Verify.Summary.transaction_is_one_run
#print axioms Weth9Verify.Summary.transaction_keeps_the_invariants
#print axioms Weth9Verify.Summary.i5_premises_have_a_witness
#print axioms Weth9Verify.Summary.gas_bound
#print axioms Weth9Verify.Summary.approve_mints_of_collision
