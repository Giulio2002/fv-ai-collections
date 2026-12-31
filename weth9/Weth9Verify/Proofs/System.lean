import Weth9Verify.Spec.System
import Weth9Verify.Proofs.Dispatch
import Weth9Verify.Proofs.Weth9
import Weth9Verify.Proofs.Exec.Callee
import Weth9Verify.Proofs.Exec.Direct
import Weth9Verify.Proofs.Exec.Effect
import Weth9Verify.Proofs.Exec.Effective
import Weth9Verify.Proofs.Exec.Invariants
import Weth9Verify.Proofs.Exec.Payment
import Weth9Verify.Proofs.Exec.Redeem
import Weth9Verify.Proofs.Exec.Runtime
import Weth9Verify.Proofs.Exec.Transactions
import Weth9Verify.Proofs.Exec.WholeTransactions
import Weth9Verify.Proofs.Exec.Witness
import Weth9Verify.Proofs.Exec.World

/-!
# Project-Wide Composed System Proofs (`Weth9Verify.Proofs.System`)

The locked obligations of `Weth9Verify.Spec.System`, one theorem each.

WETH9 is the only contract here, so the other side of its one `CALL` is arbitrary code. The proofs
compose the two in these steps, all in `Weth9Verify/Proofs/Exec/`:

* `Payment`, `Effect`: one frame of WETH9, for any runner of the messages that it sends.
* `Foreign`: one frame of any other contract, which cannot write the storage of WETH9 or lower its
  balance.
* `Runs`, `Visits`: a whole run, by induction on the depth of the calls.
* `Invariants`: I-1, I-2, I-6 and T-6 for a run. `Direct`: I-2 and I-4 for each function.
* `Effective`: which calls in a run take effect. I-3 and I-4 for a run follow from this.
* `Redeem`: I-7 in one state. `Effective` adds that no run by others can prevent it.
* `Transactions`: I-1 for whole transactions, and so for every reachable state.
* `WholeTransactions`: I-1 to I-4, I-6 and I-7 for one whole transaction (INACCURACY-15).
* `Callee`: one withdrawal that meets all premises of `i5_solvent_with_any_callee`.
-/

namespace Weth9Verify.Proofs.System

theorem all_pinned_code_sizes :
    Weth9Verify.Code.Weth9.CODE.size = Weth9Verify.Code.Weth9.CODE_SIZE :=
  Weth9Verify.Proofs.Weth9.pinned_code_size

/-! ## I-1: solvency -/

theorem i1_documented_runtime : Spec.System.i1_documented_runtime :=
  Proofs.Exec.i1_documented_runtime_holds

theorem i1_base_case : Spec.System.i1_base_case :=
  Proofs.Exec.i1_base_case_holds

theorem i1_solvency_preserved : Spec.System.i1_solvency_preserved :=
  Proofs.Exec.i1_solvency_preserved_holds

theorem i1_solvency_during_run : Spec.System.i1_solvency_during_run :=
  Proofs.Exec.i1_solvency_during_run_holds

theorem i1_solvency_reachable : Spec.System.i1_solvency_reachable :=
  Proofs.Exec.i1_solvency_reachable_holds

/-! ## I-2: exact flow -/

theorem i2_exact_flow : Spec.System.i2_exact_flow :=
  Proofs.Exec.i2_exact_flow_holds

theorem i2_flow_by_function : Spec.System.i2_flow_by_function :=
  Proofs.Exec.i2_flow_by_function_holds

/-! ## I-3 and I-4: who may change what -/

theorem i3_no_unauthorised_debit : Spec.System.i3_no_unauthorised_debit :=
  Proofs.Exec.i3_no_unauthorised_debit_holds

theorem i3_storage_confined : Spec.System.i3_storage_confined :=
  Proofs.Exec.i3_storage_confined_holds

theorem i4_allowance_integrity : Spec.System.i4_allowance_integrity :=
  Proofs.Exec.i4_allowance_integrity_holds

theorem i4_allowance_by_function : Spec.System.i4_allowance_by_function :=
  Proofs.Exec.i4_allowance_by_function_holds

/-! ## I-5: reentrancy -/

theorem i5_debits_before_paying : Spec.System.i5_debits_before_paying :=
  Proofs.Exec.i5_debits_before_paying_holds

theorem i5_writes_nothing_after_paying : Spec.System.i5_writes_nothing_after_paying :=
  Proofs.Exec.i5_writes_nothing_after_paying_holds

theorem i5_solvent_with_any_callee : Spec.System.i5_solvent_with_any_callee :=
  Proofs.Exec.i5_solvent_with_any_callee_holds

/-! ## I-6: no overflow -/

theorem i6_no_overflow : Spec.System.i6_no_overflow :=
  Proofs.Exec.i6_no_overflow_holds

/-! ## I-7: redeemability -/

theorem i7_redeemable : Spec.System.i7_redeemable :=
  Proofs.Exec.i7_redeemable_holds

theorem i7_plain_account_redeems : Spec.System.i7_plain_account_redeems :=
  Proofs.Exec.i7_plain_account_redeems_holds

theorem i7_no_lockout : Spec.System.i7_no_lockout :=
  Proofs.Exec.i7_no_lockout_holds

/-! ## The specifications are not vacuous -/

theorem NonVacuousWitnesses : Spec.System.NonVacuousWitnesses :=
  Proofs.Exec.NonVacuousWitnesses_holds

end Weth9Verify.Proofs.System
