import AaveV3EthereumVerify.Proofs.Pool.Framing
import AaveV3EthereumVerify.Proofs.Sym.Guard

/-!
# Badly encoded calls (`AaveV3EthereumVerify.Proofs.Pool.Malformed`)
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Base (U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Proofs.Sym
open AaveV3EthereumVerify.Code.AavePoolEthImpl

variable {M : Msg}

/-- A message that is not refused at once calls a function, without ether. -/
theorem function_of (h : ¬NoFunction M) : M.value = 0 ∧ ∃ f ∈ FUNCTIONS, HasSelector M.calldata f.selector := by
  unfold NoFunction at h
  simp only [ne_eq, not_or, Decidable.not_not, not_forall] at h
  obtain ⟨free, f, hf, has⟩ := h
  exact ⟨free, f, hf, Classical.not_not.mp has⟩

/-- Every path of every function checks the whole frame of its arguments, or reverts, before it does anything. -/
theorem guards_pass : ∀ f ∈ FUNCTIONS, f.tree.guards anySize.L (framedTest f.selector) (known f.selector) = true := by
  decide +kernel

theorem malformed_rejected : AavePoolEthImpl.malformed_rejected :=
  rejects_of fun M _ entry _ entrySubstate _ _ call _ hc path => ⟨anySize, by
    by_cases none : NoFunction M
    · exact good_of_noFunction call none (fun _ _ => rfl) (fun _ _ h => h) path
    · obtain ⟨free, f, hf, has⟩ := function_of none
      exact good_of_fn hf call free has (fun _ _ => rfl) (fun _ _ _ => False)
        (fun e hold => Tree.holds_of_guards hold (fun F hF h => hc (framed_of_test hF has call.calldata h))
          (guards_pass f hf) (known_hold (Nat.lt_trans (selector_small f hf) (by decide)) call free has))
        (fun _ _ _ _ _ _ _ h => h.elim) path⟩

/-- The same for what the executor finds with little gas. -/
def quickGuards (f : Fn) : Bool :=
  (explore quick (fun _ => false) STEPS { facts := known f.selector }).guards quick.L (framedTest f.selector)
    (known f.selector)

-- In four parts, so that the kernel can drop what it has computed.
theorem guards_quick_one : ((FUNCTIONS.take 12).all quickGuards) = true := by decide +kernel
theorem guards_quick_two : (((FUNCTIONS.drop 12).take 12).all quickGuards) = true := by decide +kernel
theorem guards_quick_three : (((FUNCTIONS.drop 24).take 14).all quickGuards) = true := by decide +kernel
theorem guards_quick_four : ((FUNCTIONS.drop 38).all quickGuards) = true := by decide +kernel

theorem guards_quick : ∀ f ∈ FUNCTIONS, quickGuards f = true := by
  have split : FUNCTIONS = FUNCTIONS.take 12 ++ ((FUNCTIONS.drop 12).take 12 ++ ((FUNCTIONS.drop 24).take 14 ++
      FUNCTIONS.drop 38)) := rfl
  intro f hf
  rw [split, List.mem_append, List.mem_append, List.mem_append] at hf
  rcases hf with h | h | h | h
  · exact List.all_eq_true.mp guards_quick_one f h
  · exact List.all_eq_true.mp guards_quick_two f h
  · exact List.all_eq_true.mp guards_quick_three f h
  · exact List.all_eq_true.mp guards_quick_four f h

theorem malformed_reverts : AavePoolEthImpl.malformed_reverts := by
  refine reverts_of (p := quick) STEPS prog_is rfl (by decide) fun M _ _ _ _ call _ hc => ?_
  by_cases none : NoFunction M
  · obtain ⟨F, hF, hold⟩ := facts_of_noFunction call none
    have tree : (explore quick (fun _ => false) STEPS { facts := F }).refuses = true :=
      List.all_eq_true.mp refused_quick F hF
    exact ⟨F, fun e _ => hold e, fun e _ => Tree.holds_of_refuses (fun _ _ h => h) tree⟩
  · obtain ⟨free, f, hf, has⟩ := function_of none
    have facts : ∀ e, (known f.selector).Hold M e := fun e =>
      known_hold (Nat.lt_trans (selector_small f hf) (by decide)) call free has
    exact ⟨known f.selector, fun e _ => facts e, fun e hold => Tree.holds_of_guards hold
      (fun F hF h => hc (framed_of_test hF has call.calldata h)) (guards_quick f hf) (facts e)⟩

end AaveV3EthereumVerify.Proofs.Pool
