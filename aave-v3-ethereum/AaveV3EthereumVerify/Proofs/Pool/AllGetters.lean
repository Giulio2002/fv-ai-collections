import AaveV3EthereumVerify.Proofs.Pool.CategoryData
import AaveV3EthereumVerify.Proofs.Pool.ReservesList

/-!
# F-28: all getters (`AaveV3EthereumVerify.Proofs.Pool.AllGetters`)
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Base (U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.AavePoolEthImpl
open AaveV3EthereumVerify.Proofs.Sym
open AaveV3EthereumVerify.Code.AavePoolEthImpl

variable {M : Msg} {state entry : TransactionState} {substate entrySubstate : Substate} {ended : Frame}

/-- A function without a loop does what the script says, when it serves the request. -/
theorem follows_of_serves {request : Request} {f : Fn} (hf : f ∈ FUNCTIONS) (straight : f.straight = true)
    (call : CallOf CODE M) (entered : Entered Spec.F M state substate entry entrySubstate)
    (wf : WellFormed request M (.of entry M.currentTarget)) (serves : f.Serves request M (.of entry M.currentTarget))
    (completed : Completed M state substate ended) :
    ∃ calls, Runs M state substate entry calls ended ∧
      Follows M state substate ended (poolScript request M (.of entry M.currentTarget)) calls := by
  obtain ⟨rfl, rfl⟩ := entry_eq entered wf.value
  obtain ⟨has, does⟩ := serves
  obtain ⟨calls, stopped, runs, sent, ends, why⟩ := outcome_of_good
    (Q := doing True M entry entrySubstate (poolScript request M (.of entry M.currentTarget))) call entered completed
    fun calls last path => good_of_fn hf call wf.value has doing_start (fun _ _ _ => False)
      (fun e hold => does True entry entrySubstate _ e (.inl trivial) (small_of call hold (by decide) (by decide)) .all)
      (fun i x hx => by rw [loops_of_straight straight] at hx; simp at hx) path
  exact ⟨calls, runs, follows_of_good sent ends why⟩

/-- Every getter returns what the model says. -/
theorem getter_follows {request : Request} (call : CallOf CODE M)
    (entered : Entered Spec.F M state substate entry entrySubstate) (hn : request.call.requirement = 28)
    (wf : WellFormed request M (.of entry M.currentTarget)) (completed : Completed M state substate ended) :
    ∃ calls, Runs M state substate entry calls ended ∧
      Follows M state substate ended (poolScript request M (.of entry M.currentTarget)) calls := by
  obtain ⟨request, label⟩ := request
  cases request with
  | view v =>
    by_cases h1 : ∃ id, v = .getEModeCategoryData id
    · obtain ⟨id, rfl⟩ := h1
      exact category_follows call entered wf completed
    by_cases h2 : ∃ id, v = .getEModeCategoryLabel id
    · obtain ⟨id, rfl⟩ := h2
      exact label_follows call entered wf completed
    by_cases h3 : v = .getReservesList
    · subst h3
      exact reserves_list_follows call entered wf completed
    obtain ⟨f, hf, straight, serves⟩ := getter_serves wf hn (fun id h => h1 ⟨id, h⟩) (fun id h => h2 ⟨id, h⟩) h3
    exact follows_of_serves hf straight call entered wf serves completed
  | _ => cases hn

theorem f28_getters : AavePoolEthImpl.f28_getters :=
  fun _ _ _ _ _ _ _ call entered ⟨hn, wf⟩ completed =>
    let ⟨calls, runs, follows⟩ := getter_follows call entered hn wf completed
    ⟨calls, runs, .inl follows⟩

end AaveV3EthereumVerify.Proofs.Pool
