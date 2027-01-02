import AaveV3EthereumVerify.Proofs.Sym.Ready
import AaveV3EthereumVerify.Proofs.Sym.Check

/-!
# Messages that the code refuses (`AaveV3EthereumVerify.Proofs.Sym.Refuse`)

`refusing` is the goal that a run sends nothing and ends in a revert, or stops early. It gives `Rejects`, and with
enough gas `RevertsWithGas`.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Spec

variable {p : Par} {M : Msg} {bound : Nat} {Q : Goal} {code : ByteArray}
  {state entry : TransactionState} {substate entrySubstate : Substate}

/-- Every run of a message with the facts `F0` meets the goal, if what the executor finds for them does. -/
theorem good_of_facts (fits : p.Fits M) (holds : p.Holds M) (n : Nat) {F0 : Facts}
    (hF : ∀ e, p.L.Hold M e → F0.Hold M e) (sent : Q.At M (.start M entry))
    (tree : ∀ e, p.L.Hold M e → (explore p (fun _ => false) n { facts := F0 }).holds (fun _ _ => False) Q M
      entrySubstate.logs e (.start M entry))
    {calls : List OutCall} {last : Frame} {runChild : MessageRunner Spec.F Nat bound}
    (path : Path (runChild) (firstFrame M entry entrySubstate) calls last)
    (real : ∀ oc ∈ calls, RealCall p.L oc) : Good p M Q calls last :=
  explore_sound fits (fun _ => false) n { facts := F0 } (fun _ _ _ => False) .start (.start M entry) _
    (sat_start holds hF) sent (fun _ e₁ _ _ sat _ h => (h e₁ (.refl sat.hold)).elim) (fun e he => tree e he.hold)
    runChild calls last path real

/-- The run sends nothing, and ends in a revert. With `static`, it may stop at a write in a static call. -/
def refusing (static : Prop) : Goal where
  stop _ b := b.error = some .revert
  sent calls _ := calls = []
  wrote _ _ _ := True
  static := static

theorem reverted_of_ends {stopped ended : Frame} (h : stopped.error = some .revert)
    (ends : Ends state stopped ended) : Reverted state ended := by
  rcases ends with ⟨h', -⟩ | ⟨x, hx, he, -, reads⟩
  · rw [h] at h'; cases h'
  · rw [h] at hx; cases hx; exact ⟨he, reads⟩

/-- The code rejects the calls whose runs all meet `refusing`. -/
theorem rejects_of {covers : Msg → World → Prop}
    (h : ∀ (M : Msg) (state entry : TransactionState) (substate entrySubstate : Substate) (calls : List OutCall)
      (last : Frame), CallOf code M → Entered F M state substate entry entrySubstate →
      covers M (.of entry M.currentTarget) →
      Path (processRunner F M.gas) (firstFrame M entry entrySubstate) calls last →
      ∃ p : Par, Good p M (refusing True) calls last) : Rejects code covers := by
  intro M state entry substate entrySubstate ended call entered hc completed
  obtain ⟨calls, stopped, runs, path, halted, rolled⟩ := stopped_of_completed call.noPrecompile entered completed
  obtain ⟨p, good⟩ := h M state entry substate entrySubstate calls stopped call entered hc path
  obtain rfl : calls = [] := good.sent
  have ends := ends_of_completed completed rolled
  refine ⟨runs, ?_⟩
  rcases good.stop halted with early | stop
  · exact .inl (StoppedEarly.of_early early ends)
  · exact .inr (reverted_of_ends stop ends)

/-- With enough gas the code reverts on these calls, if what the executor finds for their facts refuses them. -/
theorem reverts_of {covers : Msg → World → Prop} (n : Nat) (is : p.pr.Is code) (limits : p.L = { calldata := 2 ^ 16, reply := 2 ^ 16 })
    (gas : p.slack + p.lax + p.A + 64 * p.B + 2 ^ 22 + 64 ≤ 15000000)
    (h : ∀ (M : Msg) (state entry : TransactionState) (substate entrySubstate : Substate), CallOf code M →
      Entered F M state substate entry entrySubstate → covers M (.of entry M.currentTarget) →
      ∃ F0 : Facts, (∀ e, p.L.Hold M e → F0.Hold M e) ∧ ∀ e, p.L.Hold M e →
        (explore p (fun _ => false) n { facts := F0 }).holds (fun _ _ => False) (refusing False) M
          entrySubstate.logs e (.start M entry)) : RevertsWithGas code covers := by
  refine ⟨15000000, (by decide : 15000000 ≤ GAS_BOUND), ?_⟩
  intro _ M state entry substate entrySubstate call enough ready entered hc
  obtain ⟨ended, completed⟩ := completed_of_ready ready entered
  have holds : p.Holds M := by
    constructor <;> rw [limits]
    · exact ready.calldata
    · decide
    · decide
  obtain ⟨calls, stopped, runs, path, halted, rolled⟩ := stopped_of_completed call.noPrecompile entered completed
  refine ⟨calls, ended, completed, runs, fun modest => ?_⟩
  obtain ⟨F0, hF, tree⟩ := h M state entry substate entrySubstate call entered hc
  have good := good_of_facts ⟨by rw [call.code]; exact is, call.gas⟩ holds n hF (fun _ _ => rfl) tree path
    (Runs.real_of runs (by rw [limits]; exact modest.replies) (by rw [limits]))
  obtain rfl : calls = [] := good.sent
  rcases good.stop halted with early | stop
  · exact absurd early (not_early modest (by omega) fun _ h => h)
  · have r := reverted_of_ends stop (ends_of_completed completed rolled)
    exact ⟨.inr r.error, .revert r fun _ h => nomatch h⟩

end AaveV3EthereumVerify.Proofs.Sym
