import AaveV3EthereumVerify.Proofs.Proxy.Safety
import AaveV3EthereumVerify.Proofs.Sym.Ready

/-!
# Liveness of the proxy (`AaveV3EthereumVerify.Proofs.Proxy.Liveness`)

Five locked obligations of `Spec/AavePoolEth.lean`. With calldata and replies of at most 64 KiB the executor finds
the same tree, and then the code of the proxy needs at most `2 ^ 16` gas before its call, and less than
`2 ^ 16` after it. So 14,500,000 gas is enough, whatever the callee does with its share.
-/

namespace AaveV3EthereumVerify.Proofs.Proxy

open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.AavePoolEth
open AaveV3EthereumVerify.Proofs.Sym
open AaveV3EthereumVerify.Code.AavePoolEth

variable {M : Msg} {state : TransactionState} {substate : Substate} {w : World} {log0 : Array Log}
  {script : Script}

/-- The sizes of `Ready` and `Modest`, and the gas that the code of the proxy needs then. -/
def realSize : Par := { pr := prog, L := ⟨2 ^ 16, 2 ^ 16, none⟩, A := 2 ^ 16, B := 2 ^ 16 }

set_option maxRecDepth 100000 in
theorem explore_real : explore realSize (fun _ => false) 3000 {} = proxyTree (.stuck 0x906) :=
  Tree.eq_of_same (by decide +kernel)

theorem finishes_proxy {α : Type} {covers : α → Msg → World → Prop} {script : α → Msg → World → Script}
    (h : ∀ (request : α) (M : Msg) (state : TransactionState) (substate : Substate) (w : World),
      covers request M w → Cases (finishing M state substate (script request M w)) M w substate.logs) :
    Finishes CODE covers script := by
  refine (lively_of (p := realSize) STEPS prog_is rfl (by decide) ?_).finishes
  intro request M state entry substate entrySubstate call entered hc
  unfold STEPS
  rw [explore_real, logs_entered entered]
  intro e hold
  exact proxyTree_holds call.calldata (fun k => Nat.lt_of_le_of_lt (hold.reply k) (by decide))
    (h request M state substate _ hc)

/-- What follows a script to its end also finishes it, when no static call can reach a write. -/
theorem finishing_of (h : Cases (following M state substate script) M w log0)
    (live : M.isStatic = true → M.caller = PROXY_ADMIN → ∀ i,
      ¬(Requests M (.upgradeTo i) ∨ ∃ d, Requests M (.upgradeToAndCall i d))) :
    Cases (finishing M state substate script) M w log0 :=
  h.mono (fun _ _ real stop ended ends => ⟨by
      rcases ends with ⟨ok, rfl⟩ | ⟨x, hx, he, -⟩
      · exact .inl ok
      · rw [he, ← hx]; exact real, stop ended ends⟩)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) fun static admin i r => absurd r (live static admin i)

theorem f1_malformed_reverts : AavePoolEth.f1_malformed_reverts := by
  unfold AavePoolEth.f1_malformed_reverts RevertsWithGas
  refine finishes_proxy fun _ M state substate w bad => finishing_of
    (cases_malformed bad fun b out hb ended ends => following_revert hb ends (fun _ h => nomatch h)) ?_
  rintro - - i (r | ⟨_, r⟩)
  · exact bad.2 ⟨_, r⟩
  · exact bad.2 ⟨_, r⟩

theorem f3_initialize_reverts : AavePoolEth.f3_initialize_reverts := by
  unfold AavePoolEth.f3_initialize_reverts RevertsWithGas
  refine finishes_proxy fun _ M state substate w h => finishing_of
    (cases_initialize h.1 h.2 fun b out hb ended ends => following_revert hb ends (fun _ h => nomatch h)) ?_
  rintro - - i (r | ⟨_, r⟩)
  · exact not_initialize r h.1
  · exact not_initialize r h.1

theorem f2_delegation_complete : AavePoolEth.f2_delegation_complete :=
  finishes_proxy fun _ _ _ _ _ h => finishing_of (following_delegation h) fun _ admin => absurd admin h.1

theorem f2_admin_cannot_fall_back_complete : AavePoolEth.f2_admin_cannot_fall_back_complete := by
  refine finishes_proxy fun _ M state substate w h => finishing_of (following_fallback h.1 h.2) ?_
  rintro - - i (r | ⟨_, r⟩)
  · exact has_function r h.2
  · exact has_function r h.2

theorem f1_admin_functions_complete : AavePoolEth.f1_admin_functions_complete := by
  refine finishes_proxy fun request M state substate w h => finishing_of (following_admin h.1 h.2.1) ?_
  intro static _ i r
  have same : ∀ {other}, Requests M other → other = request := fun asked => requests_unique asked h.2.1
  rcases h.2.2 with live | rfl | rfl
  · rw [static] at live; cases live
  · rcases r with r | ⟨_, r⟩ <;> cases same r
  · rcases r with r | ⟨_, r⟩ <;> cases same r

end AaveV3EthereumVerify.Proofs.Proxy
