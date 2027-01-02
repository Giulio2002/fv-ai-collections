import AaveV3EthereumVerify.Proofs.Proxy.Upgrade

/-!
# The proxy never writes transient storage (`AaveV3EthereumVerify.Proofs.Proxy.Steady`)
-/

namespace AaveV3EthereumVerify.Proofs.Proxy

open EthLib.Base (U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.AavePoolEth
open AaveV3EthereumVerify.Proofs.Sym
open AaveV3EthereumVerify.Code.AavePoolEth

variable {M : Msg} {s s' : TransactionState} {w : World} {log0 : Array Log} {i : Address}
  {entry : TransactionState} {entrySubstate : Substate} {calls : List OutCall} {last after : Frame}
  {runChild : MessageRunner F Nat M.gas}

/-- No step of the code itself changes the transient storage of its account. -/
def steady (M : Msg) : Goal where
  stop _ _ := True
  sent _ _ := True
  wrote _ s s' := (World.of s' M.currentTarget).transient = (World.of s M.currentTarget).transient

theorem free_steady : (steady M).Free := ⟨fun _ _ => trivial, fun _ _ => trivial, trivial⟩

theorem wrote_steady {k v : U256} (h1 : w.Is M.currentTarget s) (h2 : (w.store k v).Is M.currentTarget s') :
    (steady M).wrote [] s s' :=
  funext fun slot => (h2.transient slot).trans (h1.transient slot).symm

theorem usual_steady : Usual (steady M) M w log0 where
  malformed _ _ _ _ := trivial
  initializes _ _ _ _ := trivial
  fallback _ _ _ _ := trivial
  delegated _ := ⟨fun _ _ _ => trivial, fun _ _ _ => ⟨fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial⟩⟩
  admin _ _ _ _ := trivial
  implementation _ _ _ _ := trivial
  upgradeTo _ _ _ := ⟨fun _ _ _ _ => trivial, fun _ _ => trivial,
    fun _ _ _ _ h1 h2 => ⟨wrote_steady h1 h2, trivial⟩, fun _ _ _ _ => trivial⟩
  upgradeToAndCall _ _ _ _ := ⟨fun _ _ _ _ => trivial, fun _ _ => trivial,
    fun _ _ _ _ h1 h2 => ⟨wrote_steady h1 h2, trivial⟩,
    fun _ _ => ⟨fun _ _ _ => trivial, fun _ _ _ => ⟨fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial⟩⟩⟩

theorem first_steady {K : SFrame → Cfg → Prop} {e : Env} :
    (firstTree (.stop [])).holds K (steady M) M log0 e ⟨w, #[], []⟩ :=
  fun _ => ⟨fun _ _ _ _ _ => trivial, fun _ => ⟨fun _ => ⟨fun _ => trivial, fun _ =>
    ⟨fun _ _ h1 h2 => ⟨wrote_steady h1 h2, trivial⟩,
      fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩⟩, fun _ _ _ _ _ => trivial⟩⟩

/-- A step of the proxy keeps the transient storage of its account. -/
theorem steady_step (call : CallOf CODE M) (path : Path runChild (firstFrame M entry entrySubstate) calls last)
    (real : ∀ oc ∈ calls, RealCall openSize.L oc) (running : last.running = true)
    (stepped : step F last = .ok (.next after)) :
    (World.of after.state M.currentTarget).transient = (World.of last.state M.currentTarget).transient := by
  have closed : Place.closed openSize [copyLoop] STEPS = true := by
    unfold STEPS
    exact closed_loop
  have tree : ((explore openSize (fun s => Nat.beq s.pc 0x8f6) STEPS {}).bind (Place.reached [copyLoop])).Meets openSize
      M (steady M) entry entrySubstate.logs := by
    unfold STEPS
    rw [explore_open]
    intro e hold
    exact proxyTree_holds_of call.calldata (fun k => Nat.lt_of_le_of_lt (hold.reply k) (by decide)) usual_steady
      fun _ _ => first_steady
  have good := writes_of_path (p := openSize) ⟨by rw [call.code]; exact prog_is, call.gas⟩
    ⟨Nat.le_sub_one_of_lt call.calldata, by decide, by decide⟩ (by decide) (by decide +kernel) free_steady closed tree
    path real
  rcases good.wrote running after stepped with same | h
  · exact funext fun _ => (same.1 _ List.not_mem_nil).2.2 _
  · exact h

end AaveV3EthereumVerify.Proofs.Proxy
