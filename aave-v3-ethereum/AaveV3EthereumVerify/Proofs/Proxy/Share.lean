import AaveV3EthereumVerify.Proofs.Proxy.Liveness
import AaveV3EthereumVerify.Proofs.Sym.Share

/-!
# What the proxy leaves for the implementation (`AaveV3EthereumVerify.Proofs.Proxy.Share`)

For the liveness of a call through the proxy one needs two things of the proxy. Of 15,000,000 gas
the implementation gets 14,500,000 or more, and the part that the proxy keeps is enough to pass on an answer of 128 KiB.
-/

namespace AaveV3EthereumVerify.Proofs.Proxy

open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.AavePoolEth
open AaveV3EthereumVerify.Proofs.Sym
open AaveV3EthereumVerify.Code.AavePoolEth

variable {M : Msg} {state entry : TransactionState} {substate entrySubstate : Substate} {calls : List OutCall}
  {ended last : Frame}

/-! ## The gas of the implementation -/

/-- Calldata of at most 64 KiB, and answers of any size. Up to its call the proxy needs at most `2 ^ 17` gas. -/
def upToCall : Par := { pr := prog, L := ⟨2 ^ 16, 2 ^ 138, none⟩, A := 2 ^ 16, B := 2 ^ 16 }

/-- Someone else than the admin calls no function of the proxy. -/
def stranger : Facts :=
  (isAdmin, false) :: (INITIALIZE_SELECTOR :: ADMIN_SELECTORS).map fun k => (.bin .eq (.lit k) sel, false)

set_option maxRecDepth 100000 in
/-- Every path of such a call comes to the DELEGATECALL at `0x472`. -/
theorem leads_to_call : (explore upToCall (fun s => Nat.beq s.pc 0x472) 3000 { facts := stranger }).leads
    (·.delegates upToCall) = true := by decide +kernel

theorem stranger_hold (other : M.caller ≠ PROXY_ADMIN) (free : CallsNoProxyFunction M) (h4 : 4 ≤ M.calldata.size) {e : Env} :
    stranger.Hold M e := by
  have no : ∀ {w : W}, ¬w.True M e → (w.eval M e ≠ 0 ↔ false = true) := fun {w} h =>
    ⟨fun yes => absurd ((W.true_iff w).mpr yes) h, fun h => nomatch h⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact no fun h => other (admin_iff.mp h)
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
    have small : ∀ k ∈ INITIALIZE_SELECTOR :: ADMIN_SELECTORS, k < 2 ^ 256 := by decide
    refine no fun h => ?_
    have has : HasSelector M.calldata k := ⟨h4, (sel_eq_iff (small k hk)).mp h⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · exact free.1 has
    · exact free.2 k hk has

/-- The implementation gets nearly all the gas. -/
theorem share_of_proxy (call : CallOf CODE M) (other : M.caller ≠ PROXY_ADMIN) (free : CallsNoProxyFunction M)
    (h4 : 4 ≤ M.calldata.size) (small : M.calldata.size ≤ 2 ^ 16) (shallow : M.depth < STACK_DEPTH_LIMIT)
    (enough : 15000000 ≤ M.gas) (path : Path (processRunner F M.gas) (firstFrame M entry entrySubstate) calls last)
    {oc : OutCall} {rest : List OutCall} (first : calls = oc :: rest)
    (share : oc.caller.gas = (oc.caller.gas + oc.message.gas) / 64) : 14500000 ≤ oc.message.gas := by
  have h := share_of_path (p := upToCall) (F0 := stranger) ⟨by rw [call.code]; exact prog_is, call.gas⟩
    ⟨small, by decide, by decide⟩ shallow 3000 (fun _ _ => stranger_hold other free h4) leads_to_call path
    (calls_real (by decide) call.gas path) oc (by rw [first]; rfl)
  have h : M.gas ≤ 0 + 2 ^ 16 + 2 ^ 16 + (oc.caller.gas + oc.message.gas) := h
  omega

/-! ## Passing on the answer -/

/-- The limits for an answer of at most 128 KiB. -/
def longReply : Par := { pr := prog, L := ⟨2 ^ 16, 2 ^ 17, none⟩, A := 2 ^ 16, B := 2 ^ 17 }

set_option maxRecDepth 100000 in
theorem explore_long : explore longReply (fun _ => false) 3000 {} = proxyTree (.stuck 0x906) :=
  Tree.eq_of_same (by decide +kernel)

/-- With 15,000,000 gas the proxy gets to its end, if the answer has at most 128 KiB. -/
theorem delegation_finishes (call : CallOf CODE M) (enough : 15000000 ≤ M.gas) (small : M.calldata.size ≤ 2 ^ 16)
    (h : IsDelegated M) (completed : Completed M state substate ended) (runs : Runs M state substate entry calls ended)
    (one : calls.length ≤ 1) (brief : ∀ oc ∈ calls, oc.ended.output.size ≤ 2 ^ 17) :
    (ended.error = none ∨ ended.error = some .revert) ∧
      Follows M state substate ended (delegationScript M (.of entry M.currentTarget)) calls := by
  have real : ∀ oc ∈ calls, RealCall longReply.L oc := Runs.real_of (p := longReply) runs brief rfl
  obtain ⟨entrySubstate, stopped, entered, path, halted, rolled⟩ := runs
  have path : Path (processRunner F M.gas) (firstFrame M entry entrySubstate) calls stopped := path
  have tree : (explore longReply (fun _ => false) STEPS {}).Meets longReply M
      (finishing M state substate (delegationScript M (.of entry M.currentTarget))) entry entrySubstate.logs := by
    unfold STEPS
    rw [explore_long, logs_entered entered]
    intro e hold
    exact proxyTree_holds call.calldata (fun k => Nat.lt_of_le_of_lt (hold.reply k) (by decide))
      (finishing_of (following_delegation h) fun _ admin => absurd admin h.1)
  have good := good_of_path (p := longReply) (Q := finishing M state substate (delegationScript M (.of entry M.currentTarget)))
    ⟨by rw [call.code]; exact prog_is, call.gas⟩ ⟨small, by decide, by decide⟩ STEPS (fun _ _ => trivial) tree path real
  refine (good.stop halted).elim (fun early => ?_) fun stop => stop ended (ends_of_completed completed rolled)
  exfalso
  rcases early with ⟨-, short⟩ | ⟨-, -, never⟩
  · by_cases none : calls = []
    · have all : M.gas < 0 + 2 ^ 16 + 2 ^ 17 + uses calls := short.all
      rw [none] at all
      have all : M.gas < 0 + 2 ^ 16 + 2 ^ 17 + 0 := all
      omega
    · have late : M.gas ≤ 0 + 0 + 2 ^ 16 + uses calls.dropLast + 64 * 2 ^ 17 + 63 := short.last none
      rw [List.eq_nil_of_length_eq_zero (by rw [List.length_dropLast]; omega : calls.dropLast.length = 0)] at late
      have late : M.gas ≤ 0 + 0 + 2 ^ 16 + 0 + 64 * 2 ^ 17 + 63 := late
      omega
  · exact never

end AaveV3EthereumVerify.Proofs.Proxy
