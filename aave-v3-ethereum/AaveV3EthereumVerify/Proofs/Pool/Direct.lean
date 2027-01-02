import AaveV3EthereumVerify.Proofs.Pool.Little.One
import AaveV3EthereumVerify.Proofs.Pool.Little.Two
import AaveV3EthereumVerify.Proofs.Pool.Little.Three

/-!
# One function by its tree (`AaveV3EthereumVerify.Proofs.Pool.Direct`)

`good_of_fn` gives a goal for every run of one function from its written tree, and `reverts_of_fn` the liveness of a
revert.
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

variable {M : Msg} {Q : Goal} {f : Fn} {state entry : TransactionState} {substate entrySubstate : Substate}

/-- Every run of a message that calls `f` meets the goal, if the written trees of `f` do. `I` is what holds at the
loops. It may speak of the gas that is left. -/
theorem good_of_fn_gas (hf : f ∈ FUNCTIONS) (call : CallOf CODE M) (free : M.value = 0)
    (has : HasSelector M.calldata f.selector) (sent : Q.At M (.start M entry))
    (I : Nat → List U256 → Nat → Cfg → Prop)
    (first : ∀ e, anySize.L.Hold M e → f.tree.holds (fun s c => ∀ g ≤ M.gas, I s.pc (s.stack.map (W.eval M e)) g c) Q M
      entrySubstate.logs e (.start M entry))
    (turns : ∀ i x, f.loops[i]? = some x → ∀ e c g, anySize.L.Hold M e → Q.At M c → I i (x.1.vars e) g c →
      x.2.holds (fun s c' => ∀ g' < g, I s.pc (s.stack.map (W.eval M e)) g' c') Q M entrySubstate.logs e c)
    {calls : List OutCall} {last : Frame} {runChild : MessageRunner F Nat M.gas}
    (path : Path runChild (firstFrame M entry entrySubstate) calls last)
    (real : ∀ oc ∈ calls, RealCall anySize.L oc := by real_calls) :
    Good anySize M Q calls last := by
  have is := functions_are f hf
  refine good_of_places_gas (hs := f.places) (n := STEPS) (m := STEPS) (stops := f.stops) (I := I) (fits_of call)
    (holds_of call) (by decide) (by decide +kernel) is.dests (fun i h hi e c g hold at_ inv => ?_)
    (fun e _ => known_hold (Nat.lt_trans (selector_small f hf) (by decide)) call free has) sent
    (fun e hold => by rw [is.tree]; exact first e hold) path real
  have hi : (f.loops.map (·.1))[i]? = some h := hi
  rw [List.getElem?_map] at hi
  cases hx : f.loops[i]? with
  | none => rw [hx] at hi; cases hi
  | some x =>
    rw [hx] at hi
    cases hi
    rw [is.loops x (List.mem_of_getElem? hx)]
    exact turns i x hx e c g hold at_ inv

/-- The same when what holds at the loops does not speak of the gas. -/
theorem good_of_fn (hf : f ∈ FUNCTIONS) (call : CallOf CODE M) (free : M.value = 0)
    (has : HasSelector M.calldata f.selector) (sent : Q.At M (.start M entry)) (I : Nat → List U256 → Cfg → Prop)
    (first : ∀ e, anySize.L.Hold M e → f.tree.holds (fun s c => I s.pc (s.stack.map (W.eval M e)) c) Q M
      entrySubstate.logs e (.start M entry))
    (turns : ∀ i x, f.loops[i]? = some x → ∀ e c, anySize.L.Hold M e → Q.At M c → I i (x.1.vars e) c →
      x.2.holds (fun s c' => I s.pc (s.stack.map (W.eval M e)) c') Q M entrySubstate.logs e c)
    {calls : List OutCall} {last : Frame} {runChild : MessageRunner F Nat M.gas}
    (path : Path runChild (firstFrame M entry entrySubstate) calls last)
    (real : ∀ oc ∈ calls, RealCall anySize.L oc := by real_calls) :
    Good anySize M Q calls last :=
  good_of_fn_gas hf call free has sent (fun i l _ c => I i l c)
    (fun e hold => (first e hold).mono fun _ _ now _ _ => now)
    (fun i x hx e c _ hold at_ inv => (turns i x hx e c hold at_ inv).mono fun _ _ now _ _ => now) path real

/-! ## Little gas -/

theorem quick_are {f : Fn} (hf : f ∈ FUNCTIONS) (h : f.straight = true) : f.Quick := by
  have all : f ∈ FUNCTIONS.take 23 ∨ f ∈ (FUNCTIONS.drop 23).take 23 ∨ f ∈ FUNCTIONS.drop 46 := by
    rw [← List.take_append_drop 23 FUNCTIONS, List.mem_append] at hf
    refine hf.imp_right fun hf => ?_
    rw [← List.take_append_drop 23 (FUNCTIONS.drop 23), List.mem_append, List.drop_drop] at hf
    exact hf
  have pick : ∀ {l : List Fn}, quickAll l = true → f ∈ l → f.Quick := fun hl hf => by
    have := List.all_eq_true.mp hl f hf
    rw [h, Bool.not_true, Bool.false_or] at this
    exact Fn.quick_of_test this
  exact all.elim (pick quick_one) (·.elim (pick quick_two) (pick quick_three))

/-- The code reverts with enough gas, when each message carries ether, or calls a function whose tree refuses it. -/
theorem reverts_of_fn {covers : Msg → World → Prop}
    (h : ∀ M w, CallOf CODE M → covers M w → M.value = 0 → ∃ f ∈ FUNCTIONS, HasSelector M.calldata f.selector ∧ f.Quick ∧
      ∀ e log0 state, quick.L.Hold M e → w = .of state M.currentTarget →
        f.tree.holds (fun _ _ => False) (refusing False) M log0 e (.start M state)) :
    RevertsWithGas CODE covers := by
  refine reverts_of (p := quick) STEPS prog_is rfl (by decide) fun M _ entry _ entrySubstate call _ hc => ?_
  by_cases free : M.value = 0
  · obtain ⟨f, hf, has, is, tree⟩ := h M _ call hc free
    refine ⟨known f.selector,
      fun e _ => known_hold (Nat.lt_trans (selector_small f hf) (by decide)) call free has, fun e hold => ?_⟩
    rw [is]
    exact tree e _ entry hold rfl
  · obtain ⟨F, hF, hold⟩ := facts_of_noFunction call (.inl free)
    have tree : (explore quick (fun _ => false) STEPS { facts := F }).refuses = true :=
      List.all_eq_true.mp refused_quick F hF
    exact ⟨F, fun e _ => hold e, fun e _ => Tree.holds_of_refuses (fun _ _ h => h) tree⟩

/-! ## Completed calls -/

/-- What a completed call did, when all its runs meet a goal. -/
theorem outcome_of_good {ended : Frame} (call : CallOf CODE M) (entered : Entered F M state substate entry entrySubstate)
    (completed : Completed M state substate ended)
    (good : ∀ calls last, Path (processRunner F M.gas) (firstFrame M entry entrySubstate) calls last →
      Good anySize M Q calls last) :
    ∃ calls stopped, Runs M state substate entry calls ended ∧ Q.sent calls stopped.state ∧ Ends state stopped ended ∧
      (Early anySize M Q calls stopped ∨ Q.stop calls stopped) := by
  obtain ⟨calls, stopped, runs, path, halted, rolled⟩ := stopped_of_completed call.noPrecompile entered completed
  have good := good calls stopped path
  exact ⟨calls, stopped, runs, good.sent, ends_of_completed completed rolled, good.stop halted⟩

/-- A call without ether starts from the state of its caller. -/
theorem entry_eq (entered : Entered F M state substate entry entrySubstate) (free : M.value = 0) :
    entry = state ∧ entrySubstate = substate :=
  entered.of_not_transfers fun h => h.2 free

end AaveV3EthereumVerify.Proofs.Pool
