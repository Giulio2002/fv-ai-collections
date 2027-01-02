import AaveV3EthereumVerify.Proofs.Sym.Explore
import AaveV3EthereumVerify.Proofs.Sym.Reply
import AaveV3EthereumVerify.Proofs.Sym.Static

/-!
# From a call to the executor (`AaveV3EthereumVerify.Proofs.Sym.Start`)

The first frame of a call is as the empty symbolic frame says. So what holds of the tree that `explore` gives
holds of every run of the code.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Spec

variable {p : Par} {M : Msg} {bound : Nat} {Q : Goal} {code : ByteArray}
  {state entry : TransactionState} {substate entrySubstate : Substate}

/-- The first frame of the message. -/
abbrev firstFrame (M : Msg) (entry : TransactionState) (entrySubstate : Substate) : Frame :=
  startFrame M entry entrySubstate (GasMeter.start M.gas M.reservoir)

/-- No variable is known yet. -/
def Env.start : Env := ⟨fun _ => 0, fun _ => .empty⟩

/-- Where a run starts: the world of the message, no log and no call. -/
def Cfg.start (M : Msg) (entry : TransactionState) : Cfg := ⟨.of entry M.currentTarget, #[], []⟩

/-- The limits are words, and the calldata keeps to them. -/
structure Par.Holds (p : Par) (M : Msg) : Prop where
  calldata : M.calldata.size ≤ p.L.calldata
  small : p.L.reply < P
  smallCalldata : p.L.calldata < P

/-- The first frame, with facts `F0` that hold of the message. -/
theorem sat_start (h : p.Holds M) {F0 : Facts} (hF : ∀ e, p.L.Hold M e → F0.Hold M e) :
    Sat p M entrySubstate.logs { facts := F0 } .start (.start M entry) (firstFrame M entry entrySubstate) where
  fix := {
    running := rfl
    error := rfl
    output := rfl
    message := rfl
    code := rfl
    jumps := rfl
    pc := rfl
    world := World.of_is entry M.currentTarget
    logs := Array.append_empty.symm
    fits := by
      have : memoryGasCost 0 = 0 := rfl
      show M.gas + memoryGasCost 0 ≤ M.gas
      omega
    spent := by
      have : memoryGasCost 0 = 0 := rfl
      show M.gas ≤ M.gas + memoryGasCost 0 + p.slack + 0 + 0 + 0
      omega
    spentLast := fun h => absurd rfl h
    top := Nat.le_refl _
    depth := fun h => absurd rfl h }
  hold := ⟨h.calldata, fun _ => Nat.zero_le _, h.small, h.smallCalldata⟩
  val := fun e he => {
    stack := rfl
    mem := .empty
    ret := rfl
    facts := hF e he.hold
    gasVars := fun _ h => nomatch h }

/-- What is left to show of the tree `t` for a run of `M` from `entry`. -/
def Tree.Meets (t : Tree) (p : Par) (M : Msg) (Q : Goal) (entry : TransactionState) (log0 : Array Log) : Prop :=
  ∀ e, p.L.Hold M e → t.holds (fun _ _ => False) Q M log0 e (.start M entry)

/-- Every run of the code meets the goal at every moment, if what the executor found does. -/
theorem good_of_path (fits : p.Fits M) (holds : p.Holds M) (n : Nat) (sent : Q.At M (.start M entry))
    (tree : (explore p (fun _ => false) n {}).Meets p M Q entry entrySubstate.logs)
    {calls : List OutCall} {last : Frame} {runChild : MessageRunner Spec.F Nat bound}
    (path : Path runChild (firstFrame M entry entrySubstate) calls last)
    (real : ∀ oc ∈ calls, RealCall p.L oc) : Good p M Q calls last := by
  have := explore_sound fits (fun _ => false) n {} (fun _ _ _ => False) .start (.start M entry) _
    (sat_start holds fun _ _ _ h => nomatch h) sent
    (fun _ e₁ _ _ sat _ h => (h e₁ (.refl sat.hold)).elim) (fun e he => tree e he.hold) runChild calls last path real
  exact this

/-! ## The end of a message -/

/-- `ended` is how the message ends when its frame stops as `stopped`: a failure takes back all that it did. -/
def Ends (state : TransactionState) (stopped ended : Frame) : Prop :=
  (stopped.error = none ∧ ended = stopped) ∨
    ∃ x, stopped.error = some x ∧ ended.error = some x ∧ ended.output = stopped.output ∧
      ended.state.ReadsAs state

theorem ends_of_completed {stopped ended : Frame} (completed : Completed M state substate ended)
    (rolled : ended = rollbackOnError state stopped) : Ends state stopped ended := by
  obtain ⟨within, h⟩ := completed
  have reads := processMessage_reads_of_error h
  cases hx : stopped.error with
  | none =>
    refine .inl ⟨hx, rolled.trans ?_⟩
    unfold rollbackOnError
    rw [hx]
    rfl
  | some x =>
    have he : ended.error = some x := by
      rw [rolled]
      unfold rollbackOnError
      split
      · exact hx
      · exact hx
    exact .inr ⟨x, hx, he, by rw [rolled, output_rollbackOnError], reads (by
      show ended.error.isSome = true
      rw [he]
      rfl)⟩

/-- A completed call has a run from the state that it enters, which ends with the frame `stopped`. -/
theorem stopped_of_completed {ended : Frame} (noPrecompile : precompileAddress Spec.F M = none)
    (entered : Entered Spec.F M state substate entry entrySubstate)
    (completed : Completed M state substate ended) :
    ∃ calls stopped, Runs M state substate entry calls ended ∧
      Path (processRunner Spec.F M.gas) (firstFrame M entry entrySubstate) calls stopped ∧
      stopped.running = false ∧ ended = rollbackOnError state stopped := by
  obtain ⟨entry', calls, sub', stopped, entered', path, halted, rolled⟩ :=
    runs_of_completed noPrecompile completed
  obtain ⟨rfl, rfl⟩ := entered.unique entered'
  exact ⟨calls, stopped, ⟨_, stopped, entered, path, halted, rolled⟩, path, halted, rolled⟩

/-- What a completed call did. -/
theorem outcome {ended : Frame} (fits : p.Fits M) (holds : p.Holds M) (n : Nat) (sent : Q.At M (.start M entry))
    (tree : (explore p (fun _ => false) n {}).Meets p M Q entry entrySubstate.logs)
    (noPrecompile : precompileAddress Spec.F M = none)
    (entered : Entered Spec.F M state substate entry entrySubstate)
    (completed : Completed M state substate ended) :
    ∃ calls stopped, Runs M state substate entry calls ended ∧
      ((∀ oc ∈ calls, RealCall p.L oc) → Q.sent calls stopped.state ∧
        Ends state stopped ended ∧ (Early p M Q calls stopped ∨ Q.stop calls stopped)) := by
  obtain ⟨calls, stopped, runs, path, halted, rolled⟩ := stopped_of_completed noPrecompile entered completed
  refine ⟨calls, stopped, runs, fun real => ?_⟩
  have good := good_of_path fits holds n sent tree path real
  exact ⟨good.sent, ends_of_completed completed rolled, good.stop halted⟩

/-- With a limit of `2 ^ 138` bytes, every call of a run is a real one. -/
theorem calls_real (all : 2 ^ 138 ≤ p.L.reply) (gas : M.gas < P) {last : Frame} {calls : List OutCall}
    (path : Path (processRunner Spec.F M.gas) (firstFrame M entry entrySubstate) calls last)
    (any : p.L.callee = none := by rfl) : ∀ oc ∈ calls, RealCall p.L oc := fun oc hoc =>
  ⟨Nat.le_trans (Nat.le_of_lt (size_reply_lt (Nat.le_of_lt gas) path rfl
    (by rw [framePotential_startFrame]; exact gas) oc hoc)) all, (fun _ h => by rw [any] at h; cases h),
    static_of_path path oc hoc, natural_of_path path oc hoc⟩

/-- Finds that the calls are real ones, for a path of the interpreter. -/
macro "real_calls" : tactic =>
  `(tactic| first | assumption | exact calls_real (by decide) (CallOf.gas (by assumption)) (by assumption))

/-- When the replies keep to the limit, every call of a run is a real one. -/
theorem calls_real_of {bound : Nat} {last : Frame} {calls : List OutCall}
    (path : Path (processRunner Spec.F bound) (firstFrame M entry entrySubstate) calls last)
    (small : ∀ oc ∈ calls, oc.ended.output.size ≤ p.L.reply) (short : ∀ oc ∈ calls, ∀ n ∈ p.L.callee, oc.ended.output.size ≤ n) :
    ∀ oc ∈ calls, RealCall p.L oc := fun oc hoc =>
  ⟨small oc hoc, short oc hoc, static_of_path path oc hoc, natural_of_path path oc hoc⟩

theorem Runs.real (all : 2 ^ 138 ≤ p.L.reply) (gas : M.gas < P) {ended : Frame} {calls : List OutCall}
    (h : Runs M state substate entry calls ended) (any : p.L.callee = none := by rfl) : ∀ oc ∈ calls, RealCall p.L oc := by
  obtain ⟨_, _, _, path, _, _⟩ := h
  exact calls_real all gas path any

theorem Runs.real_of {ended : Frame} {calls : List OutCall} (h : Runs M state substate entry calls ended)
    (small : ∀ oc ∈ calls, oc.ended.output.size ≤ p.L.reply) (any : p.L.callee = none) : ∀ oc ∈ calls, RealCall p.L oc := by
  obtain ⟨_, _, _, path, _, _⟩ := h
  exact calls_real_of path small fun _ _ _ h => by rw [any] at h; cases h

/-- An early stop, as the specification says it. -/
theorem StoppedEarly.of_early {calls : List OutCall} {stopped ended : Frame} (early : Early p M Q calls stopped)
    (ends : Ends state stopped ended) : StoppedEarly M state ended := by
  rcases ends with ⟨h, -⟩ | ⟨x, hx, he, -, reads⟩
  · rcases early with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h] at h' <;> cases h'
  · refine ⟨?_, reads⟩
    rcases early with ⟨h', -⟩ | ⟨h', hs, -⟩ <;> rw [hx] at h' <;> cases h'
    · exact .inl he
    · exact .inr ⟨he, hs⟩

end AaveV3EthereumVerify.Proofs.Sym
