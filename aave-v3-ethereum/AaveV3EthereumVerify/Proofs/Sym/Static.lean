import AaveV3EthereumVerify.Spec.Run
import AaveV3EthereumVerify.Proofs.Sym.CodeStays
import EthLib.Execution.Proofs.Evm.Call.CodeRules
import EthLib.Execution.Proofs.Evm.Call.Delegation
import EthLib.Execution.Proofs.Evm.Call.StaticMessage
import EthLib.Execution.Proofs.Evm.Call.LoggedMoves
import EthLib.Execution.Proofs.Evm.Logic.Callee

/-!
# A STATICCALL changes nothing (`AaveV3EthereumVerify.Proofs.Sym.Static`)

EthLib proves that a static message leaves the accounts, the storage and the transient storage of every address as
they were (`processMessage_sameOutside_static`). It says nothing of the store of codes and of the logs, so
`static_unchanged` proves it again with both. At the end this is said of the calls that a run sends, and also that
a call without code does nothing, and that a call which fails changes nothing.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.State (EMPTY_CODE_HASH EMPTY_ACCOUNT TransactionState)
open AaveV3EthereumVerify.Spec

/-! ## No code is written -/

/-- No step of a frame writes a code. Only the end of a creation does. -/
theorem stepRules_codes : StepRules Spec.F (fun a b : Frame => b.state.codeWrites = a.state.codeWrites) where
  trans h1 h2 := h2.trans h1
  static h := by rw [h.tracker.rest]; rfl
  sstore _ _ _ _ h := codeWrites_setStorage h
  tstore _ _ _ _ := rfl
  log _ h _ _ _ := by rw [h]
  selfdestruct _ _ h := by
    obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
    exact codeWrites_selfdestructTransfer run.stateOk
  incrementNonce _ _ _ h := codeWrites_modifyState h
  incorporate h := by rw [state_incorporateChild]; exact h

/-- The state `b` reads as `a`, and has written the same codes over the same block. -/
structure Unchanged (a b : TransactionState) : Prop where
  codes : b.codeWrites = a.codeWrites
  block : b.blockState = a.blockState
  same : TransactionState.SameOutside [] a b

theorem Unchanged.refl (a : TransactionState) : Unchanged a a := ⟨rfl, rfl, .refl _ _⟩

theorem Unchanged.trans {a b c : TransactionState} (h : Unchanged a b) (h' : Unchanged b c) : Unchanged a c :=
  ⟨h'.codes.trans h.codes, h'.block.trans h.block, by simpa using h.same.trans h'.same⟩

theorem Unchanged.readsAs {a b : TransactionState} (h : Unchanged a b) : b.ReadsAs a :=
  ⟨h.same, fun hash => by unfold TransactionState.getCode; rw [h.codes, h.block]⟩

/-- The logs after a call: those of the caller, and then those that the callee passes on. -/
theorem logs_resume {evm caller child after : Frame} {message : Msg} {resume : Frame → Except EvmError Frame}
    (static : evm.message.isStatic = true) (stepped : step Spec.F evm = .ok (.child caller message resume))
    (resumed : resume child = .ok after) : after.substate.logs = caller.substate.logs ++ passedLogs child := by
  rcases step_eq_ok_iff.mp stepped with ⟨-, h⟩ | ⟨-, _, _, ⟨_, _, -, -, h⟩ | ⟨run, -, hrun, h⟩⟩
  · cases h
  · cases h
  rcases messageInstruction_eq_some hrun with ⟨kind, rfl⟩ | ⟨kind, rfl⟩
  · rw [callStep_eq] at h
    obtain ⟨⟨call, e1⟩, -, h⟩ := EthLib.Base.bind_ok_iff.mp h
    dsimp only at h
    split at h
    · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      cases h
    obtain ⟨_, -, h⟩ := EthLib.Base.bind_ok_iff.mp h
    rcases keepReads_eq_ok h with h | ⟨_, h⟩
    · obtain ⟨⟨callee, e4⟩, -, h⟩ := EthLib.Base.bind_ok_iff.mp h
      dsimp only at h
      rcases keepReads_eq_ok h with h | ⟨_, h⟩
      · obtain ⟨⟨subCall, e5⟩, -, h⟩ := EthLib.Base.bind_ok_iff.mp h
        rcases (finishCall_eq_ok h).2 with ⟨_, h, -, -⟩ | ⟨-, -, h⟩
        · cases h
        · cases h
          obtain ⟨pushed, h1, h2⟩ := EthLib.Base.bind_ok_iff.mp resumed
          cases h2
          show pushed.substate.logs = _
          rw [(pushWord_sameContext h1).substate, ← logs_incorporateChild]
          split <;> rfl
      · cases h
    · cases h
  · exact absurd h (createStep_ne_ok_of_isStatic static)

/-- A step of a static frame leaves the state, the message, the code and the logs. -/
structure StaticRel (a b : Frame) : Prop where
  state : Unchanged a.state b.state
  message : b.message = a.message
  code : b.code = a.code
  logs : b.substate.logs = a.substate.logs

theorem StaticRel.of_step {a b : Frame} (h : StaticStep a b) : StaticRel a b :=
  ⟨⟨by rw [h.tracker.rest]; rfl, h.blockState, h.state⟩, h.message, h.code, h.logs⟩

theorem StaticRel.of_touches {a b : Frame} (h : StaticTouchStep [] a b)
    (codes : b.state.codeWrites = a.state.codeWrites) (logs : b.substate.logs = a.substate.logs) : StaticRel a b :=
  ⟨⟨codes, h.blockState, h.state.1⟩, h.message, h.code, logs⟩

theorem StaticRel.frame {a b : Frame} (f : StaticFrame a) (h : StaticRel a b) : StaticFrame b := by
  obtain ⟨hs, hc, hh⟩ := f
  refine ⟨by rw [h.message]; exact hs, by rw [h.code, h.message]; exact hc, fun nonempty => ?_⟩
  rw [h.message] at nonempty ⊢
  have : b.state.getAccount a.message.currentTarget = a.state.getAccount a.message.currentTarget := by
    simp only [TransactionState.getAccount, (h.state.same _ List.not_mem_nil).1]
  rw [this]
  exact hh nonempty

/-- A static message changes nothing: no account, no storage, no transient storage and no code. And it logs
nothing. -/
theorem static_unchanged {message : Msg} {state : TransactionState} {substate : Substate} {meter : Nat}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage Spec.F message state substate meter held = .ok ended) (static : StaticMessage state message) :
    Unchanged state ended.val.state ∧ (ended.val.error.isNone = true → ended.val.substate.logs = substate.logs) := by
  refine (processMessage_rel_byKind (fork := Spec.F) (Meter := Nat) (R := StaticRel) (Inv := StaticFrame)
    (Mcall := fun message state substate _ ended => StaticMessage state message →
      Unchanged state ended.state ∧ (ended.error.isNone = true → ended.substate.logs = substate.logs))
    (Mcreate := fun _ _ _ _ _ => True) (fun _ => ⟨.refl _, rfl, rfl, rfl⟩)
    (fun h h' => ⟨h.state.trans h'.state, h'.message.trans h.message, h'.code.trans h.code, h'.logs.trans h.logs⟩)
    (fun f h => h.frame f) (fun _ _ _ => .of_step (staticStep_exceptionalHalt _ _)) ?_
    (fun _ _ => ⟨.refl _, rfl, rfl, rfl⟩) (fun h _ => .of_step (staticStep_runPrecompile h)) ?_
    (fun _ _ _ => trivial) message.gas).1 message state substate meter held rfl ended h static
  · intro evm result f stepped
    have touch := staticTouchResult_step f.1 f.2.1 f.2.2 stepped
    have codes := stepRules_codes.step stepped
    cases result with
    | next after => exact .of_step touch
    | child caller message resume =>
      obtain ⟨before, static, back⟩ := touch
      refine ⟨.of_step before, fun child after resumed ended => ?_⟩
      obtain ⟨dst, target⟩ := Option.isSome_iff_exists.mp static.2.1
      unfold ChildRelByKind at ended
      rw [target] at ended
      have same := ended static
      refine .of_touches (back [] child after resumed (.of_sameOutside same.1.same) same.1.block
        fun _ h => absurd h List.not_mem_nil) (codes.2 child after resumed same.1.codes) ?_
      rw [logs_resume f.1 stepped resumed, before.logs, passedLogs]
      cases he : child.error with
      | some _ => exact Array.append_empty
      | none =>
        have := same.2 (by rw [he]; rfl)
        rw [show child.substate.logs = #[] from this]
        exact Array.append_empty
  · intro message state entry substate entrySubstate meter ended entered run static
    have start : startState Spec.F message state = state := by
      rcases startState_cases message state with ⟨old, _⟩ | ⟨_, h⟩
      · exact absurd old (by decide)
      · exact h
    have entry_same : Unchanged state entry ∧ entrySubstate.logs = substate.logs := by
      rcases entered with ⟨_, h, h'⟩ | ⟨moves, moved, h'⟩
      · rw [h, start, h']
        exact ⟨.refl _, rfl⟩
      · rw [start] at moved
        obtain ⟨self, code⟩ := static.2.2.2 moves.1 moves.2
        have codes := codeWrites_moveEther moved
        have block := TransactionState.blockState_moveEther moved
        rw [self] at moved
        refine ⟨⟨codes, block, TransactionState.sameOutside_moveEther_self code moved⟩, ?_⟩
        rw [h']
        exact pushTransferLog_of_lt (fork := Spec.F) (by decide) substate.logs message.caller message.currentTarget
          message.value
    have ran := run (StaticFrame.start (.of_sameOutside entry_same.1.same static) _ _)
    have all := entry_same.1.trans ran.state
    rcases rollbackOnError_cases state ended with ⟨he, h⟩ | ⟨_, h⟩ <;> rw [h]
    · exact ⟨⟨rfl, all.block, TransactionState.sameOutside_restoreTxState all.block⟩, fun h => by
        simp_all⟩
    · exact ⟨all, fun _ => ran.logs.trans entry_same.2⟩

/-! ## The calls of a run -/

/-- The account of code that is not empty does not have the hash of the empty code. -/
theorem codeHash_of_code {state : TransactionState} {a : Address} {code : ByteArray}
    (h : state.getAccountCode a = .ok code) (nonempty : code.size ≠ 0) :
    (state.getAccount a).codeHash ≠ EMPTY_CODE_HASH := by
  intro same
  unfold TransactionState.getAccountCode TransactionState.getCode at h
  rw [ite_eq_left same] at h
  cases h
  exact nonempty rfl

/-- The message of a STATICCALL is a static message of the state that it is sent from. -/
theorem staticMessage_of_sends {oc : OutCall} {frame : Msg} {dest : Address} {input : ByteArray}
    (sends : oc.Sends frame .staticcall dest input) : StaticMessage oc.caller.state oc.message := by
  have target : oc.message.currentTarget = dest := sends.currentTarget
  refine ⟨sends.isStatic.trans rfl, by rw [sends.target]; rfl, fun nonempty => ?_, fun _ value => ?_⟩
  · obtain ⟨own, code, rest⟩ := sends.callee
    rw [target]
    refine codeHash_of_code code fun empty => ?_
    cases hd : delegateOf frame.txEnv dest own with
    | none =>
      rw [hd] at rest
      exact nonempty (rest.2.1 ▸ empty)
    | some delegate => exact size_ne_zero_of_delegatedAddress (delegateOf_eq_some hd).2 empty
  · exact absurd sends.value value

/-- A STATICCALL of a run leaves the whole state as it was, and logs nothing. -/
theorem static_of_path {bound : Nat} {evm last : Frame} {calls : List OutCall}
    (path : Path (processRunner Spec.F bound) evm calls last) : ∀ oc ∈ calls, ∀ frame dest input,
      oc.Sends frame .staticcall dest input → oc.ended.state.ReadsAs oc.caller.state ∧
        (oc.ended.error.isNone = true → oc.ended.substate.logs = #[]) := by
  have key : ∀ {caller : Frame} {message : Msg} {lt : message.gas < bound}
      {child : { child : Frame // GasMeter.gasHeld child.gas ≤ message.gas }},
      processRunner Spec.F bound caller message lt = .ok child → ∀ frame dest input,
      (⟨caller, message, child.1⟩ : OutCall).Sends frame .staticcall dest input →
      child.1.state.ReadsAs caller.state ∧ (child.1.error.isNone = true → child.1.substate.logs = #[]) := by
    intro caller message lt child ran frame dest input sends
    have static := staticMessage_of_sends sends
    unfold processRunner at ran
    split at ran
    · have all := static_unchanged ran static
      exact ⟨all.1.readsAs, all.2⟩
    · rename_i target
      have := static.2.1
      rw [target] at this
      cases this
  induction path with
  | here => intro _ h; cases h
  | own _ _ ih => exact ih
  | call _ _ _ ran _ _ ih =>
    intro oc hoc
    rcases List.mem_cons.mp hoc with rfl | hoc
    · exact key ran
    · exact ih oc hoc
  | callHalt _ _ _ ran _ _ =>
    intro oc hoc
    obtain rfl := List.mem_singleton.mp hoc
    exact key ran

/-- A message without code and without value, to an address that is no precompile, does nothing. -/
theorem idle_of_empty {message : Msg} {state : TransactionState} {substate : Substate} {meter : Nat}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended} (empty : message.code = .empty)
    (plain : precompileAddress Spec.F message = none)
    (still : ¬(message.shouldTransferValue = true ∧ message.value ≠ 0))
    (h : processMessage Spec.F message state substate meter held = .ok ended) :
    ended.val.error = none ∧ ended.val.output = .empty ∧ ended.val.state = state := by
  have same := Logic.processMessage_map_val (state := state) (substate := substate) (held := held) still plain
    (Logic.runFrame_startFrame_of_code_empty empty)
  rw [h] at same
  have same := Except.ok.inj same
  rw [Logic.rollbackOnError_of_error_eq_none rfl] at same
  refine ⟨by rw [same]; rfl, by rw [same]; rfl, ?_⟩
  rw [same]
  rcases startState_cases message state with ⟨old, _⟩ | ⟨_, h⟩
  · exact absurd old (by decide)
  · exact h

/-- What holds of each call of a run, whatever the callee does. -/
theorem natural_of_path {bound : Nat} {evm last : Frame} {calls : List OutCall}
    (path : Path (processRunner Spec.F bound) evm calls last) : ∀ oc ∈ calls, Natural oc := by
  have key : ∀ {caller : Frame} {message : Msg} {lt : message.gas < bound}
      {child : { child : Frame // GasMeter.gasHeld child.gas ≤ message.gas }},
      processRunner Spec.F bound caller message lt = .ok child → Natural ⟨caller, message, child.1⟩ := by
    intro caller message lt child ran
    unfold processRunner at ran
    split at ran
    · refine ⟨fun empty _ plain still => ?_, fun _ failed => processMessage_reads_of_error ran failed,
        fun _ _ => hasCode_processMessage ran⟩
      obtain ⟨error, output, state⟩ := idle_of_empty empty plain still ran
      exact ⟨error, output, by rw [state]; exact .refl _⟩
    · rename_i none
      have never : ¬message.target.isSome = true := by rw [none]; exact fun h => nomatch h
      exact ⟨fun _ target => absurd target never, fun target => absurd target never, fun target => absurd target never⟩
  induction path with
  | here => intro _ h; cases h
  | own _ _ ih => exact ih
  | call _ _ _ ran _ _ ih =>
    intro oc hoc
    rcases List.mem_cons.mp hoc with rfl | hoc
    · exact key ran
    · exact ih oc hoc
  | callHalt _ _ _ ran _ _ =>
    intro oc hoc
    obtain rfl := List.mem_singleton.mp hoc
    exact key ran

end AaveV3EthereumVerify.Proofs.Sym
