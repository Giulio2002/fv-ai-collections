import AaveV3EthereumVerify.Proofs.Both.Flags
import AaveV3EthereumVerify.Proofs.Proxy.Target
import AaveV3EthereumVerify.Proofs.Pool.Calls

/-!
# Runs in which `LibrariesKeepFlag` holds (`AaveV3EthereumVerify.Proofs.Both.InertCode`)

Three statements about `G` in `Spec/System.lean` have the premise `LibrariesKeepFlag`: in the run, code that is not enrolled does
not write `G`. `libraries_keep_flag` proves the premise for each run that starts where all other code is inert. Inert code has
no byte 0x5d, so it cannot run TSTORE, and no byte 0xf0 or 0xf5, so it cannot create a contract.

This is a check of the bytes that the state holds, and not of what the code does. It lasts for the whole run, since no frame of
such a run creates a contract. `Both/PremisesHold.lean` uses it for one real transaction.
-/

namespace AaveV3EthereumVerify.Proofs.Both

open EthLib
open EthLib.Base (Fork U256 Address Bytes32 Hash32)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.State.TransactionState
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.System

/-! ## Code -/

/-- The code has no byte 0x5d (TSTORE), 0xf0 (CREATE) or 0xf5 (CREATE2), and it is too long or too short to name a delegate. -/
def Inert (code : ByteArray) : Prop :=
  code.size ≠ DELEGATION_SIZE ∧ ∀ i (h : i < code.size), code[i] ≠ 0x5d ∧ code[i] ≠ 0xf0 ∧ code[i] ≠ 0xf5

/-- The code is that of one of the two contracts, or it is inert. -/
def Tame (code : ByteArray) : Prop := code = Code.AavePoolEth.CODE ∨ code = Code.AavePoolEthImpl.CODE ∨ Inert code

/-- Every code that the state holds is tame. -/
def Held (state : TransactionState) : Prop := ∀ hash code, state.getCode hash = .ok code → Tame code

theorem Tame.noDelegate {code : ByteArray} (h : Tame code) (txEnv : TransactionEnvironment Spec.F) (dest : Address) :
    delegateOf txEnv dest code = none := by
  have size : code.size ≠ DELEGATION_SIZE := by
    rcases h with rfl | rfl | h
    · rw [Code.AavePoolEth.size_CODE]; decide
    · rw [Code.AavePoolEthImpl.size_CODE]; decide
    · exact h.1
  have other : isValidDelegation code = false := by simp [isValidDelegation, size]
  unfold delegateOf
  split
  · simp [delegatedAddress, other]
  · rfl

/-- Both states have the same code under each hash. -/
def SameCodes (s t : TransactionState) : Prop := ∀ hash, t.getCode hash = s.getCode hash

theorem SameCodes.held {s t : TransactionState} (h : SameCodes s t) (held : Held s) : Held t :=
  fun hash code found => held hash code ((h hash).symm.trans found)

theorem sameCodes_selfdestruct {evm after : Frame} {beneficiary : Address} {refund : Nat}
    (h : finishSelfdestruct Spec.F beneficiary refund evm = .ok after) : SameCodes evm.state after.state := by
  obtain ⟨⟨-, st, moved⟩, rfl⟩ := finishSelfdestruct_steps h
  intro hash
  show st.getCode hash = _
  unfold selfdestructTransfer at moved
  split at moved
  · obtain ⟨_, h1, moved⟩ := Base.bind_ok_iff.mp moved
    obtain ⟨_, h2, h3⟩ := Base.bind_ok_iff.mp h1
    have same := (congrFun (getCode_modifyState h3) hash).trans (congrFun (getCode_modifyState h2) hash)
    split at moved
    · exact (congrFun (getCode_modifyState moved) hash).trans same
    · cases moved; exact same
  · obtain ⟨_, h1, moved⟩ := Base.bind_ok_iff.mp moved
    exact (congrFun (getCode_modifyState moved) hash).trans (congrFun (getCode_modifyState h1) hash)

/-- Each step of each frame keeps the code under each hash. Only the end of a creation stores new code. -/
theorem stepRules_sameCodes : StepRules Spec.F (fun a b : Frame => SameCodes a.state b.state) where
  trans hab hbc := fun hash => (hbc hash).trans (hab hash)
  static h := fun hash => h.tracker.getCode hash
  sstore _ _ _ _ h := getCode_setStorage h
  tstore _ _ _ _ := fun _ => rfl
  log _ hs _ _ _ := fun hash => by rw [hs]
  selfdestruct _ _ h := sameCodes_selfdestruct h
  incrementNonce _ _ _ h := fun hash => congrFun (getCode_modifyState h) hash
  incorporate h := fun hash => by rw [state_incorporateChild]; exact h hash

theorem sameCodes_entered {message : Msg} {state entry : TransactionState} {substate entrySubstate : Substate}
    (h : Entered Spec.F message state substate entry entrySubstate) : SameCodes state entry := by
  have start : SameCodes state (startState Spec.F message state) := by
    rcases startState_cases message state with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
    · exact getCode_touchAccount _ _
    · exact fun _ => rfl
  rcases h with ⟨-, rfl, -⟩ | ⟨-, moved, -⟩
  · exact start
  · exact fun hash => (congrFun (getCode_moveEther moved) hash).trans (start hash)

/-! ## Instructions -/

/-- A call runs the code that the state holds for the account that it names, or for the delegate of that account. -/
theorem code_of_call {kind : CallKind} {evm caller : Frame} {message : Msg} {resume : Frame → Except EvmError Frame}
    (h : callStep kind evm = .ok (.child caller message resume)) :
    ∃ (dest : Address) (own : ByteArray), evm.state.getCode (evm.state.getAccount dest).codeHash = .ok own ∧
      (delegateOf evm.message.txEnv dest own = none →
        message.codeAddress = some dest ∧ message.code = own ∧ message.disablePrecompiles = false) ∧
      (message.currentTarget = dest ∨ message.currentTarget = evm.message.currentTarget) := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  have c1 := (staticStep_popCallOperands h1).1
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h; cases h
  have s3 := (c1.trans (staticStep_accessAddress e1 call.address)).trans (staticStep_recordAccountRead _ call.address)
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨_, hc⟩
  swap
  · cases hc
  obtain ⟨⟨callee, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  rcases keepReads_eq_ok h with h | ⟨_, hc⟩
  swap
  · cases hc
  obtain ⟨⟨subCall, e5⟩, h5, h⟩ := Base.bind_ok_iff.mp h
  have m5 : StaticStep evm e5 := (s3.trans (staticStep_accessDelegation h4)).trans (staticStep_payCall h5)
  rcases (finishCall_eq_ok h).2 with ⟨_, hc, -⟩ | ⟨-, -, hc⟩
  · cases hc
  cases hc
  rcases Sym.accessDelegation_cases _ call.address _ with ⟨x, hx⟩ | ⟨callee', sub, state', hx, -, -, -, resolved⟩
  · rw [hx] at h4; cases h4
  rw [hx] at h4
  cases h4
  obtain ⟨own, found, rest⟩ := resolved
  refine ⟨call.address, own, ?_, fun none => ?_, ?_⟩
  · have found : TransactionState.getCode _ _ = _ := found
    rw [getAccount_of_staticStep s3, s3.tracker.rest] at found
    exact found
  · rw [s3.message, none] at rest
    exact ⟨congrArg some rest.1, rest.2.1, rest.2.2⟩
  · show (if kind = .call ∨ kind = .staticcall then call.address else _) = _ ∨ _
    by_cases hk : kind = .call ∨ kind = .staticcall
    · exact .inl (ite_eq_left hk)
    · refine .inr ((ite_eq_right hk).trans ?_)
      show e5.message.currentTarget = _
      rw [m5.message]

/-- An instruction that sends a message is a call, or it is CREATE or CREATE2. -/
theorem call_or_create {op : Op} {run : Frame → Except EvmError (StepResult Spec.F Nat)}
    (h : messageInstruction Spec.F op = some run) :
    (∃ kind, run = callStep kind) ∨ ((op = .create ∨ op = .create2) ∧ ∃ kind, run = createStep kind) := by
  simp only [messageInstruction, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_some_iff] at h
  rcases h with hc | ⟨-, hc⟩
  · left
    cases op <;> simp only [callInstruction, callInstructionFor, reduceCtorEq] at hc
    all_goals (try split at hc) <;> cases hc
    all_goals exact ⟨_, rfl⟩
  · right
    cases op <;> simp only [createInstruction, reduceCtorEq] at hc
    all_goals (try split at hc) <;> cases hc
    · exact ⟨.inl rfl, _, rfl⟩
    · exact ⟨.inr rfl, _, rfl⟩

/-- An instruction other than TSTORE keeps all transient storage. -/
theorem transient_unless_tstore {f g : Frame} {address : Address} {op : Op} {run : Frame → Except EvmError Frame}
    (other : op ≠ .tstore) (hr : instruction Spec.F op = some run) (h : run f = .ok g) : SameTransient address f g := by
  by_cases away : f.message.currentTarget = address
  swap
  · exact transient_instruction away hr h
  apply instruction_cases hr <;> intro hf
  · exact .static (.of_sameContext (stackOnlyStep_sameContext hf h))
  · exact .static (.of_sameContext (controlFlowStep_sameContext hf h))
  · exact .static (.of_sameContext (memoryDataStep_sameContext hf h))
  · exact .static (staticStep_returnOpStep hf h)
  · exact .static (.of_sameContext (environmentStep_sameContext hf h))
  · exact .static (staticStep_accountStep hf h)
  · cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at hf
    case sload => subst hf; exact .static (staticStep_sloadStep h)
    case sstore => subst hf; exact transient_sstore h
  · cases op <;> simp only [transientStorageStep, reduceCtorEq] at hf <;> split at hf <;>
      simp only [Option.some.injEq, reduceCtorEq] at hf <;> subst hf
    · exact .static (.of_sameContext (tloadStep_sameContext h))
    · exact absurd rfl other
  · cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    obtain ⟨_, -, -, -, -, same, -⟩ := logStep_eq_ok h
    exact fun key => by rw [same]
  · cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    exact transient_selfdestruct h

/-- A step of inert code keeps all transient storage. -/
theorem inert_step {f g : Frame} (inert : Inert f.code) (h : step Spec.F f = .ok (.next g)) (address : Address) (key : Bytes32) :
    g.state.getTransientStorage address key = f.state.getTransientStorage address key := by
  rcases step_eq_ok_iff.mp h with ⟨-, h⟩ | ⟨within, op, decoded, ⟨run, after, hr, hrun, h⟩ | ⟨run, -, hm, hrun⟩⟩
  · cases h; rfl
  · cases h
    refine transient_unless_tstore (fun same => ?_) hr hrun key
    have byte := (Op.ofByte_eq_some_iff.mp decoded).1
    rw [same] at byte
    exact (inert.2 _ within).1 byte.symm
  · have same : (launchState (.next g : StepResult Spec.F Nat)).transientStorage = f.state.transientStorage := by
      rcases messageInstruction_eq_some hm with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact transient_call hrun
      · exact transient_create hrun
    have same : g.state.transientStorage = f.state.transientStorage := same
    unfold TransactionState.getTransientStorage
    rw [same]

/-! ## Messages and frames -/

/-- What holds of each message of such a run, with the state that it is sent from: it is a call, and all code is tame. -/
structure CalmCall (message : Msg) (state : TransactionState) : Prop where
  sound : Sound message
  tame : Tame message.code
  target : message.target ≠ none
  account : precompileAddress Spec.F message = none →
    Precompiles.isPrecompile Spec.F message.currentTarget.toU256.toNat = false
  held : Held state

/-- What holds of each frame of such a run. -/
structure Calm (evm : Frame) : Prop where
  seen : Seen evm
  code : evm.code = evm.message.code
  tame : Tame evm.message.code
  target : evm.message.target ≠ none
  account : Precompiles.isPrecompile Spec.F evm.message.currentTarget.toU256.toNat = false
  held : Held evm.state

variable {evm caller after child ended : Frame} {message : Msg} {resume : Frame → Except EvmError Frame}
  {start : BurnStart Spec.F Nat}

theorem CalmCall.entered {state entry : TransactionState} {substate entrySubstate : Substate} (h : CalmCall message state)
    (entered : Entered Spec.F message state substate entry entrySubstate) : CalmCall message entry :=
  ⟨h.sound, h.tame, h.target, h.account, (sameCodes_entered entered).held h.held⟩

theorem Calm.first {state entry : TransactionState} {substate entrySubstate : Substate} (h : CalmCall message entry)
    (selected : precompileAddress Spec.F message = none)
    (entered : Entered Spec.F message state substate entry entrySubstate) :
    Calm (startFrame message entry entrySubstate (GasMeter.start message.gas message.reservoir)) :=
  ⟨⟨entry, [], .first h.sound selected entered⟩, rfl, h.tame, h.target, h.account selected, h.held⟩

theorem Calm.next (h : Calm evm) (running : evm.running = true) (stepped : step Spec.F evm = .ok (.next after)) :
    Calm after := by
  have same := message_next stepped
  have code := (stepRules_messageCode.step stepped).2
  obtain ⟨entry, calls, trail⟩ := h.seen
  exact ⟨⟨entry, calls, trail.next running stepped⟩, code.trans (h.code.trans (congrArg _ same.symm)),
    same ▸ h.tame, same ▸ h.target, same ▸ h.account, SameCodes.held (stepRules_sameCodes.step stepped) h.held⟩

/-- No frame of such a run creates a contract: the two contracts never do, and inert code cannot. -/
theorem Calm.no_create (h : Calm evm) (running : evm.running = true)
    (sent : step Spec.F evm = .ok (.child caller message resume)) : message.target ≠ none := by
  obtain ⟨entry, calls, trail⟩ := h.seen
  obtain ⟨_, _, entrySubstate, -, path⟩ := trail.path
  have less := trail.less running sent
  have from_ : ∀ {code}, evm.message.code = code → CallOf code evm.message := fun code =>
    ⟨code, trail.sound.target.resolve_left h.target, trail.noPrecompile, h.account, trail.sound.precompiles,
      trail.sound.gas, trail.sound.calldata⟩
  rcases h.tame with c | c | inert
  · have from_ := from_ c
    obtain ⟨child, last, path, real⟩ := flight (p := Proxy.openSize) (by decide) from_.gas path running sent less
    obtain ⟨input, sends⟩ := Proxy.sent_to_stored from_ path real _ (List.mem_append_right _ (List.mem_singleton_self _))
    rw [sends.target]; nofun
  · have from_ := from_ c
    obtain ⟨child, last, path, real⟩ := flight (p := Pool.anySize) (by decide) from_.gas path running sent less
    have key : ∀ {kind dest input}, OutCall.Sends ⟨caller, message, child⟩ evm.message kind dest input →
        message.target ≠ none := fun sends => by rw [sends.target]; nofun
    cases Pool.allowed_of_path from_ path real with
    | library _ _ _ sends => exact key sends
    | element _ _ sends => exact key sends
    | provider _ _ sends => exact key sends
    | aclManager _ _ _ _ sends => exact key sends
    | permit _ _ _ _ _ _ _ _ sends => exact key sends
  · rw [← h.code] at inert
    rcases step_eq_ok_iff.mp sent with ⟨-, h⟩ | ⟨within, op, decoded, ⟨_, _, -, -, h⟩ | ⟨run, -, hm, hrun⟩⟩
    · cases h
    · cases h
    · rcases call_or_create hm with ⟨_, rfl⟩ | ⟨creates, -⟩
      · exact callStep_target_ne hrun
      · have byte := (Op.ofByte_eq_some_iff.mp decoded).1
        rcases creates with rfl | rfl
        · exact absurd byte.symm (inert.2 _ within).2.1
        · exact absurd byte.symm (inert.2 _ within).2.2

theorem Calm.sends (h : Calm evm) (running : evm.running = true)
    (sent : step Spec.F evm = .ok (.child caller message resume)) : CalmCall message caller.state := by
  obtain ⟨entry, calls, trail⟩ := h.seen
  have sound := sound_of_sent trail.sound trail.fed running sent
  have target := h.no_create running sent
  have held : Held caller.state := SameCodes.held (stepRules_sameCodes.step sent).1 h.held
  rcases step_eq_ok_iff.mp sent with ⟨-, h'⟩ | ⟨within, op, decoded, ⟨_, _, -, -, h'⟩ | ⟨run, -, hm, hrun⟩⟩
  · cases h'
  · cases h'
  rcases call_or_create hm with ⟨_, rfl⟩ | ⟨-, _, rfl⟩
  swap
  · exact absurd (target_of_create hrun) target
  obtain ⟨dest, own, found, resolved, here⟩ := code_of_call hrun
  have tame := h.held _ _ found
  obtain ⟨address, code, enabled⟩ := resolved (tame.noDelegate _ _)
  refine ⟨sound, code ▸ tame, target, fun selected => ?_, held⟩
  rcases here with here | here
  · rw [here]
    unfold precompileAddress at selected
    rw [address, sound.precompiles] at selected
    dsimp only [Option.bind] at selected
    split at selected
    · cases selected
    · rename_i no; simpa using no
  · rw [here]; exact h.account

theorem Calm.resumed (h : Calm evm) (running : evm.running = true)
    (sent : step Spec.F evm = .ok (.child caller message resume)) (ran : Ran (.child caller message) child)
    (held : Held child.state) (resumed : resume child = .ok after) : Calm after := by
  have same := message_resumed sent resumed
  have ctx := sameContext_of_step_eq_child sent resumed
  have code : after.code = evm.code :=
    ctx.code.trans ((code_incorporateChild _ _).trans (stepRules_messageCode.step sent).1.2)
  obtain ⟨entry, calls, trail⟩ := h.seen
  refine ⟨⟨entry, _, trail.resumed running sent ran resumed⟩, code.trans (h.code.trans (congrArg _ same.symm)),
    same ▸ h.tame, same ▸ h.target, same ▸ h.account, ?_⟩
  rw [ctx.state, state_incorporateChild]
  exact held

/-! ## Whole runs -/

/-- How such a run starts: with a call, or with a frame of one. -/
def CalmStart : BurnStart Spec.F Nat → Prop
  | .frame evm => Calm evm
  | .body evm => ∃ state substate entry entrySubstate, CalmCall evm.message entry ∧
      Entered Spec.F evm.message state substate entry entrySubstate ∧
      evm = startFrame evm.message entry entrySubstate (GasMeter.start evm.message.gas evm.message.reservoir)
  | .call message state _ meter => CalmCall message state ∧ meter = GasMeter.start message.gas message.reservoir
  | .create .. => False

theorem calmStart_child (h : CalmCall message caller.state) : CalmStart (.child caller message) := by
  rw [BurnStart.child_eq_call h.target]
  exact ⟨h, rfl⟩

/-- At the end of such a run all code is still tame. -/
theorem held_of_burns {log : BurnLog} (run : RunBurns Spec.F Nat start ended log) (h : CalmStart start) :
    Held ended.state := by
  induction run with
  | stopped => exact h.held
  | halt => exact h.held
  | next running stepped _ ih => exact ih (h.next running stepped)
  | child running sent run resumed _ ihRun ihTail =>
    exact ihTail (h.resumed running sent (ran_of_burns run) (ihRun (calmStart_child (h.sends running sent))) resumed)
  | failedResume => exact h.held
  | bodyFrame selected _ ih =>
    obtain ⟨_, _, entry, _, calm, entered, same⟩ := h
    refine ih ?_
    show Calm _
    rw [same]
    exact .first calm selected entered
  | skipPrecompile =>
    obtain ⟨_, _, entry, _, calm, entered, same⟩ := h
    show Held _
    rw [same]
    exact calm.held
  | precompile _ _ ran =>
    obtain ⟨_, _, entry, _, calm, entered, same⟩ := h
    refine SameCodes.held (s := entry) (fun hash => ?_) calm.held
    rw [(staticStep_runPrecompile ran).tracker.getCode, same]
    rfl
  | @call message state entry substate entrySubstate meter ended log entered _ same ih =>
    obtain ⟨calm, rfl⟩ := h
    rcases rollbackOnError_cases state ended with ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hr]
    · exact SameCodes.held (s := state) (getCode_restoreTxState same) calm.held
    · exact ih ⟨_, _, _, _, calm.entered entered, entered, rfl⟩
  | createRollback | createKeep => exact h.elim

/-- Every frame that such a run reaches is calm. -/
theorem calm_of_reaches (reached : RunReaches Spec.F Nat start evm) (h : CalmStart start) : Calm evm := by
  induction reached with
  | here => exact h
  | next running stepped _ ih => exact ih (h.next running stepped)
  | childRun running sent _ ih => exact ih (calmStart_child (h.sends running sent))
  | childTail running sent run resumed _ ih =>
    exact ih (h.resumed running sent (ran_of_burns run)
      (held_of_burns run (calmStart_child (h.sends running sent))) resumed)
  | body selected _ ih =>
    obtain ⟨_, _, entry, _, calm, entered, same⟩ := h
    refine ih ?_
    show Calm _
    rw [same]
    exact .first calm selected entered
  | call entered _ ih =>
    obtain ⟨calm, rfl⟩ := h
    exact ih ⟨_, _, _, _, calm.entered entered, entered, rfl⟩
  | create => exact h.elim

/-- **The premise can hold**: it holds in each run from a state where all code, but that of the two contracts, is inert. -/
theorem libraries_keep_flag (h : CalmStart start) : LibrariesKeepFlag start := by
  intro evm after reached _ stepped foreign
  have calm := calm_of_reaches reached h
  have inert : Inert evm.message.code := by
    rcases calm.tame with c | c | c
    · exact absurd ⟨foreign.1, calm.target, c⟩ foreign.2.1
    · exact absurd ⟨foreign.1, calm.target, c⟩ foreign.2.2
    · exact c
  exact inert_step (calm.code ▸ inert) stepped _ _

end AaveV3EthereumVerify.Proofs.Both
