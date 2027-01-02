import AaveV3EthereumVerify.Proofs.Both.Certificate
import AaveV3EthereumVerify.Proofs.Both.Transient
import AaveV3EthereumVerify.Proofs.Sym.Reply
import AaveV3EthereumVerify.Spec.System

/-!
# Every frame of a run has a run of its own message (`AaveV3EthereumVerify.Proofs.Both.Seen`)

`RunReaches` gives the frames of a run at any depth. The statements about one contract speak about `Visits`: the steps
of one message from its start. `seen_of_reaches` goes from the first to the second.
-/

namespace AaveV3EthereumVerify.Proofs.Both

open EthLib
open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.System

/-! ## Messages that the EVM builds -/

/-- What holds of every message of a run. -/
structure Sound (message : Msg) : Prop where
  target : message.target = none ∨ message.target = some message.currentTarget
  creates : message.target = none → message.codeAddress = none
  precompiles : message.txEnv.precompiles = some
  gas : message.gas < 2 ^ 256
  calldata : message.calldata.size < 2 ^ 255

section
variable {fork : Fork} {Meter : Type} [GasMeter Meter] {evm caller : Evm fork Meter} {message : Message fork}
  {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}

theorem target_of_call {kind : CallKind} (h : callStep kind evm = .ok (.child caller message resume)) :
    message.target = some message.currentTarget := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, -, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h; cases h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨_, hc⟩
  · obtain ⟨⟨callee, e4⟩, -, h⟩ := Base.bind_ok_iff.mp h
    dsimp only at h
    rcases keepReads_eq_ok h with h | ⟨_, hc⟩
    · obtain ⟨⟨subCall, e5⟩, -, h⟩ := Base.bind_ok_iff.mp h
      rcases (finishCall_eq_ok h).2 with ⟨_, hc, -⟩ | ⟨-, -, hc⟩
      · cases hc
      · cases hc; rfl
    · cases hc
  · cases hc

theorem target_of_create {kind : CreateKind} (h : createStep kind evm = .ok (.child caller message resume)) :
    message.target = none := by
  obtain ⟨run, h⟩ := createStepUsing_run h
  unfold launchCreateUsing at h
  dsimp only at h
  split at h
  · obtain ⟨_, -, hc⟩ := Base.map_ok_iff.mp h; cases hc
  obtain ⟨address, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨_, hc⟩
  · obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · cases h; rfl
    · obtain ⟨_, -, hc⟩ := Base.bind_ok_iff.mp h; cases hc
  · cases hc

/-- A message goes to the account that it names, or it is a creation. -/
theorem target_of_sent (h : step fork evm = .ok (.child caller message resume)) :
    message.target = none ∨ message.target = some message.currentTarget := by
  rcases step_eq_ok_iff.mp h with ⟨-, hc⟩ | ⟨_, _, _, ⟨_, _, -, -, hc⟩ | ⟨_, -, hrun, h⟩⟩
  · cases hc
  · cases hc
  · rcases messageInstruction_eq_some hrun with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact .inr (target_of_call h)
    · exact .inl (target_of_create h)
end

variable {evm caller after child : Frame} {message : Msg} {resume : Frame → Except EvmError Frame}

/-- What a frame keeps about its gas and its memory. -/
structure Fed (evm : Frame) : Prop where
  aligned : evm.memory.size % 32 = 0
  paid : framePotential evm ≤ evm.message.gas

theorem Fed.gas (h : Fed evm) : GasMeter.gasHeld evm.gas ≤ evm.message.gas :=
  Nat.le_trans (gasHeld_le_framePotential evm) h.paid

/-- The message of a step is a message of the EVM. -/
theorem sound_of_sent (sound : Sound evm.message) (fed : Fed evm) (running : evm.running = true)
    (sent : step Spec.F evm = .ok (.child caller message resume)) : Sound message where
  target := target_of_sent sent
  creates := step_eq_child_codeAddress sent
  precompiles := by rw [(env_of_step_eq_child sent).2]; exact sound.precompiles
  gas := Nat.lt_trans (Nat.lt_of_lt_of_le (step_decreases Spec.F running sent).1 fed.gas) sound.gas
  calldata := by
    have kept := ((potentialKept_step running sent).1 fed.aligned).2
    have := Nat.lt_of_le_of_lt (Sym.resultOut_step sent).1 (Sym.size_lt_of_gas (Nat.le_trans
      (Nat.le_trans (Nat.le_add_left _ _) kept) fed.paid) sound.gas)
    exact Nat.lt_trans this (by decide)

/-! ## The steps of one frame -/

/-- What is known of a frame of a run: its message started in the state `entry`, and has sent `calls` so far. -/
structure Trail (entry : TransactionState) (calls : List OutCall) (evm : Frame) : Prop where
  sound : Sound evm.message
  noPrecompile : precompileAddress Spec.F evm.message = none
  fed : Fed evm
  path : ∃ state substate entrySubstate, Entered Spec.F evm.message state substate entry entrySubstate ∧
    Path (processRunner Spec.F evm.message.gas)
      (startFrame evm.message entry entrySubstate (GasMeter.start evm.message.gas evm.message.reservoir)) calls evm

/-- A frame of a run has the steps of its own message up to it. -/
def Seen (evm : Frame) : Prop := ∃ entry calls, Trail entry calls evm

/-- A path may go on with one more step of its own. -/
theorem path_next {bound : Nat} {runChild : MessageRunner Spec.F Nat bound} {start : Frame} {calls : List OutCall}
    (path : Path runChild start calls evm) (running : evm.running = true)
    (stepped : step Spec.F evm = .ok (.next after)) : Path runChild start calls after := by
  induction path with
  | here => exact .own (.next running stepped) (.here _)
  | own first _ ih => exact .own first (ih running stepped)
  | call run sent lt ran resumed _ ih => exact .call run sent lt ran resumed (ih running stepped)
  | callHalt => cases running

/-- A path may go on with one more message. -/
theorem path_call {bound : Nat} {runChild : MessageRunner Spec.F Nat bound} {start : Frame} {calls : List OutCall}
    {child : { child : Frame // GasMeter.gasHeld child.gas ≤ message.gas }}
    (path : Path runChild start calls evm) (running : evm.running = true)
    (sent : step Spec.F evm = .ok (.child caller message resume)) (lt : message.gas < bound)
    (ran : runChild caller message lt = .ok child) (resumed : resume child.1 = .ok after) :
    Path runChild start (calls ++ [⟨caller, message, child.1⟩]) after := by
  induction path with
  | here => exact .call running sent lt ran resumed (.here _)
  | own first _ ih => exact .own first (ih running sent)
  | call run sent' lt' ran' resumed' _ ih => exact .call run sent' lt' ran' resumed' (ih running sent)
  | callHalt => cases running

/-- The frame that a message ends with holds no more than the gas of the message. -/
theorem potential_of_runner {bound : Nat} {lt : message.gas < bound}
    {child : { child : Frame // GasMeter.gasHeld child.gas ≤ message.gas }}
    (ran : processRunner Spec.F bound caller message lt = .ok child) : ChildPotential caller message child.1 := by
  have done : ∀ {ended : Frame}, Sym.MessagePaid message caller.state caller.substate.child
      (GasMeter.start message.gas message.reservoir) ended → ChildPotential caller message ended := by
    intro ended h
    have := h.1
    rw [LawfulGasMeter.gasHeld_start] at this
    exact this
  unfold processRunner at ran
  split at ran
  · exact done ((Sym.messagePaid (by decide) message.gas).1 message _ _ _ _ rfl child ran)
  · exact done ((Sym.messagePaid (by decide) message.gas).2 message _ _ _ _ rfl child ran)

theorem message_next (stepped : step Spec.F evm = .ok (.next after)) : after.message = evm.message :=
  (stepRules_messageCode.step stepped).1

theorem message_resumed (sent : step Spec.F evm = .ok (.child caller message resume)) (resumed : resume child = .ok after) :
    after.message = evm.message :=
  (sameContext_of_step_eq_child sent resumed).message.trans
    ((message_incorporateChild _ _).trans (stepRules_messageCode.step sent).1.1)

variable {entry : TransactionState} {calls : List OutCall}

/-- The first frame of a message. -/
theorem Trail.first {state : TransactionState} {substate entrySubstate : Substate} (sound : Sound message)
    (selected : precompileAddress Spec.F message = none)
    (entered : Entered Spec.F message state substate entry entrySubstate) :
    Trail entry [] (startFrame message entry entrySubstate (GasMeter.start message.gas message.reservoir)) := by
  refine ⟨sound, selected, ⟨rfl, ?_⟩, state, substate, entrySubstate, entered, .here _⟩
  rw [framePotential_startFrame, LawfulGasMeter.gasHeld_start]
  exact Nat.le_refl _

/-- The next frame of a frame of a run. -/
theorem Trail.next (h : Trail entry calls evm) (running : evm.running = true)
    (stepped : step Spec.F evm = .ok (.next after)) : Trail entry calls after := by
  have same := message_next stepped
  obtain ⟨state, substate, entrySubstate, entered, path⟩ := h.path
  have kept := (potentialKept_step running stepped) h.fed.aligned
  exact ⟨same ▸ h.sound, same ▸ h.noPrecompile, ⟨kept.1, by rw [same]; exact Nat.le_trans kept.2 h.fed.paid⟩,
    state, substate, entrySubstate, same ▸ entered, same ▸ path_next path running stepped⟩

/-- A message has less gas than the frame that sends it. -/
theorem Trail.less (h : Trail entry calls evm) (running : evm.running = true)
    (sent : step Spec.F evm = .ok (.child caller message resume)) : message.gas < evm.message.gas :=
  Nat.lt_of_lt_of_le (step_decreases Spec.F running sent).1 h.fed.gas

/-- The frame after a message that a frame of a run sent. -/
theorem Trail.resumed (h : Trail entry calls evm) (running : evm.running = true)
    (sent : step Spec.F evm = .ok (.child caller message resume)) (ran : Ran (.child caller message) child)
    (resumed : resume child = .ok after) : Trail entry (calls ++ [⟨caller, message, child⟩]) after := by
  have same := message_resumed sent resumed
  obtain ⟨state, substate, entrySubstate, entered, path⟩ := h.path
  have lt := h.less running sent
  obtain ⟨within, ran⟩ := runner_of_ran ran lt
  have kept := (potentialKept_step running sent).2 _ _ resumed (potential_of_runner ran) h.fed.aligned
  exact ⟨same ▸ h.sound, same ▸ h.noPrecompile, ⟨kept.1, by rw [same]; exact Nat.le_trans kept.2 h.fed.paid⟩,
    state, substate, entrySubstate, same ▸ entered, same ▸ path_call path running sent lt ran resumed⟩

/-! ## All frames of a run -/

/-- How a run starts: with a message of the EVM, or with a frame of one. -/
def Fit : BurnStart Spec.F Nat → Prop
  | .frame evm => Seen evm
  | .body evm => Sound evm.message ∧ ∃ state substate entry entrySubstate,
      Entered Spec.F evm.message state substate entry entrySubstate ∧
      evm = startFrame evm.message entry entrySubstate (GasMeter.start evm.message.gas evm.message.reservoir)
  | .call message _ _ meter | .create message _ _ meter =>
      Sound message ∧ meter = GasMeter.start message.gas message.reservoir

theorem fit_child (sound : Sound message) : Fit (.child caller message) := by
  unfold BurnStart.child
  split <;> exact ⟨sound, rfl⟩

theorem fit_of_sent {start : BurnStart Spec.F Nat} (h : AsSent start) : Fit start := by
  obtain ⟨message, state, substate, gas, calldata, env, ⟨target, rfl⟩ | ⟨target, address, -, -, -, rfl⟩⟩ := h
  · exact ⟨⟨.inr target, fun empty => by (rw [empty] at target; cases target), env, gas, calldata⟩, rfl⟩
  · exact ⟨⟨.inl target, fun _ => address, env, gas, calldata⟩, rfl⟩

/-- Every frame that a run reaches is a frame of the run of its own message. -/
theorem seen_of_reaches {start : BurnStart Spec.F Nat} (h : RunReaches Spec.F Nat start evm) (fit : Fit start) :
    Seen evm := by
  induction h with
  | here => exact fit
  | next running stepped _ ih =>
    obtain ⟨entry, calls, trail⟩ := fit
    exact ih ⟨entry, calls, trail.next running stepped⟩
  | childRun running sent _ ih =>
    obtain ⟨entry, calls, trail⟩ := fit
    exact ih (fit_child (sound_of_sent trail.sound trail.fed running sent))
  | childTail running sent run resumed _ ih =>
    obtain ⟨entry, calls, trail⟩ := fit
    exact ih ⟨entry, _, trail.resumed running sent (ran_of_burns run) resumed⟩
  | @body evm _ selected _ ih =>
    obtain ⟨sound, state, substate, entry, entrySubstate, entered, same⟩ := fit
    exact ih ⟨entry, [], by rw [same]; exact .first sound selected entered⟩
  | call entered _ ih =>
    obtain ⟨sound, rfl⟩ := fit
    exact ih ⟨sound, _, _, _, _, entered, rfl⟩
  | create _ _ ih => exact ih fit

/-- A frame of a run that runs `code` on the Pool is a frame of a call of `code`. -/
theorem Trail.callOf {code : ByteArray} (h : Trail entry calls evm) (on : OnPool code evm) : CallOf code evm.message where
  code := on.2.2
  target := h.sound.target.resolve_left on.2.1
  noPrecompile := h.noPrecompile
  account := by rw [on.1]; decide
  precompiles := h.sound.precompiles
  gas := h.sound.gas
  calldata := h.sound.calldata

end AaveV3EthereumVerify.Proofs.Both
