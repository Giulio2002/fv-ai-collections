import AaveV3EthereumVerify.Proofs.Both.Flight
import AaveV3EthereumVerify.Proofs.Pool.Steady
import AaveV3EthereumVerify.Proofs.Proxy.Steady

/-!
# The reentrancy flag in whole runs (`AaveV3EthereumVerify.Proofs.Both.Flags`)

The three locked statements about `G` in `Spec/System.lean`: `flag_stays_set`, `flag_held_during_calls` and
`flag_balanced`. The executor says what each of the two contracts does to the flag in its own steps. An induction over
the certificate of a run puts this together with all that is called, at any depth.
-/

namespace AaveV3EthereumVerify.Proofs.Both

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.System
open AaveV3EthereumVerify.Proofs.Sym (calls_real)

variable {evm caller after child ended : Frame} {message : Msg} {resume : Frame → Except EvmError Frame}
  {entry state state' : TransactionState} {calls : List OutCall} {start : BurnStart Spec.F Nat} {P : Prop}

theorem flagOf_eq (same : state'.transientStorage = state.transientStorage) : flagOf state' = flagOf state := by
  show state'.getTransientStorage _ _ = state.getTransientStorage _ _
  unfold TransactionState.getTransientStorage
  rw [same]

theorem flagOf_word (same : (World.of state' POOL).transient = (World.of state POOL).transient) :
    flagOf state' = flagOf state := congrFun same GUARD_SLOT

/-! ## One frame -/

/-- The frame runs a guarded function of the Pool. -/
def Guarded (evm : Frame) : Prop := OnPool Code.AavePoolEthImpl.CODE evm ∧ SelectorIn evm.message.calldata GUARDED

theorem Guarded.of_message (h : Guarded after) (same : after.message = evm.message) : Guarded evm := by
  unfold Guarded OnPool at h ⊢
  rwa [same] at h

/-- A step of a frame keeps the flag, unless it is one of a guarded function that found the flag clear. -/
theorem flag_step (h : Trail entry calls evm) (running : evm.running = true)
    (stepped : step Spec.F evm = .ok (.next after)) (foreign : Foreign evm → flagOf after.state = flagOf evm.state)
    (free : Guarded evm → flagOf entry = 1) : flagOf after.state = flagOf evm.state := by
  obtain ⟨_, _, entrySubstate, -, path⟩ := h.path
  by_cases here : evm.message.currentTarget = POOL
  · by_cases proxy : OnPool Code.AavePoolEth.CODE evm
    · have call := h.callOf proxy
      have same := Proxy.steady_step call path (calls_real (by decide) call.gas path) running stepped
      rw [here] at same
      exact flagOf_word same
    by_cases implementation : OnPool Code.AavePoolEthImpl.CODE evm
    · have call := h.callOf implementation
      have real := calls_real (p := Pool.anySize) (by decide) call.gas path
      by_cases guarded : SelectorIn evm.message.calldata GUARDED
      · have checks : SelectorIn evm.message.calldata (GUARDED ++ CHECKED_ONLY) := by
          obtain ⟨k, mem, has⟩ := guarded
          exact ⟨k, List.mem_append_left _ mem, has⟩
        have good := Pool.idle_of_set call checks (by rw [here]; exact free ⟨implementation, guarded⟩) path real
        rcases good.wrote running after stepped with same | none
        · exact (same.1 POOL List.not_mem_nil).2.2 _
        · exact none.elim
      · have same := Pool.steady_step call guarded path real running stepped
        rw [here] at same
        exact flagOf_word same
    exact foreign ⟨here, proxy, implementation⟩
  · exact transient_step here stepped _

/-- What holds of each frame of a run, with the calls that its message has sent. Under `P` the run started with the
flag set. -/
structure Flagged (P : Prop) (entry : TransactionState) (calls : List OutCall) (evm : Frame) : Prop where
  trail : Trail entry calls evm
  set : P → flagOf entry = 1
  /-- Each callee of a guarded function left the flag set. -/
  held : Guarded evm → ∀ c ∈ calls, flagOf c.ended.state = 1
  /-- In all other frames the flag is as at the start of the message, and also in a guarded function that found it set. -/
  kept : (flagOf entry).toNat ≤ 1 → (Guarded evm → flagOf entry = 1) → flagOf evm.state = flagOf entry

theorem Flagged.first {substate entrySubstate : Substate} (sound : Sound message)
    (selected : precompileAddress Spec.F message = none)
    (entered : Entered Spec.F message state substate entry entrySubstate) (set : P → flagOf entry = 1) :
    Flagged P entry [] (startFrame message entry entrySubstate (GasMeter.start message.gas message.reservoir)) :=
  ⟨.first sound selected entered, set, (fun _ _ h => nomatch h), fun _ _ => rfl⟩

theorem Flagged.next (h : Flagged P entry calls evm) (running : evm.running = true)
    (stepped : step Spec.F evm = .ok (.next after)) (foreign : Foreign evm → flagOf after.state = flagOf evm.state) :
    Flagged P entry calls after := by
  have same := message_next stepped
  refine ⟨h.trail.next running stepped, h.set, fun guarded => h.held (guarded.of_message same), fun bool free => ?_⟩
  have free : Guarded evm → flagOf entry = 1 := fun guarded => free (guarded.of_message same.symm)
  exact (flag_step h.trail running stepped foreign free).trans (h.kept bool free)

/-- A guarded function sends each message with the flag set. -/
theorem Flagged.guarded_sent (h : Flagged P entry calls evm) (running : evm.running = true)
    (sent : step Spec.F evm = .ok (.child caller message resume)) (guarded : Guarded evm) : flagOf caller.state = 1 := by
  obtain ⟨_, _, entrySubstate, -, path⟩ := h.trail.path
  have call := h.trail.callOf guarded.1
  obtain ⟨child, last, path, real⟩ := flight (p := Pool.anySize) (by decide) call.gas path running sent
    (h.trail.less running sent)
  have left : Pool.LeftSet evm.message calls := fun c hc => by
    show (World.of c.ended.state evm.message.currentTarget).transient GUARD_SLOT = 1
    rw [guarded.1.1]
    exact h.held guarded c hc
  have set := Pool.set_at_call call guarded.2 path real left
  rw [guarded.1.1] at set
  exact set

/-- With the flag set at the start, each message is sent with the flag set. -/
theorem Flagged.set_sent (h : Flagged P entry calls evm) (sent : step Spec.F evm = .ok (.child caller message resume))
    (p : P) : flagOf caller.state = 1 := by
  have set := h.set p
  exact (flagOf_eq (transient_sent sent)).trans ((h.kept (by rw [set]; decide) fun _ => set).trans set)

theorem Flagged.resumed (h : Flagged P entry calls evm) (running : evm.running = true)
    (sent : step Spec.F evm = .ok (.child caller message resume)) (ran : Ran (.child caller message) child)
    (balanced : (flagOf caller.state).toNat ≤ 1 → flagOf child.state = flagOf caller.state)
    (resumed : resume child = .ok after) : Flagged P entry (calls ++ [⟨caller, message, child⟩]) after := by
  have same := message_resumed sent resumed
  refine ⟨h.trail.resumed running sent ran resumed, h.set, fun guarded c hc => ?_, fun bool free => ?_⟩
  · have guarded := guarded.of_message same
    rcases List.mem_append.mp hc with hc | hc
    · exact h.held guarded c hc
    · rw [List.mem_singleton.mp hc]
      have one := h.guarded_sent running sent guarded
      exact (balanced (by rw [one]; decide)).trans one
  · have kept := (flagOf_eq (transient_sent sent)).trans
      (h.kept bool fun guarded => free (guarded.of_message same.symm))
    rw [(sameContext_of_step_eq_child sent resumed).state, state_incorporateChild]
    exact (balanced (by rw [kept]; exact bool)).trans kept

/-- A frame that succeeds leaves the flag as it was at the start of its message. -/
theorem Flagged.passed (h : Flagged P entry calls evm) (bool : (flagOf entry).toNat ≤ 1) (stopped : evm.running = false)
    (success : evm.error = none) : flagOf evm.state = flagOf entry := by
  by_cases free : Guarded evm → flagOf entry = 1
  · exact h.kept bool free
  obtain ⟨guarded, clear⟩ := Classical.not_imp.mp free
  obtain ⟨_, _, entrySubstate, -, path⟩ := h.trail.path
  have call := h.trail.callOf guarded.1
  have left : Pool.LeftSet evm.message calls := fun c hc => by
    show (World.of c.ended.state evm.message.currentTarget).transient GUARD_SLOT = 1
    rw [guarded.1.1]
    exact h.held guarded c hc
  have zero := Pool.clear_of_success call guarded.2 path (calls_real (by decide) call.gas path) left stopped success
  rw [guarded.1.1] at zero
  refine Eq.trans zero (BitVec.eq_of_toNat_eq ?_).symm
  have : (flagOf entry).toNat ≠ 1 := fun h => clear (BitVec.eq_of_toNat_eq h)
  show (flagOf entry).toNat = 0
  omega

/-- No function that checks the flag succeeds, when it was set at the start of the message. -/
theorem Flagged.not_passed (h : Flagged P entry calls evm) (set : flagOf entry = 1) : ¬GuardPassed evm := by
  rintro ⟨on, checks, stopped, success⟩
  obtain ⟨_, _, entrySubstate, -, path⟩ := h.trail.path
  have call := h.trail.callOf on
  have good := Pool.idle_of_set call checks (by rw [on.1]; exact set) path (calls_real (by decide) call.gas path)
  rcases good.stop stopped with early | h
  · rcases early with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [success] at h <;> cases h
  · exact h success

/-! ## Each message leaves the flag as it was -/

/-- A message leaves the flag as it was, and so does a frame that succeeds, since the start of its message. -/
def Balances : BurnStart Spec.F Nat → Frame → Prop
  | .frame evm, ended => ∀ entry calls, Flagged False entry calls evm → (flagOf entry).toNat ≤ 1 →
      ended.error = none → flagOf ended.state = flagOf entry
  | .body evm, ended => ∀ state substate entry entrySubstate, Sound evm.message →
      Entered Spec.F evm.message state substate entry entrySubstate →
      evm = startFrame evm.message entry entrySubstate (GasMeter.start evm.message.gas evm.message.reservoir) →
      (flagOf entry).toNat ≤ 1 → ended.error = none → flagOf ended.state = flagOf entry
  | .call message state _ meter, ended | .create message state _ meter, ended => Sound message →
      meter = GasMeter.start message.gas message.reservoir → (flagOf state).toNat ≤ 1 →
      flagOf ended.state = flagOf state

theorem balances_child (h : Balances (.child caller message) child) (sound : Sound message) :
    (flagOf caller.state).toNat ≤ 1 → flagOf child.state = flagOf caller.state := by
  unfold BurnStart.child at h
  split at h <;> exact h sound rfl

theorem balances_of_burns {log : BurnLog} (run : RunBurns Spec.F Nat start ended log) (keep : LibrariesKeepFlag start) :
    Balances start ended := by
  induction run with
  | stopped evm stopped => exact fun _ _ h bool success => h.passed bool stopped success
  | halt | failedResume => exact fun _ _ _ _ h => nomatch h
  | next running stepped _ ih =>
    exact fun entry calls h => ih (fun e a r => keep e a (.next running stepped r)) entry calls
      (h.next running stepped (keep _ _ (.here _) running stepped))
  | child running sent run resumed _ ihRun ihTail =>
    exact fun entry calls h => ihTail (fun e a r => keep e a (.childTail running sent run resumed r)) entry _
      (h.resumed running sent (ran_of_burns run) (balances_child (ihRun fun e a r => keep e a (.childRun running sent r))
        (sound_of_sent h.trail.sound h.trail.fed running sent)) resumed)
  | bodyFrame selected _ ih =>
    intro state substate entry entrySubstate sound entered same
    exact ih (fun e a r => keep e a (.body selected r)) entry [] (by rw [same]; exact .first sound selected entered False.elim)
  | skipPrecompile =>
    intro state substate entry entrySubstate sound entered same _ _
    show flagOf _ = _
    rw [same]
    rfl
  | precompile _ _ ran =>
    intro state substate entry entrySubstate sound entered same _ _
    refine Eq.trans (((staticStep_runPrecompile ran).state POOL List.not_mem_nil).2.2 _) ?_
    rw [same]
    rfl
  | @call message state entry substate entrySubstate meter ended log entered _ _ ih =>
    rintro sound rfl bool
    have begins := flagOf_eq (transient_entered entered)
    rcases rollbackOnError_cases state ended with ⟨-, hr⟩ | ⟨success, hr⟩ <;> rw [hr]
    · exact flagOf_eq rfl
    · exact (ih (fun e a r => keep e a (.call entered r)) _ _ _ _ sound entered rfl (by rw [begins]; exact bool)
        success).trans begins
  | createRollback _ _ _ rolled =>
    intro _ _ _
    rw [rolled]
    exact flagOf_eq rfl
  | createKeep preparation _ _ kept ih =>
    intro sound meter bool
    have begins := flagOf_eq (transient_prepared preparation)
    have same := (ih (fun e a r => keep e a (.create preparation r)) sound meter (by rw [begins]; exact bool)).trans begins
    rcases kept with h | stored
    · rw [h]; exact same
    · exact (flagOf_eq (transient_setCode stored)).trans same

/-! ## Every frame of a run -/

/-- How a run starts: with a message of the EVM, or with a frame of one. Under `P` the flag is set. -/
def Starts (P : Prop) : BurnStart Spec.F Nat → Prop
  | .frame evm => ∃ entry calls, Flagged P entry calls evm
  | .body evm => Sound evm.message ∧ ∃ state substate entry entrySubstate,
      Entered Spec.F evm.message state substate entry entrySubstate ∧
      evm = startFrame evm.message entry entrySubstate (GasMeter.start evm.message.gas evm.message.reservoir) ∧
      (P → flagOf entry = 1)
  | .call message state _ meter | .create message state _ meter =>
      Sound message ∧ meter = GasMeter.start message.gas message.reservoir ∧ (P → flagOf state = 1)

theorem starts_child (sound : Sound message) (set : P → flagOf caller.state = 1) : Starts P (.child caller message) := by
  unfold BurnStart.child
  split <;> exact ⟨sound, rfl, set⟩

theorem starts_of_sent (sent : AsSent start) (set : P → flagOf start.state = 1) : Starts P start := by
  obtain ⟨message, state, substate, gas, calldata, env, ⟨target, rfl⟩ | ⟨target, address, -, -, -, rfl⟩⟩ := sent
  · exact ⟨⟨.inr target, fun empty => by (rw [empty] at target; cases target), env, gas, calldata⟩, rfl, set⟩
  · exact ⟨⟨.inl target, fun _ => address, env, gas, calldata⟩, rfl, set⟩

theorem flagged_of_reaches (reached : RunReaches Spec.F Nat start evm) (keep : LibrariesKeepFlag start)
    (fit : Starts P start) : ∃ entry calls, Flagged P entry calls evm := by
  induction reached with
  | here => exact fit
  | next running stepped _ ih =>
    obtain ⟨entry, calls, h⟩ := fit
    exact ih (fun e a r => keep e a (.next running stepped r))
      ⟨entry, calls, h.next running stepped (keep _ _ (.here _) running stepped)⟩
  | childRun running sent _ ih =>
    obtain ⟨entry, calls, h⟩ := fit
    exact ih (fun e a r => keep e a (.childRun running sent r))
      (starts_child (sound_of_sent h.trail.sound h.trail.fed running sent) (h.set_sent sent))
  | childTail running sent run resumed _ ih =>
    obtain ⟨entry, calls, h⟩ := fit
    exact ih (fun e a r => keep e a (.childTail running sent run resumed r)) ⟨entry, _, h.resumed running sent
      (ran_of_burns run) (balances_child (balances_of_burns run fun e a r => keep e a (.childRun running sent r))
        (sound_of_sent h.trail.sound h.trail.fed running sent)) resumed⟩
  | body selected _ ih =>
    obtain ⟨sound, state, substate, entry, entrySubstate, entered, same, set⟩ := fit
    exact ih (fun e a r => keep e a (.body selected r)) ⟨entry, [], by rw [same]; exact .first sound selected entered set⟩
  | call entered _ ih =>
    obtain ⟨sound, rfl, set⟩ := fit
    exact ih (fun e a r => keep e a (.call entered r))
      ⟨sound, _, _, _, _, entered, rfl, fun p => (flagOf_eq (transient_entered entered)).trans (set p)⟩
  | create preparation _ ih =>
    obtain ⟨sound, meter, set⟩ := fit
    exact ih (fun e a r => keep e a (.create preparation r))
      ⟨sound, meter, fun p => (flagOf_eq (transient_prepared preparation)).trans (set p)⟩

/-- A run that starts with the flag set keeps it set, and no function that checks it succeeds. -/
theorem set_of_reaches (reached : RunReaches Spec.F Nat start evm) (keep : LibrariesKeepFlag start)
    (fit : Starts True start) : flagOf evm.state = 1 ∧ ¬GuardPassed evm := by
  obtain ⟨entry, calls, h⟩ := flagged_of_reaches reached keep fit
  have set := h.set trivial
  exact ⟨(h.kept (by rw [set]; decide) fun _ => set).trans set, h.not_passed set⟩

/-! ## The locked statements -/

theorem flag_stays_set : System.flag_stays_set := fun _ _ sent keep set reached =>
  set_of_reaches reached keep (starts_of_sent sent fun _ => set)

theorem flag_held_during_calls : System.flag_held_during_calls := by
  intro start evm caller inner message resume sent keep reached on guarded running stepped within
  obtain ⟨entry, calls, h⟩ := flagged_of_reaches (P := False) reached keep (starts_of_sent sent False.elim)
  exact set_of_reaches within (fun e a r => keep e a (reached.trans (.childRun running stepped r)))
    (starts_child (sound_of_sent h.trail.sound h.trail.fed running stepped)
      fun _ => h.guarded_sent running stepped ⟨on, guarded⟩)

theorem flag_balanced : System.flag_balanced := by
  intro start ended sent keep bool ends
  have fit := fit_of_sent sent
  obtain ⟨message, state, substate, -, -, -, ⟨-, rfl⟩ | ⟨-, -, -, -, -, rfl⟩⟩ := sent
  · obtain ⟨within, h⟩ := ends
    obtain ⟨log, run⟩ := (processMessage_runBurns message.gas).1 message state substate _ _ rfl _ h
    exact balances_of_burns run keep fit.1 rfl bool
  · obtain ⟨within, h⟩ := ends
    obtain ⟨log, run⟩ := (processMessage_runBurns message.gas).2 message state substate _ _ rfl _ h
    exact balances_of_burns run keep fit.1 rfl bool

end AaveV3EthereumVerify.Proofs.Both
