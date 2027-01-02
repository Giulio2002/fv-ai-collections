import EthLib.Execution.Proofs.Evm.Call.Reads
import EthLib.Execution.Proofs.Evm.Call.StepRules
import EthLib.Execution.Proofs.Evm.Instructions.Static
import EthLib.Execution.Proofs.Evm.Instructions.TransientStorage

/-!
# Only the account of the frame changes its transient storage (`AaveV3EthereumVerify.Proofs.Both.Transient`)

EIP-1153: TSTORE writes the transient storage of the account that the frame runs on, and nothing else writes any.
-/

namespace AaveV3EthereumVerify.Proofs.Both

open EthLib EthLib.Execution EthLib.Execution.Evm
open EthLib.Base (Fork U256 Address Bytes32)
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.State.TransactionState

variable {fork : Fork} {Meter : Type} [GasMeter Meter] {f g : Evm fork Meter} {address : Address}

/-- Both frames read the same transient storage of `address`. -/
def SameTransient (address : Address) (f g : Evm fork Meter) : Prop :=
  ∀ key, g.state.getTransientStorage address key = f.state.getTransientStorage address key

omit [GasMeter Meter] in
theorem SameTransient.static (h : StaticStep f g) : SameTransient address f g :=
  fun key => (h.state address List.not_mem_nil).2.2 key

theorem transient_modifyState {t u : TransactionState} {a : Address} {change : State.Account → Except State.StateError State.Account}
    (h : t.modifyState fork a change = .ok u) : u.transientStorage = t.transientStorage := by
  obtain ⟨_, -, rfl⟩ := modifyState_eq_ok_iff.mp h
  split <;> rfl

theorem transient_sstore (h : sstoreStep f = .ok g) : SameTransient address f g := by
  obtain ⟨-, x, _, _, e2, h1, h2, -, h⟩ := sstoreStep_eq_ok h
  have popped := (popWord_sameContext h1).trans (popWord_sameContext h2)
  have read := (staticStep_accessStorageKey e2 e2.message.currentTarget (U256.toBeBytes x)).trans
    (staticStep_recordStorageRead _ e2.message.currentTarget (U256.toBeBytes x))
  rcases h with ⟨e4, e5, st, h4, h5, -, stored, rfl⟩ | ⟨e, -, rfl⟩
  · have paid := read.trans (.of_sameContext ((sameContext_refillStateGas _ _).trans
      ((chargeGas_sameContext h4).trans (chargeStateGas_sameContext h5))))
    exact fun key => (getTransientStorage_setStorage (Base.mapError_ok_iff.mp stored) address key).trans
      (SameTransient.static ((StaticStep.of_sameContext popped).trans paid) key)
  · exact .static ((StaticStep.of_sameContext popped).trans (read.trans (staticStep_exceptionalHalt _ _)))

theorem transient_selfdestruct (h : selfdestructStep fork f = .ok g) : SameTransient address f g := by
  obtain ⟨word, -, paid, -, hpaid, -, -, ⟨refund, finished⟩ | halted⟩ := selfdestructStep_eq_ok h
  · suffices g.state.transientStorage = paid.state.transientStorage by
      intro key
      exact Eq.trans (by simp only [getTransientStorage, this]) (SameTransient.static hpaid key)
    obtain ⟨⟨-, st, moved⟩, rfl⟩ := finishSelfdestruct_steps finished
    unfold selfdestructTransfer at moved
    split at moved
    · obtain ⟨_, h1, moved⟩ := Base.bind_ok_iff.mp moved
      obtain ⟨_, h2, h3⟩ := Base.bind_ok_iff.mp h1
      have same := (transient_modifyState h3).trans (transient_modifyState h2)
      split at moved
      · exact (transient_modifyState moved).trans same
      · cases moved
        exact same
    · obtain ⟨_, h1, moved⟩ := Base.bind_ok_iff.mp moved
      exact (transient_modifyState moved).trans (transient_modifyState h1)
  · obtain ⟨error, rfl⟩ := halted
    exact .static (hpaid.trans (staticStep_exceptionalHalt _ _))

theorem transient_tstore (away : f.message.currentTarget ≠ address) (h : tstoreStep f = .ok g) : SameTransient address f g := by
  obtain ⟨⟨x, _⟩, h1, h'⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨v, r⟩, h2, -⟩ := Base.bind_ok_iff.mp h'
  have stack : f.stack.val = x :: v :: r.stack.val := by
    rw [(popWord_eq_ok h1).1, (popWord_eq_ok h2).1]
  exact fun key => tstoreStep_getTransientStorage_of_ne stack h (.inl (Ne.symm away))

/-- An instruction on another account keeps the transient storage of `address`. -/
theorem transient_instruction {op : Op} {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (away : f.message.currentTarget ≠ address) (hr : instruction fork op = some run) (h : run f = .ok g) :
    SameTransient address f g := by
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
    · exact transient_tstore away h
  · cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    obtain ⟨_, -, -, -, -, same, -⟩ := logStep_eq_ok h
    exact fun key => by rw [same]
  · cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    exact transient_selfdestruct h

/-- The state of the frame that a step goes on with, or that sends the message. -/
def launchState : StepResult fork Meter → TransactionState
  | .next g | .child g _ _ => g.state

variable {r : StepResult fork Meter}

theorem transient_call {kind : CallKind} (h : callStep kind f = .ok r) :
    (launchState r).transientStorage = f.state.transientStorage := by
  have hc := h
  rw [callStep_eq] at hc
  obtain ⟨⟨call, popped⟩, pop, -⟩ := Base.bind_ok_iff.mp hc
  have st := state_callStep pop h
  cases r <;> dsimp only [launchState] at st ⊢
  case' next =>
    rcases st with ⟨-, -, hh, -⟩ | ⟨hh, -⟩ | hh <;> rw [hh]
    · rfl
  case' child => rw [st]
  all_goals
    cases ((f.state.getAccountCode call.address).mapError EvmError.state).toOption.bind
      (delegateOf f.message.txEnv call.address) <;> rfl

theorem transient_create {two : CreateKind} (h : createStep two f = .ok r) :
    (launchState r).transientStorage = f.state.transientStorage := by
  obtain ⟨run, launched⟩ := createStepUsing_run h
  rw [← run.sameContext.state]
  rcases state_launchCreate launched with ⟨-, after, rfl, hs⟩ | ⟨-, -, -, _, -, rest⟩
  · simp only [launchState, hs]
    rfl
  · cases r <;> dsimp only [launchState] at rest ⊢
    · rcases rest with ⟨hs, -⟩ | ⟨-, hi⟩
      · rw [hs]; rfl
      · exact (transient_modifyState hi).trans rfl
    · exact (transient_modifyState rest.2).trans rfl

/-- A step on another account keeps the transient storage of `address`, also in the frame that sends a message. -/
theorem transient_step (away : f.message.currentTarget ≠ address) (h : step fork f = .ok r) (key : Bytes32) :
    (launchState r).getTransientStorage address key = f.state.getTransientStorage address key := by
  rcases step_eq_ok_iff.mp h with ⟨-, rfl⟩ | ⟨-, op, -, ⟨run, after, hr, hrun, rfl⟩ | ⟨run, -, hm, hrun⟩⟩
  · rfl
  · exact transient_instruction away hr hrun key
  · have same : (launchState r).transientStorage = f.state.transientStorage := by
      rcases messageInstruction_eq_some hm with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact transient_call hrun
      · exact transient_create hrun
    simp only [getTransientStorage, same]

/-- A step that sends a message keeps all transient storage, on any account. -/
theorem transient_sent {caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)} (h : step fork f = .ok (.child caller message resume)) :
    caller.state.transientStorage = f.state.transientStorage := by
  rcases step_eq_ok_iff.mp h with ⟨-, h⟩ | ⟨-, op, -, ⟨_, _, -, -, h⟩ | ⟨run, -, hm, hrun⟩⟩
  · cases h
  · cases h
  · rcases messageInstruction_eq_some hm with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact transient_call hrun
    · exact transient_create hrun

/-! ## Messages -/

/-- A message starts with the transient storage of its caller. -/
theorem transient_entered {message : Message fork} {state entry : TransactionState} {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate) : entry.transientStorage = state.transientStorage := by
  have start : (startState fork message state).transientStorage = state.transientStorage := by
    rcases startState_cases message state with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
    unfold touchAccount
    split <;> rfl
  rcases h with ⟨-, rfl, -⟩ | ⟨-, moved, -⟩
  · exact start
  · obtain ⟨_, h1, h2⟩ := Base.bind_ok_iff.mp moved
    exact (transient_modifyState h2).trans ((transient_modifyState h1).trans start)

theorem transient_prepared {state prepared : TransactionState} {target : Address}
    (h : prepareCreation fork state target = .ok prepared) : prepared.transientStorage = state.transientStorage := by
  rcases prepareCreation_eq_ok h with ⟨-, h⟩ | ⟨-, rfl⟩
  · exact (transient_modifyState (t := (state.destroyStorage target).markAccountCreated target) h).trans rfl
  · rfl

theorem transient_setCode {state after : TransactionState} {target : Address} {code : ByteArray}
    (h : state.setCode fork target code = .ok after) : after.transientStorage = state.transientStorage := by
  unfold setCode at h
  dsimp only at h
  refine (transient_modifyState h).trans ?_
  split <;> rfl

end AaveV3EthereumVerify.Proofs.Both
