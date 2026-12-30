import Eip2935BlockHashVerify.Proofs.Transactions

/-!
# When a frame can have the caller `SYSTEM_ADDRESS`

Assumption A-1 says that no user transaction calls the contract as `SYSTEM_ADDRESS`. The caller of a
frame is the sender of the transaction, or the account whose code sent the message, or, for a
DELEGATECALL, the caller of that code. So `SYSTEM_ADDRESS` is a caller only if it signs the
transaction or if code runs there.
-/

set_option autoImplicit false

namespace Eip2935BlockHashVerify.Proofs.SystemCaller
open EthLib.Base (Fork Address bind_ok_iff map_ok_iff)
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Transactions
open Eip2935BlockHashVerify.Evm (TARGET_FORK)

section
variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The message of a CALL, CALLCODE, STATICCALL or DELEGATECALL has the caller that its frame gives. -/
theorem caller_of_callStep {kind : CallKind} {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : callStep kind evm = .ok (.child caller message resume)) :
    message.caller = evm.message.currentTarget ∨ message.caller = evm.message.caller := by
  rw [EthLib.Execution.Evm.callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  have s3 := ((staticStep_popCallOperands h1).1.trans (staticStep_accessAddress e1 call.address)).trans
    (staticStep_recordAccountRead _ call.address)
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨_, hc⟩
  swap
  · cases hc
  obtain ⟨⟨callee, e4⟩, h4, h⟩ := bind_ok_iff.mp h
  dsimp only at h
  rcases keepReads_eq_ok h with h | ⟨_, hc⟩
  swap
  · cases hc
  obtain ⟨⟨subCall, e5⟩, h5, h⟩ := bind_ok_iff.mp h
  have same : e5.message = evm.message :=
    ((s3.trans (staticStep_accessDelegation h4)).trans (staticStep_payCall h5)).message
  rcases (finishCall_eq_ok h).2 with ⟨_, hc, -⟩ | ⟨-, -, hc⟩
  · cases hc
  · cases hc
    rw [caller_callMessage, message_callerFrame, same]
    split
    · exact .inr rfl
    · exact .inl rfl

/-- CREATE and CREATE2 send only messages without a target. -/
theorem target_of_createStep {kind : CreateKind} {evm caller : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : createStep kind evm = .ok (.child caller message resume)) : message.target = none := by
  obtain ⟨run, h⟩ := createStepUsing_run h
  unfold launchCreateUsing at h
  dsimp only at h
  split at h
  · obtain ⟨after, -, hc⟩ := map_ok_iff.mp h
    cases hc
  obtain ⟨address, -, h⟩ := bind_ok_iff.mp h
  rcases keepReads_eq_ok h with hr | ⟨_, hc⟩
  swap
  · cases hc
  obtain ⟨e1, -, hr⟩ := bind_ok_iff.mp hr
  obtain ⟨e2, -, hr⟩ := bind_ok_iff.mp hr
  obtain ⟨state, -, hr⟩ := bind_ok_iff.mp hr
  split at hr
  · cases hr
    rfl
  · obtain ⟨e3, -, hr⟩ := bind_ok_iff.mp hr
    cases hr

/-- The caller of a message that a step sends is the account of the frame, or the caller of the
frame. -/
theorem caller_of_step_eq_child {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) :
    message.caller = evm.message.currentTarget ∨ message.caller = evm.message.caller := by
  cases create : message.target with
  | none => exact .inl (step_eq_child_create_caller h create)
  | some target =>
    rcases step_eq_ok_iff.mp h with ⟨-, he⟩ | ⟨_, _, _, ⟨_, _, -, -, he⟩ | ⟨_, -, hrun, hstep⟩⟩
    · cases he
    · cases he
    · rcases messageInstruction_eq_some hrun with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact caller_of_callStep hstep
      · rw [target_of_createStep hstep] at create
        cases create

end

/-- What holds of each frame, if `SYSTEM_ADDRESS` neither signs nor runs code. -/
def CallerOk (frame : Evm TARGET_FORK Nat) : Prop :=
  frame.message.caller ≠ SYSTEM_ADDRESS ∧ frame.code = frame.message.code

/-- The same for the start of a run. -/
def StartOk : BurnStart TARGET_FORK Nat → Prop
  | .frame frame => CallerOk frame
  | .body frame => CallerOk frame
  | .call message _ _ _ => message.caller ≠ SYSTEM_ADDRESS
  | .create message _ _ _ => message.caller ≠ SYSTEM_ADDRESS

/-- No code runs at `SYSTEM_ADDRESS` in this frame. -/
def Idle (frame : Evm TARGET_FORK Nat) : Prop :=
  frame.message.currentTarget = SYSTEM_ADDRESS → frame.message.code.size = 0

theorem callerOk_of_runReaches {start : BurnStart TARGET_FORK Nat} {reached : Evm TARGET_FORK Nat}
    (run : RunReaches TARGET_FORK Nat start reached) (idle : ReachesAll Idle start)
    (ok : StartOk start) : CallerOk reached := by
  induction run with
  | here => exact ok
  | next running hstep _ ih =>
    have k := (stepRules_messageCode (fork := TARGET_FORK) (Meter := Nat)).step hstep
    exact ih (fun r hr => idle r (.next running hstep hr))
      ⟨by rw [k.1]; exact ok.1, by rw [k.1, k.2]; exact ok.2⟩
  | @childRun frame caller _ message _ running hstep _ ih =>
    refine ih (fun r hr => idle r (.childRun running hstep hr)) ?_
    have hc : message.caller ≠ SYSTEM_ADDRESS := by
      rcases caller_of_step_eq_child hstep with h | h <;> rw [h]
      · intro hat
        have := idle _ (.here _) hat
        rw [← ok.2] at this
        exact code_size_ne_zero_of_step_child hstep this
      · exact ok.1
    unfold BurnStart.child
    split <;> exact hc
  | childTail running hstep run resumed _ ih =>
    have k := ((stepRules_messageCode (fork := TARGET_FORK) (Meter := Nat)).step hstep).1
    have same := sameContext_of_step_eq_child hstep resumed
    refine ih (fun r hr => idle r (.childTail running hstep run resumed hr)) ⟨?_, ?_⟩
    · rw [same.message, message_incorporateChild, k.1]; exact ok.1
    · rw [same.message, same.code, message_incorporateChild, code_incorporateChild, k.1, k.2]
      exact ok.2
  | body selected _ ih => exact ih (fun r hr => idle r (.body selected hr)) ok
  | call entered _ ih => exact ih (fun r hr => idle r (.call entered hr)) ⟨ok, rfl⟩
  | create preparation _ ih => exact ih (fun r hr => idle r (.create preparation hr)) ok

/-- The first frame of a message has the caller of the message. -/
theorem firstFrame_caller {chainId : Nat} {message : Message TARGET_FORK} {state : TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    {first : FirstFrame TARGET_FORK Nat}
    (h : prepareFirstFrame (Meter := Nat) chainId message state substate auths paid = .ok first) :
    first.message.caller = message.caller := by
  cases htarget : message.target with
  | none =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_create_steps htarget h
    rfl
  | some target =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps htarget h
    exact run.result_of (P := fun first => first.message.caller = message.caller) (fun _ => rfl)
      fun _ _ _ => rfl

variable {env : BlockEnvironment TARGET_FORK} {block : BlockState} {included : Included}
  {tx : Transaction} {out : TransactionOutput}

/-- If `SYSTEM_ADDRESS` neither sends the transaction nor runs code in it, then it is the caller of no
frame. -/
theorem no_system_caller (sender : included.sender ≠ SYSTEM_ADDRESS)
    (idle : TransactionAll Nat (fun frame => frame.message.currentTarget = SYSTEM_ADDRESS →
      frame.message.code.size = 0) env block included tx out) :
    TransactionAll Nat (fun frame => frame.message.caller ≠ SYSTEM_ADDRESS)
      env block included tx out := by
  intro target bought message output settled run first hfirst reached hreached
  obtain ⟨-, -, hmessage, -⟩ := id run
  have hc : first.message.caller ≠ SYSTEM_ADDRESS := by
    rw [firstFrame_caller hfirst]
    have := caller_transactionMessage (message := message) hmessage
    rwa [this]
  refine (callerOk_of_runReaches hreached (idle run first hfirst) ?_).1
  unfold FirstFrame.start
  split <;> exact hc

end Eip2935BlockHashVerify.Proofs.SystemCaller
