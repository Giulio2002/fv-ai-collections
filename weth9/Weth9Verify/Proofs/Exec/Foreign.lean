import EthLib.Execution.Proofs.Evm.Call.Credited
import Weth9Verify.Proofs.Exec.Effect

/-!
# The code of other contracts (`Weth9Verify.Proofs.Exec.Foreign`)

What one step of a frame can do to WETH9 when the frame runs at another account.

* It keeps the code and the storage of WETH9, and its balance, unless it is a SELFDESTRUCT that names
  WETH9 as its beneficiary. That one can only raise the balance.
* A message that it sends to WETH9 is an ordinary call: it runs the pinned code and brings its value.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (Address Bytes32 U256 byteAtOrZero toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.State
open Weth9Verify.Evm
open Weth9Verify.Code.Weth9
open Weth9Verify.Spec.Weth9
open Weth9Verify.Spec.System

/-- The account of WETH9 and its storage are the same in both states. -/
def SameWeth (s t : TransactionState) : Prop :=
  t.getAccountOptional WETH = s.getAccountOptional WETH ∧
    ∀ key, t.getStorage WETH key = s.getStorage WETH key

namespace SameWeth

variable {s t u : TransactionState}

theorem refl (s : TransactionState) : SameWeth s s := ⟨rfl, fun _ => rfl⟩

theorem trans (h : SameWeth s t) (k : SameWeth t u) : SameWeth s u :=
  ⟨k.1.trans h.1, fun key => (k.2 key).trans (h.2 key)⟩

theorem of_outside {touched : List Address} (h : TransactionState.SameOutside touched s t)
    (away : WETH ∉ touched) : SameWeth s t :=
  ⟨(h WETH away).1, (h WETH away).2.1⟩

theorem store (h : SameWeth s t) : storeOf t = storeOf s := funext fun _ => h.2 _

theorem account (h : SameWeth s t) : t.getAccount WETH = s.getAccount WETH := by
  unfold TransactionState.getAccount
  rw [h.1]

theorem ether (h : SameWeth s t) : etherHeld t = etherHeld s := by
  unfold etherHeld TransactionState.balanceOf
  rw [h.account]

end SameWeth

/-- Each write of a frame elsewhere, but for SELFDESTRUCT, leaves WETH9 as it is. -/
theorem ordinary_sameWeth : OrdinaryStepRules TARGET_FORK (fun a b : Frame =>
    b.message = a.message ∧ (a.message.currentTarget ≠ WETH → SameWeth a.state b.state)) where
  trans hab hbc := ⟨hbc.1.trans hab.1, fun away =>
    (hab.2 away).trans (hbc.2 (by rw [hab.1]; exact away))⟩
  static h := ⟨h.message, fun _ => .of_outside h.state List.not_mem_nil⟩
  sstore _ _ _ _ h := ⟨rfl, fun away =>
    .of_outside (TransactionState.sameOutside_setStorage h) (by simpa using Ne.symm away)⟩
  tstore _ _ _ _ := ⟨rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩
  log _ same _ message _ := ⟨message, fun _ => by rw [same]; exact .refl _⟩
  incrementNonce _ _ _ h := ⟨rfl, fun away =>
    .of_outside (TransactionState.sameOutside_incrementNonce h) (by simpa using Ne.symm away)⟩
  incorporate h := ⟨message_incorporateChild _ _, fun away => by
    rw [state_incorporateChild]
    exact h.2 away⟩

/-- The opcode SELFDESTRUCT is the byte `0xff`. -/
theorem byte_of_selfdestruct {evm : Frame} (runs : RunsSelfdestruct evm) :
    byteAtOrZero evm.code evm.pc = 0xff := by
  obtain ⟨within, decoded⟩ := runs
  unfold byteAtOrZero
  rw [dite_eq_left within, ← (Op.ofByte_eq_some_iff.mp decoded).1]
  rfl

/-- A SELFDESTRUCT elsewhere that names another beneficiary leaves WETH9 as it is. -/
theorem selfdestruct_sameWeth {evm after : Frame} (away : evm.message.currentTarget ≠ WETH)
    (running : evm.running = true) (runs : RunsSelfdestruct evm)
    (h : selfdestructStep TARGET_FORK evm = .ok after) (calm : ¬ForcesEther evm) :
    SameWeth evm.state after.state := by
  obtain ⟨word, rest, paid, stack, static, -, -, ⟨refund, finished⟩ | ⟨error, rfl⟩⟩ :=
    selfdestructStep_eq_ok h
  · have other : toAddressMasked word ≠ WETH := fun same =>
      calm ⟨running, byte_of_selfdestruct runs, word, rest, stack, same⟩
    have start : SameWeth evm.state paid.state := .of_outside static.state List.not_mem_nil
    obtain ⟨run, rfl⟩ := finishSelfdestruct_steps finished
    have away' : paid.message.currentTarget ≠ WETH := by rw [static.message]; exact away
    refine start.trans ?_
    rcases selfdestructTransfer_eq_ok run.stateOk with
      ⟨-, moved, h1, ⟨-, h2⟩ | ⟨-, same⟩⟩ | ⟨-, credited, h1, h2⟩
    · exact (SameWeth.of_outside (TransactionState.sameOutside_moveEther h1)
        (by simp [Ne.symm away', Ne.symm other])).trans
          (.of_outside (TransactionState.sameOutside_setAccountBalance h2) (by simp [Ne.symm away']))
    · rw [show run.result.state = moved from same]
      exact .of_outside (TransactionState.sameOutside_moveEther h1)
        (by simp [Ne.symm away', Ne.symm other])
    · exact (SameWeth.of_outside (TransactionState.sameOutside_createEther h1)
        (by simp [Ne.symm other])).trans
          (.of_outside (TransactionState.sameOutside_setAccountBalance h2) (by simp [Ne.symm away']))
  · exact .of_outside (static.trans (staticStep_exceptionalHalt _ _)).state List.not_mem_nil

/-! ## One step -/

/-- What a step elsewhere, or a deposit of code elsewhere, does to WETH9. -/
structure Apart (s t : TransactionState) : Prop where
  /-- It keeps the code. -/
  deployed : Deployed t
  /-- It keeps the storage. -/
  store : storeOf t = storeOf s
  /-- It does not lower the balance. -/
  ether : etherHeld s ≤ etherHeld t

variable {evm : Frame}

/-- A step elsewhere that gives the next frame. -/
theorem foreign_next {after : Frame} (away : evm.message.currentTarget ≠ WETH)
    (running : evm.running = true) (deployed : Deployed evm.state)
    (h : step TARGET_FORK evm = .ok (.next after)) :
    after.message = evm.message ∧ Apart evm.state after.state ∧
      (¬ForcesEther evm → etherHeld after.state = etherHeld evm.state) := by
  have keeps := (stepRules_keepsAt (fork := TARGET_FORK) (address := WETH) (codeHyp deployed)).step h
  have credits := (stepRules_onlyCredited (fork := TARGET_FORK) WETH).step h
  have kept := keeps.2 away deployed
  refine ⟨keeps.1, ⟨kept.1, funext fun slot => congrFun kept.2 _, ?_⟩, fun calm => ?_⟩
  · exact (credits.2 away).balance
  · rcases ordinary_sameWeth.step h with ⟨runs, after', same, ran⟩ | ⟨-, ordinary⟩
    · cases same
      exact (selfdestruct_sameWeth away running runs ran calm).ether
    · exact (ordinary.2 away).ether

/-- A step elsewhere that sends a message. -/
theorem foreign_child {caller : Frame} {message : Msg} {resume : Frame → Except EvmError Frame}
    (away : evm.message.currentTarget ≠ WETH) (deployed : Deployed evm.state)
    (h : step TARGET_FORK evm = .ok (.child caller message resume)) :
    caller.message = evm.message ∧ Deployed caller.state ∧ SameWeth evm.state caller.state := by
  have keeps := (stepRules_keepsAt (fork := TARGET_FORK) (address := WETH) (codeHyp deployed)).step h
  refine ⟨keeps.1.1, (keeps.1.2 away deployed).1, ?_⟩
  rcases ordinary_sameWeth.step h with ⟨-, _, same, -⟩ | ⟨-, ordinary⟩
  · cases same
  · exact ordinary.1.2 away

/-! ## The messages to WETH9 -/

/-- A creation has no target. -/
theorem createStep_target {kind : CreateKind} {caller : Frame} {message : Msg}
    {resume : Frame → Except EvmError Frame}
    (h : createStep kind evm = .ok (.child caller message resume)) : message.target = none := by
  obtain ⟨_, h⟩ := createStepUsing_run h
  unfold launchCreateUsing at h
  dsimp only at h
  split at h
  · obtain ⟨_, -, hc⟩ := EthLib.Base.map_ok_iff.mp h; cases hc
  obtain ⟨address, -, h⟩ := EthLib.Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨_, hc⟩
  · obtain ⟨e1, -, h⟩ := EthLib.Base.bind_ok_iff.mp h
    obtain ⟨e2, -, h⟩ := EthLib.Base.bind_ok_iff.mp h
    obtain ⟨state, -, h⟩ := EthLib.Base.bind_ok_iff.mp h
    split at h
    · cases h; rfl
    · obtain ⟨_, -, hc⟩ := EthLib.Base.bind_ok_iff.mp h; cases hc
  · cases hc

/-- A call to an account whose code names no delegate runs that code there. -/
theorem callee_plain {after : Frame} {address : Address} {known : Nat} {callee : Callee}
    (h : accessDelegation evm address known = .ok (callee, after)) {code : ByteArray}
    (holds : evm.state.getCode (evm.state.getAccount address).codeHash = .ok code)
    (plain : delegateOf evm.message.txEnv address code = none) :
    callee.codeAddress = address ∧ callee.code = code := by
  unfold accessDelegation at h
  obtain ⟨read, hread, h⟩ := EthLib.Base.bind_ok_iff.mp h
  have same : read = code := by
    unfold TransactionState.getAccountCode at hread
    rw [holds] at hread
    exact (Except.ok.inj hread).symm
  subst same
  dsimp only at h
  split at h
  · rename_i delegate named
    rw [plain] at named
    cases named
  · cases h
    exact ⟨rfl, rfl⟩

/-- A call elsewhere that goes to WETH9 is an ordinary call. -/
theorem callStep_callsWeth {kind : CallKind} {caller : Frame} {message : Msg}
    {resume : Frame → Except EvmError Frame} (away : evm.message.currentTarget ≠ WETH)
    (deployed : Deployed evm.state) (plain : evm.message.txEnv.precompiles = some)
    (h : callStep kind evm = .ok (.child caller message resume))
    (here : message.currentTarget = WETH) :
    CallsWeth message ∧ message.caller = evm.message.currentTarget := by
  rw [EthLib.Execution.Evm.callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := EthLib.Base.bind_ok_iff.mp h
  have c1 := (staticStep_popCallOperands h1).1
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  have s3 := (c1.trans (staticStep_accessAddress e1 call.address)).trans
    (staticStep_recordAccountRead _ call.address)
  obtain ⟨_, -, h⟩ := EthLib.Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, halted⟩
  swap
  · cases halted
  obtain ⟨⟨callee, e4⟩, h4, h⟩ := EthLib.Base.bind_ok_iff.mp h
  have s4 : StaticStep evm e4 := s3.trans (staticStep_accessDelegation h4)
  dsimp only at h
  rcases keepReads_eq_ok h with h | ⟨e, halted⟩
  swap
  · cases halted
  obtain ⟨⟨subCall, e5⟩, h5, h⟩ := EthLib.Base.bind_ok_iff.mp h
  have s5 : StaticStep evm e5 := s4.trans (staticStep_payCall h5)
  rcases (finishCall_eq_ok h).2 with ⟨_, sent, -⟩ | ⟨-, -, sent⟩
  · cases sent
  cases sent
  dsimp only at here ⊢
  have origin : e5.message = evm.message := s5.message
  -- CALLCODE and DELEGATECALL run at the account of the frame, which is another one.
  have direct : (kind = .call ∨ kind = .staticcall) ∧ call.address = WETH := by
    rw [currentTarget_callMessage] at here
    split at here
    · exact ⟨‹_›, here⟩
    · exact absurd (by rw [← origin]; exact here) away
  obtain ⟨kinds, at_⟩ := direct
  have holds : (recordAccountRead (accessAddress e1 call.address).2 call.address).state.getCode
      ((recordAccountRead (accessAddress e1 call.address).2 call.address).state.getAccount
        call.address).codeHash = .ok CODE := by
    rw [getAccount_of_staticStep s3, s3.tracker.rest, at_, deployed.1]
    exact deployed.2
  obtain ⟨where_, code⟩ := callee_plain h4 holds (codeHyp deployed).noDelegateAt
  have value : kind ≠ .delegatecall := by rcases kinds with rfl | rfl <;> nofun
  refine ⟨⟨code, ⟨?_, here, ?_, ?_, ?_, ?_⟩⟩, ?_⟩
  · rw [target_callMessage, ite_eq_left kinds, at_]
  · rw [codeAddress_callMessage, where_, at_]
  · rw [shouldTransferValue_callMessage]
    simpa using value
  · rw [txEnv_callMessage]
    exact (congrArg (fun m : Msg => m.txEnv.precompiles) origin).trans plain
  · rw [calldata_callMessage]
    exact Nat.lt_of_le_of_lt (size_memoryReadBytes_le _ _ _) call.inputSize.isLt
  · rw [caller_callMessage, ite_eq_right value]
    exact congrArg Message.currentTarget origin

/-- A message that a frame elsewhere sends to WETH9 is an ordinary call, sent by that account. -/
theorem foreign_callsWeth {caller : Frame} {message : Msg} {resume : Frame → Except EvmError Frame}
    (away : evm.message.currentTarget ≠ WETH) (deployed : Deployed evm.state)
    (plain : evm.message.txEnv.precompiles = some)
    (h : step TARGET_FORK evm = .ok (.child caller message resume))
    (here : message.currentTarget = WETH) :
    CallsWeth message ∧ message.caller = evm.message.currentTarget := by
  rcases step_eq_ok_iff.mp h with ⟨-, sent⟩ | ⟨_, _, _, ⟨_, _, -, -, sent⟩ | ⟨_, -, runs, h'⟩⟩
  · cases sent
  · cases sent
  · rcases messageInstruction_eq_some runs with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact callStep_callsWeth away deployed plain h' here
    · -- A creation never goes to an account with code.
      have free := step_eq_child_deployable h (createStep_target h')
      rw [here, HoldsCode.not_deployable (codeHyp deployed) deployed] at free
      cases free

end Weth9Verify.Proofs.Exec
