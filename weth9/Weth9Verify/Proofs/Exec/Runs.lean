import EthLib.Execution.Proofs.State.Supply
import Weth9Verify.Proofs.Exec.Counter
import Weth9Verify.Proofs.Exec.Flow
import Weth9Verify.Proofs.Exec.Foreign

/-!
# Any run of any message (`Weth9Verify.Proofs.Exec.Runs`)

`every_message` says what any call and any creation can do to WETH9, with all nested calls. The
proof is by induction on the depth of the message, which the EVM bounds by 1,024. At each depth, a
frame of WETH9 is covered by `weth_flow`, and a frame elsewhere by the lemmas of `Foreign`.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (Address U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State
open Weth9Verify.Evm
open Weth9Verify.Code.Weth9
open Weth9Verify.Spec.Weth9
open Weth9Verify.Spec.System

/-! ## What the induction assumes -/

/-- The frame is the start of a call to WETH9. -/
def IsStart (evm : Frame) : Prop :=
  evm.message.currentTarget = WETH ∧ evm = startFrame evm.message evm.state evm.substate evm.gas

/-- What is known of each frame of a run. `E` records the calls to WETH9, and `X` that a SELFDESTRUCT
has WETH9 as its beneficiary. -/
structure Fine (users : List Address) (E : Frame → Prop) (X : Prop) (evm : Frame) : Prop where
  users : KnownUsers users evm
  code : ¬Collides CODE evm.output
  calls : IsStart evm → E evm
  forces : ForcesEther evm → X

/-- A message that is ready to run from `state`. It takes `out` wei from WETH9, which is zero unless
WETH9 sends it. -/
structure Ready (users : List Address) (msg : Msg) (state : TransactionState) (out : Nat) :
    Prop where
  deployed : Deployed state
  precompiles : msg.txEnv.precompiles = some
  /-- At WETH9 it is an ordinary call from another account. -/
  ordinary : msg.currentTarget = WETH → CallsWeth msg ∧ msg.caller ≠ WETH
  /-- It moves ether of WETH9 only if it is a payment of WETH9. -/
  sender : (out = 0 ∧ (msg.shouldTransferValue = true → msg.caller ≠ WETH)) ∨
    (msg.shouldTransferValue = true ∧ msg.caller = WETH ∧ out = msg.value.toNat)
  solvent : totalBalance users state + out ≤ etherHeld state

/-- The ether that a message brings to WETH9. -/
def arriving (msg : Msg) : Nat := if msg.currentTarget = WETH then msg.value.toNat else 0

variable {users : List Address} {E : Frame → Prop} {X : Prop}

/-- The move of the value of a message changes only the ether of WETH9. -/
theorem Ready.entered {msg : Msg} {state entry : TransactionState} {sub entrySub : Substate}
    {out : Nat} (h : Ready users msg state out)
    (entered : Entered TARGET_FORK msg state sub entry entrySub) :
    Deployed entry ∧ storeOf entry = storeOf state ∧
      etherHeld entry + out = etherHeld state + arriving msg := by
  have arrived := arrives h.deployed entered
  refine ⟨arrived.deployed, arrived.store, ?_⟩
  unfold arriving
  by_cases moves : msg.shouldTransferValue = true ∧ msg.value ≠ 0
  · rcases entered with ⟨still, -⟩ | ⟨-, moved, -⟩
    · exact absurd moves still
    have balance := TransactionState.balanceOf_moveEther moved WETH
    change etherHeld entry + _ = etherHeld state + _ at balance
    rcases h.sender with ⟨none, other⟩ | ⟨-, own, some⟩
    · rw [ite_eq_right (other moves.1)] at balance
      rw [none]
      exact balance
    · rw [ite_eq_left own] at balance
      rw [some]
      exact balance
  · obtain ⟨rfl, -⟩ := entered.of_not_transfers moves
    have none : msg.shouldTransferValue = true → msg.value.toNat = 0 := by
      intro transfers
      have : msg.value = 0 := Decidable.not_not.mp fun some => moves ⟨transfers, some⟩
      rw [this]; rfl
    have still : out = 0 := by
      rcases h.sender with ⟨zero, -⟩ | ⟨transfers, -, some⟩
      · exact zero
      · rw [some, none transfers]
    have away : (if msg.currentTarget = WETH then msg.value.toNat else 0) = 0 := by
      split
      · rename_i here
        exact none (h.ordinary here).1.2.movesValue
      · rfl
    rw [still, away]

/-! ## The messages of a frame elsewhere -/

section

variable {evm caller : Frame} {message : Msg} {resume : Frame → Except EvmError Frame}

theorem child_ready (away : evm.message.currentTarget ≠ WETH)
    (plain : evm.message.txEnv.precompiles = some) (deployed : Deployed evm.state)
    (solvent : Solvent users evm.state)
    (h : step TARGET_FORK evm = .ok (.child caller message resume)) :
    SameWeth evm.state caller.state ∧ Ready users message caller.state 0 := by
  obtain ⟨-, deployed', same⟩ := foreign_child away deployed h
  refine ⟨same, deployed', ?_, fun here => ?_, .inl ⟨rfl, fun moves => ?_⟩, ?_⟩
  · rw [(env_of_step_eq_child h).2]
    exact plain
  · obtain ⟨calls, sender⟩ := foreign_callsWeth away deployed plain h here
    exact ⟨calls, by rw [sender]; exact away⟩
  · rw [step_eq_child_caller h moves]
    exact away
  · unfold Solvent at solvent
    rw [totalBalance_eq] at solvent ⊢
    rw [same.store, same.ether]
    exact solvent

/-- The frame that goes on after a message has the state that the message left. -/
theorem resumed_state {child after : Frame}
    (h : step TARGET_FORK evm = .ok (.child caller message resume))
    (resumed : resume child = .ok after) :
    after.message = evm.message ∧ after.state = child.state := by
  have same := sameContext_of_step_eq_child h resumed
  have kept := (stepRules_messageCode.step h).1.1
  exact ⟨by rw [same.message, message_incorporateChild, kept],
    by rw [same.state, state_incorporateChild]⟩

end

/-! ## The induction on the depth -/

/-- Each message that a message at `depth` can lead to has the property. -/
def Deeper (P : Msg → Prop) (depth : Nat) : Prop :=
  ∀ message : Msg, depth < message.depth → message.depth ≤ STACK_DEPTH_LIMIT → P message

theorem depth_induction {P : Msg → Prop} (step : ∀ msg, Deeper P msg.depth → P msg) (msg : Msg) :
    P msg := by
  have all : ∀ n, ∀ msg : Msg, STACK_DEPTH_LIMIT - msg.depth = n → P msg := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro msg depth
      exact step msg fun message deeper bounded => ih _ (by omega) message rfl
  exact all _ msg rfl

/-- What a call does to WETH9. After a failure, all is as before. -/
def CallFlows (users : List Address) (E : Frame → Prop) (X : Prop) (msg : Msg) : Prop :=
  ∀ state sub meter ended out, Ran (.call msg state sub meter) ended → Ready users msg state out →
    ReachesAll (Fine users E X) (.call msg state sub meter) →
    Deployed ended.state ∧
      (out = 0 ∨ ended.error = none → Flow users E X out state ended.state)

/-- What a creation does to WETH9. It names no account whose code runs, so it selects no precompile.
Then its init code runs in a frame, and `Fine` covers the code that it deploys. -/
def CreationFlows (users : List Address) (E : Frame → Prop) (X : Prop) (msg : Msg) : Prop :=
  ∀ state sub meter ended, msg.target = none → msg.codeAddress = none →
    Ran (.create msg state sub meter) ended → Ready users msg state 0 →
    ReachesAll (Fine users E X) (.create msg state sub meter) →
    Deployed ended.state ∧ Flow users E X 0 state ended.state

/-- What a message that a frame elsewhere sends does to WETH9. -/
theorem child_flow {evm caller child : Frame} {message : Msg}
    {resume : Frame → Except EvmError Frame}
    (deeper : Deeper (fun msg => CallFlows users E X msg ∧ CreationFlows users E X msg)
      evm.message.depth)
    (h : step TARGET_FORK evm = .ok (.child caller message resume))
    (ready : Ready users message caller.state 0)
    (ran : Ran (BurnStart.child caller message) child)
    (fine : ReachesAll (Fine users E X) (BurnStart.child caller message)) :
    Deployed child.state ∧ Flow users E X 0 caller.state child.state := by
  have below := deeper message (by rw [depth_of_step_eq_child h]; exact Nat.lt_succ_self _)
    (depth_le_of_step_eq_child h)
  by_cases target : message.target = none
  · rw [BurnStart.child_eq_create target] at ran fine
    exact below.2 _ _ _ _ target (step_eq_child_codeAddress h target) ran ready fine
  · rw [BurnStart.child_eq_call target] at ran fine
    obtain ⟨deployed, flows⟩ := below.1 _ _ _ _ 0 ran ready fine
    exact ⟨deployed, flows (.inl rfl)⟩

theorem flow_static {s t : Frame} (h : StaticStep s t) (deployed : Deployed s.state) :
    Deployed t.state ∧ Flow users E X 0 s.state t.state := by
  have same : SameWeth s.state t.state := .of_outside h.state List.not_mem_nil
  exact ⟨(keepsAt_staticStep h deployed).1, .of_same same.store same.ether⟩

/-- What a frame elsewhere does to WETH9, until it ends. -/
theorem foreign_flow {start : Start} {ended : Frame} {log : BurnLog}
    (h : RunBurns TARGET_FORK Nat start ended log) : ∀ evm, start = .frame evm →
    Deeper (fun msg => CallFlows users E X msg ∧ CreationFlows users E X msg) evm.message.depth →
    evm.message.currentTarget ≠ WETH → evm.message.txEnv.precompiles = some →
    Deployed evm.state → Solvent users evm.state → ReachesAll (Fine users E X) (.frame evm) →
    Deployed ended.state ∧ Flow users E X 0 evm.state ended.state := by
  induction h with
  | stopped evm _ =>
    intro e he _ _ _ deployed _ _
    cases he
    exact ⟨deployed, .refl _⟩
  | halt | failedResume =>
    intro e he _ _ _ deployed _ _
    cases he
    exact flow_static (staticStep_exceptionalHalt _ _) deployed
  | @next evm after ended rest running h _ ih =>
    intro e he deeper away plain deployed solvent fine
    cases he
    obtain ⟨message, apart, calm⟩ := foreign_next away running deployed h
    have first : Flow users E X 0 evm.state after.state := .of_store apart.store apart.ether
      fun none => calm fun forces => none ((fine _ (.here _)).forces forces)
    obtain ⟨deployed', flows⟩ := ih after rfl (by rw [message]; exact deeper)
      (by rw [message]; exact away) (by rw [message]; exact plain) apart.deployed
      (first.solvent (by unfold Solvent at solvent; omega))
      fun r hr => fine r (.next running h hr)
    exact ⟨deployed', first.trans flows⟩
  | @child evm caller child after ended message resume _ _ running h run resumed _ _ ih =>
    intro e he deeper away plain deployed solvent fine
    cases he
    obtain ⟨same, ready⟩ := child_ready away plain deployed solvent h
    obtain ⟨deployed', second⟩ := child_flow deeper h ready ⟨_, run⟩
      fun r hr => fine r (.childRun running h hr)
    obtain ⟨message', state⟩ := resumed_state h resumed
    have first : Flow users E X 0 evm.state after.state := by
      rw [state]
      exact (Flow.of_same same.store same.ether).trans second
    obtain ⟨deployed'', flows⟩ := ih after rfl (by rw [message']; exact deeper)
      (by rw [message']; exact away) (by rw [message']; exact plain) (by rw [state]; exact deployed')
      (first.solvent (by unfold Solvent at solvent; omega))
      fun r hr => fine r (.childTail running h run resumed hr)
    exact ⟨deployed'', first.trans flows⟩
  | _ => intro _ he; cases he

/-! ## The payment of a frame of WETH9 -/

/-- A payment by WETH9 is ready to run, once the balance of its recipient is reduced. -/
theorem payment_ready {msg : Msg} {sender : TransactionState} {wad : U256} {gas : Nat}
    {receiver : Receiver} (plain : msg.txEnv.precompiles = some) (other : msg.caller ≠ WETH)
    (deployed : Deployed sender) (solvent : totalBalance users sender + wad.toNat ≤ etherHeld sender) :
    Ready users (payment msg wad gas receiver) sender wad.toNat where
  deployed := deployed
  precompiles := plain
  ordinary here := absurd here other
  sender := .inr ⟨rfl, rfl, rfl⟩
  solvent := solvent

/-- The message of a frame that the loop reaches is that of its first frame. -/
theorem message_of_reaches {bound : Nat} {runChild : MessageRunner TARGET_FORK Nat bound}
    {start evm : Frame} (path : Reaches (StepBy TARGET_FORK bound runChild) start evm) :
    evm.message = start.message := by
  refine path.invariant (R := fun evm => evm.message = start.message) (fun h same => ?_) rfl
  cases h with
  | step h =>
    cases h with
    | next _ h => exact (stepRules_messageCode.step h).1.trans same
    | halt => exact same
  | child _ h _ _ resumed => exact (resumed_state h resumed).1.trans same
  | childHalt => exact same

/-- What a call to WETH9 does, from the state in which its value has arrived. -/
theorem weth_frame_flow (apart : SlotsApart users) {msg : Msg} {entry : TransactionState}
    {sub : Substate} {meter : Nat} {last : Frame} {log : BurnLog}
    (deeper : Deeper (fun msg => CallFlows users E X msg ∧ CreationFlows users E X msg) msg.depth)
    (calls : CallsWeth msg) (other : msg.caller ≠ WETH) (deployed : Deployed entry)
    (solvent : totalBalance users entry + msg.value.toNat ≤ etherHeld entry)
    (run : RunBurns TARGET_FORK Nat (.frame (startFrame msg entry sub meter)) last log)
    (fine : ReachesAll (Fine users E X) (.frame (startFrame msg entry sub meter)))
    (ok : last.error = none) :
    Deployed last.state ∧ Flow users E X msg.value.toNat entry last.state := by
  have here := fine _ (.here _)
  refine weth_flow (runChild := certRunner meter) (within := Nat.le_refl _) calls apart
    (here.users calls.2.currentTarget) deployed solvent (here.calls ⟨calls.2.currentTarget, rfl⟩) ?_
    (run_of_cert run _ rfl _) ok
  intro sender wad gas receiver paid ⟨evm, resume, fits, within, path, running, sent, ran⟩ deployed'
    solvent' succeeded
  have below := (deeper (payment msg wad gas receiver) (Nat.lt_succ_self _)
    (depth_le_of_step_eq_child sent)).1
  have target : (payment msg wad gas receiver).target ≠ none := by simp [payment]
  have ran := ran_of_certRunner ran
  have reached : ∀ r, Hits (BurnStart.child sender (payment msg wad gas receiver)) r →
      Fine users E X r := fun r hr =>
    fine r ((hits_of_reaches path running).trans (.childRun running sent hr))
  rw [BurnStart.child_eq_call target] at ran reached
  obtain ⟨deployed'', flows⟩ := below _ _ _ _ _ ran
    (payment_ready calls.2.precompiles other deployed' solvent') reached
  exact ⟨deployed'', flows (.inr succeeded)⟩

/-! ## Calls and creations -/

/-- What the code of a message, or its precompile, does from the state in which its value has
arrived. -/
theorem body_flow (apart : SlotsApart users) {msg : Msg} {entry : TransactionState}
    {sub : Substate} {meter : Nat} {last : Frame} {log : BurnLog}
    (deeper : Deeper (fun msg => CallFlows users E X msg ∧ CreationFlows users E X msg) msg.depth)
    (plain : msg.txEnv.precompiles = some)
    (ordinary : msg.currentTarget = WETH → CallsWeth msg ∧ msg.caller ≠ WETH)
    (deployed : Deployed entry) (solvent : totalBalance users entry + arriving msg ≤ etherHeld entry)
    (run : RunBurns TARGET_FORK Nat (.body (startFrame msg entry sub meter)) last log)
    (fine : ReachesAll (Fine users E X) (.body (startFrame msg entry sub meter)))
    (ok : last.error = none) :
    Deployed last.state ∧ Flow users E X (arriving msg) entry last.state := by
  -- A precompile runs only away from WETH9, and only reads.
  have quiet : ∀ {address}, precompileAddress TARGET_FORK msg = some address → arriving msg = 0 := by
    intro address selected
    unfold arriving
    split
    · rename_i here
      rw [noPrecompile (ordinary here).1.2] at selected
      cases selected
    · rfl
  cases run with
  | bodyFrame selected run =>
    have fine' : ReachesAll (Fine users E X) (.frame (startFrame msg entry sub meter)) :=
      fun r hr => fine r (.body selected hr)
    unfold arriving at solvent ⊢
    by_cases here : msg.currentTarget = WETH
    · rw [ite_eq_left here] at solvent ⊢
      exact weth_frame_flow apart deeper (ordinary here).1 (ordinary here).2 deployed solvent run
        fine' ok
    · rw [ite_eq_right here] at solvent ⊢
      exact foreign_flow run _ rfl deeper here plain deployed solvent fine'
  | skipPrecompile _ address selected _ =>
    rw [quiet selected]
    exact ⟨deployed, .refl _⟩
  | precompile selected _ h =>
    rw [quiet selected]
    exact flow_static (staticStep_runPrecompile h) deployed

theorem call_flow (apart : SlotsApart users) (msg : Msg)
    (deeper : Deeper (fun msg => CallFlows users E X msg ∧ CreationFlows users E X msg)
      msg.depth) : CallFlows users E X msg := by
  intro state sub meter ended out ⟨log, run⟩ ready fine
  cases run with
  | @call _ _ entry _ entrySub _ last log entered run block =>
    obtain ⟨deployed, store, ether⟩ := ready.entered entered
    rcases rollbackOnError_cases state last with ⟨failed, eq⟩ | ⟨ok, eq⟩ <;> rw [eq]
    · -- A failed call gives back the state before it.
      have same : SameWeth state (last.state.restoreTxState state) :=
        .of_outside (TransactionState.sameOutside_restoreTxState block) List.not_mem_nil
      refine ⟨(keepsAt_restoreTxState block ready.deployed).1, fun why => ?_⟩
      rcases why with rfl | ok
      · exact .of_same same.store same.ether
      · rw [show last.error = none from ok] at failed
        cases failed
    · have solvent := ready.solvent
      obtain ⟨deployed', flows⟩ := body_flow apart deeper ready.precompiles ready.ordinary deployed
        (by rw [totalBalance_eq] at solvent ⊢; rw [store]; omega) run
        (fun r hr => fine r (.call entered hr)) ok
      exact ⟨deployed', fun _ => flows.shift store (by omega)⟩

/-- A call ends with its message, on the block state from which it started. -/
theorem call_kept {msg : Msg} {state : TransactionState} {sub : Substate} {meter : Nat}
    {ended : Frame} (ran : Ran (.call msg state sub meter) ended) :
    ended.message = msg ∧ ended.state.blockState = state.blockState := by
  obtain ⟨log, run⟩ := ran
  -- The frame of the message keeps it in every step.
  have kept : ∀ {start : Start} {ended : Frame} {log}, RunBurns TARGET_FORK Nat start ended log →
      ∀ evm, start = .frame evm → ended.message = evm.message := by
    intro start ended log run
    induction run with
    | stopped | halt | failedResume => intro _ he; cases he; rfl
    | next running h _ ih =>
      intro _ he; cases he
      exact (ih _ rfl).trans (stepRules_messageCode.step h).1
    | child running h _ resumed _ _ ih =>
      intro _ he; cases he
      exact (ih _ rfl).trans (resumed_state h resumed).1
    | _ => intro _ he; cases he
  cases run with
  | @call _ _ _ _ _ _ last _ _ run block =>
    refine ⟨(message_rollbackOnError state last).trans ?_,
      (blockState_rollbackOnError state last).trans block⟩
    cases run with
    | bodyFrame _ run => exact kept run _ rfl
    | skipPrecompile => rfl
    | precompile _ _ h => exact (staticStep_runPrecompile h).message

/-- A creation is ready once its account is prepared. -/
theorem Ready.prepared {msg : Msg} {state prepared : TransactionState}
    (ready : Ready users msg state 0) (target : msg.target = none)
    (preparation : prepareCreation TARGET_FORK state msg.currentTarget = .ok prepared) :
    SameWeth state prepared ∧ Ready users msg prepared 0 := by
  have away : msg.currentTarget ≠ WETH := by
    intro here
    rw [(ready.ordinary here).1.2.target] at target
    cases target
  have same : SameWeth state prepared :=
    .of_outside (sameOutside_prepareCreation preparation) (by simpa using Ne.symm away)
  exact ⟨same,
    { ready with
      deployed := (keepsAt_prepareCreation (codeHyp ready.deployed) preparation (Ne.symm away)
        ready.deployed).1
      solvent := by
        have := ready.solvent
        rw [totalBalance_eq] at this ⊢
        rw [same.store, same.ether]
        exact this }⟩

theorem creation_flow {msg : Msg} (calls : CallFlows users E X msg) : CreationFlows users E X msg := by
  intro state sub meter ended target named ⟨log, run⟩ ready fine
  have away : msg.currentTarget ≠ WETH := by
    intro here
    rw [(ready.ordinary here).1.2.target] at target
    cases target
  -- A creation that fails gives back the state before it.
  have back : ∀ {evm : Frame}, evm.state.blockState = state.blockState →
      ended.state = evm.state.restoreTxState state →
      Deployed ended.state ∧ Flow users E X 0 state ended.state := by
    intro evm block eq
    rw [eq]
    have same : SameWeth state (evm.state.restoreTxState state) :=
      .of_outside (TransactionState.sameOutside_restoreTxState block) List.not_mem_nil
    exact ⟨(keepsAt_restoreTxState block ready.deployed).1, .of_same same.store same.ether⟩
  -- The parts of a creation: the account is prepared, the init code runs, and its output is stored.
  obtain ⟨prepared, evm, log, preparation, run, deposit⟩ : ∃ prepared evm log,
      prepareCreation TARGET_FORK state msg.currentTarget = .ok prepared ∧
      RunBurns TARGET_FORK Nat (.call msg prepared sub meter) evm log ∧
      depositCode TARGET_FORK state evm = .ok ended := by
    cases run with
    | createRollback preparation run deposit => exact ⟨_, _, _, preparation, run, deposit⟩
    | createKeep preparation run deposit => exact ⟨_, _, _, preparation, run, deposit⟩
  obtain ⟨message, block⟩ := call_kept ⟨_, run⟩
  rcases depositCode_cases_error deposit with ⟨rolled, -⟩ | ⟨ok, -, -, kept⟩
  · exact back (block.trans (blockState_prepareCreation preparation)) rolled
  obtain ⟨same, ready'⟩ := ready.prepared target preparation
  obtain ⟨deployed, flows⟩ := calls _ _ _ _ 0 ⟨_, run⟩ ready'
    fun r hr => fine r (.create preparation hr)
  have first := (Flow.of_same (users := users) (E := E) (X := X) same.store same.ether).trans
    (flows (.inl rfl))
  rcases kept with eq | coded
  · rw [eq]
    exact ⟨deployed, first⟩
  · -- The deposit writes code at another account, and that code has another hash.
    rw [message] at coded
    have same' : SameWeth evm.state ended.state :=
      .of_outside (TransactionState.sameOutside_setCode coded) (by simpa using Ne.symm away)
    have selected : precompileAddress TARGET_FORK msg = none := by simp [precompileAddress, named]
    exact ⟨(keepsAt_setCode (codeHyp deployed) coded (Ne.symm away)
      (fine _ (.create preparation (run.reaches_of_call selected ok))).code deployed).1,
      first.trans (.of_same same'.store same'.ether)⟩

/-- What any call and any creation does to WETH9, with all its nested calls. -/
theorem every_message (apart : SlotsApart users) (msg : Msg) :
    CallFlows users E X msg ∧ CreationFlows users E X msg :=
  depth_induction (P := fun msg => CallFlows users E X msg ∧ CreationFlows users E X msg)
    (fun msg deeper =>
      have calls := call_flow apart msg deeper
      ⟨calls, creation_flow calls⟩) msg

end Weth9Verify.Proofs.Exec
