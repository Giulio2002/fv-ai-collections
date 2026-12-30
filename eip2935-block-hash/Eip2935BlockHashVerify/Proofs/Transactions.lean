import Eip2935BlockHashVerify.Proofs.System
import EthLib.Execution.Proofs.Transactions.RefundStack

/-!
# The contract in the middle of a transaction

The locked obligations about histories assume `ReadInBlock`: a read starts from a state that shows
the contract as the history left it. This file proves that premise for every call that a transaction
makes to the contract, at any call depth, reverted or not.

The proof follows EthLib's relation `RunReaches`, which holds every frame of a transaction, through
the invariant `FrameOk`. Frames at other accounts cannot change the contract. A frame at the contract
sends no message, and stops in a state that reads as the one it started from.
-/

set_option autoImplicit false

namespace Eip2935BlockHashVerify.Proofs.Transactions
open EthLib.Base (Fork U256 Address Bytes32 Hash32 bind_ok_iff map_ok_iff)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Transactions

variable {fork : Fork} {Meter : Type} [GasMeter Meter]


/-- A certified run keeps the block state. -/
theorem blockState_of_runBurns {start : BurnStart fork Meter} {ended : Evm fork Meter} {log : BurnLog}
    (h : RunBurns fork Meter start ended log) :
    ended.state.blockState = start.state.blockState := by
  let T := stepRules_blockState (fork := fork) (Meter := Meter)
  induction h with
  | stopped | skipPrecompile => rfl
  | halt | failedResume => exact T.static (staticStep_exceptionalHalt _ _)
  | precompile _ _ hrun => exact T.static (staticStep_runPrecompile hrun)
  | next _ hstep _ ih => exact ih.trans (T.step hstep)
  | child _ hstep _ resumed _ ihRun ihTail =>
    have hc := (T.step hstep).1
    have same := sameContext_of_step_eq_child hstep resumed
    rw [BurnStart.state_child] at ihRun
    simp only [BurnStart.state] at ihTail ⊢
    rw [ihTail, same.state, state_incorporateChild, ihRun]
    exact hc
  | bodyFrame _ _ ih => exact ih
  | call _ _ same _ => exact (blockState_rollbackOnError _ _).trans same
  | createRollback _ _ deposit _ same _ => exact (blockState_depositCode deposit).trans same
  | createKeep preparation _ deposit _ ih =>
    exact (blockState_depositCode deposit).trans (ih.trans (blockState_prepareCreation preparation))

/-- A result of a step whose message, if it sends one to an account, has less than `2 ^ 256` bytes of
calldata. -/
def SmallCalldata : StepResult fork Meter → Prop
  | .next _ => True
  | .child _ message _ => message.target ≠ none → message.calldata.size < 2 ^ 256

theorem smallCalldata_callStep {kind : CallKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : callStep kind evm = .ok result) : SmallCalldata result := by
  rw [EthLib.Execution.Evm.callStep_eq] at h
  obtain ⟨⟨call, e1⟩, -, h⟩ := bind_ok_iff.mp h
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  swap
  · trivial
  obtain ⟨⟨callee, e4⟩, -, h⟩ := bind_ok_iff.mp h
  dsimp only at h
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  swap
  · trivial
  obtain ⟨⟨subCall, e5⟩, -, h⟩ := bind_ok_iff.mp h
  rcases (finishCall_eq_ok h).2 with ⟨_, rfl, -⟩ | ⟨-, -, rfl⟩
  · trivial
  · intro _
    rw [calldata_callMessage]
    exact (size_memoryReadBytes_le _ _ _).trans_lt call.inputSize.isLt

theorem smallCalldata_createStep {kind : CreateKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : createStep kind evm = .ok result) :
    SmallCalldata result := by
  obtain ⟨run, h⟩ := createStepUsing_run h
  unfold launchCreateUsing at h
  dsimp only at h
  split at h
  · obtain ⟨after, -, rfl⟩ := map_ok_iff.mp h
    trivial
  obtain ⟨address, -, h⟩ := bind_ok_iff.mp h
  rcases keepReads_eq_ok h with hr | ⟨e, rfl⟩
  swap
  · trivial
  obtain ⟨e1, -, hr⟩ := bind_ok_iff.mp hr
  obtain ⟨e2, -, hr⟩ := bind_ok_iff.mp hr
  obtain ⟨state, -, hr⟩ := bind_ok_iff.mp hr
  split at hr
  · cases hr
    exact fun call => absurd rfl call
  · obtain ⟨e3, -, hr⟩ := bind_ok_iff.mp hr
    cases hr
    trivial

/-- A call that a step sends has less than `2 ^ 256` bytes of calldata, as its size is a word. -/
theorem calldata_of_step_eq_child {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) (call : message.target ≠ none) :
    message.calldata.size < 2 ^ 256 := by
  have small : SmallCalldata (StepResult.child caller message resume) := by
    rcases step_eq_ok_iff.mp h with ⟨-, he⟩ | ⟨_, _, _, ⟨_, _, -, -, he⟩ | ⟨_, -, hrun, h⟩⟩
    · cases he
    · cases he
    · rcases messageInstruction_eq_some hrun with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact smallCalldata_callStep h
      · exact smallCalldata_createStep h
  exact small call


/-! ## The frames of a transaction -/

section
open Eip2935BlockHashVerify.Evm
open Eip2935BlockHashVerify.Code.Eip2935BlockHash
open Eip2935BlockHashVerify.Spec.Eip2935BlockHash hiding Ends
open Eip2935BlockHashVerify.Spec.System
open Eip2935BlockHashVerify.Proofs.Eip2935BlockHash Eip2935BlockHashVerify.Proofs.System
open EthLib.Execution.Blocks.HistoryStorage (NoSystemWrite)

variable {env : BlockEnvironment TARGET_FORK} {Inv : (Bytes32 → U256) → Prop}

/-- What is assumed of each frame. Its output is no collision with the pinned code. If it is a call to
the contract by `SYSTEM_ADDRESS`, it is static, so it cannot write. -/
def Fair (frame : Evm TARGET_FORK Nat) : Prop :=
  ¬Collides CODE frame.output ∧ NoSystemWrite frame

/-- The contract is deployed in `state`, and its storage meets `Inv`. -/
abbrev Good (Inv : (Bytes32 → U256) → Prop) (state : TransactionState) : Prop :=
  GoodAt DEPLOYED_ADDRESS CODE Inv state

/-- States that read alike show the contract alike. -/
theorem good_of_readsAs {s s' : TransactionState} (h : TransactionState.ReadsAs s s') :
    Good Inv s ↔ Good Inv s' := by
  have hacc : s.getAccount DEPLOYED_ADDRESS = s'.getAccount DEPLOYED_ADDRESS := by
    unfold TransactionState.getAccount; rw [(h.1 DEPLOYED_ADDRESS (by simp)).1]
  have hstore : s.getStorage DEPLOYED_ADDRESS = s'.getStorage DEPLOYED_ADDRESS :=
    funext (h.1 DEPLOYED_ADDRESS (by simp)).2.1
  constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩
  · exact ⟨⟨hacc ▸ h1, (h.2 _).symm.trans h2⟩, hstore ▸ h3⟩
  · exact ⟨⟨hacc ▸ h1, (h.2 _).trans h2⟩, hstore ▸ h3⟩

/-- The message runs in the block `env`. At the contract it is a call that runs the pinned code. -/
def MessageOk (env : BlockEnvironment TARGET_FORK) (message : Message TARGET_FORK) : Prop :=
  message.blockEnv = env ∧ (message.currentTarget = DEPLOYED_ADDRESS →
    message.code = CODE ∧ message.calldata.size < 2 ^ 256)

/-- What holds of each frame that a transaction reaches.

At another account, the state shows the contract unchanged. At the contract, the frame goes on to a
stop without a message, in a state that shows the contract unchanged. -/
def FrameOk (env : BlockEnvironment TARGET_FORK) (Inv : (Bytes32 → U256) → Prop)
    (frame : Evm TARGET_FORK Nat) : Prop :=
  MessageOk env frame.message ∧
    (frame.message.currentTarget ≠ DEPLOYED_ADDRESS ∧ Good Inv frame.state ∨
      frame.message.currentTarget = DEPLOYED_ADDRESS ∧
        ∃ stopped, Reaches (Step TARGET_FORK) frame stopped ∧ stopped.running = false ∧
          Good Inv stopped.state)

/-- The same for the start of a run. -/
def StartOk (env : BlockEnvironment TARGET_FORK) (Inv : (Bytes32 → U256) → Prop) :
    BurnStart TARGET_FORK Nat → Prop
  | .frame frame => FrameOk env Inv frame
  | .body frame => ∃ message entry substate meter,
      frame = startFrame message entry substate meter ∧ MessageOk env message ∧ Good Inv entry
  | .call message state _ _ => MessageOk env message ∧ Good Inv state
  | .create message state _ _ => message.blockEnv = env ∧
      message.currentTarget ≠ DEPLOYED_ADDRESS ∧ message.codeAddress = none ∧ Good Inv state

/-- A frame that starts from a state that shows the contract. -/
theorem frameOk_startFrame (hnum : env.number < 2 ^ 256) {message : Message TARGET_FORK}
    {entry : TransactionState} {substate : Substate} {meter : Nat} (ok : MessageOk env message)
    (good : Good Inv entry) (fair : Fair (startFrame message entry substate meter)) :
    FrameOk env Inv (startFrame message entry substate meter) := by
  refine ⟨ok, ?_⟩
  by_cases hat : message.currentTarget = DEPLOYED_ADDRESS
  · obtain ⟨stopped, reach, halted, only⟩ := read_only_unless_write (state := entry)
      (sub := substate) (gas := meter) (ok.2 hat).1 (by rw [ok.1]; exact hnum) (fair.2 hat) _ rfl
    exact .inr ⟨hat, stopped, reach, halted, (good_of_readsAs only.1).2 good⟩
  · exact .inl ⟨hat, good⟩

/-- A step that sends no message keeps `FrameOk`. -/
theorem frameOk_next {frame after : Evm TARGET_FORK Nat} (ok : FrameOk env Inv frame)
    (running : frame.running = true) (hstep : step TARGET_FORK frame = .ok (.next after)) :
    FrameOk env Inv after := by
  have k := (stepRules_keepsAt (fork := TARGET_FORK) (Meter := Nat) (address := DEPLOYED_ADDRESS)
    codeHyp).step hstep
  obtain ⟨hm, ⟨hne, good⟩ | ⟨hat, stopped, reach, halted, good⟩⟩ := ok
  · exact ⟨k.1 ▸ hm, .inl ⟨by rw [k.1]; exact hne, good.of_keepsAt (k.2 hne)⟩⟩
  · refine ⟨k.1 ▸ hm, .inr ⟨by rw [k.1]; exact hat, stopped, ?_, halted, good⟩⟩
    cases reach with
    | refl => rw [running] at halted; cases halted
    | step first rest => rwa [Step.deterministic (Step.next running hstep) first]

/-- A frame that sends a message is not at the contract, which sends none. -/
theorem elsewhere_of_child {frame caller : Evm TARGET_FORK Nat} {message : Message TARGET_FORK}
    {resume : Evm TARGET_FORK Nat → Except EvmError (Evm TARGET_FORK Nat)}
    (ok : FrameOk env Inv frame) (running : frame.running = true)
    (hstep : step TARGET_FORK frame = .ok (.child caller message resume)) :
    frame.message.currentTarget ≠ DEPLOYED_ADDRESS ∧ Good Inv frame.state := by
  rcases ok.2 with h | ⟨-, stopped, reach, halted, -⟩
  · exact h
  · cases reach with
    | refl => rw [running] at halted; cases halted
    | step first _ =>
      cases first with
      | next _ h => rw [hstep] at h; cases h
      | halt _ h _ => rw [hstep] at h; cases h

/-- An exceptional halt keeps the contract. -/
theorem good_of_halt {frame : Evm TARGET_FORK Nat} {error : EvmError} (ok : FrameOk env Inv frame)
    (running : frame.running = true) (hstep : step TARGET_FORK frame = .error error)
    (notAborts : error.aborts = false) : Good Inv (exceptionalHalt frame error).state := by
  rcases ok.2 with ⟨-, good⟩ | ⟨-, stopped, reach, halted, good⟩
  · exact good.of_keepsAt (keepsAt_staticStep (staticStep_exceptionalHalt frame error))
  · cases reach with
    | refl => rw [running] at halted; cases halted
    | step first rest =>
      rw [← Step.deterministic (Step.halt running hstep notAborts) first] at rest
      rwa [← rest.eq_of_stopped Step.running rfl]

/-- A message that a frame sends starts well. -/
theorem startOk_child {frame caller : Evm TARGET_FORK Nat} {message : Message TARGET_FORK}
    {resume : Evm TARGET_FORK Nat → Except EvmError (Evm TARGET_FORK Nat)}
    (ok : FrameOk env Inv frame) (running : frame.running = true)
    (hstep : step TARGET_FORK frame = .ok (.child caller message resume)) :
    StartOk env Inv (BurnStart.child caller message) := by
  obtain ⟨hne, good⟩ := elsewhere_of_child ok running hstep
  have k := ((stepRules_keepsAt (fork := TARGET_FORK) (Meter := Nat) (address := DEPLOYED_ADDRESS)
    codeHyp).step hstep).1
  have good' : Good Inv caller.state := good.of_keepsAt (k.2 hne)
  have henv : message.blockEnv = env := (env_of_step_eq_child hstep).1.trans ok.1.1
  unfold BurnStart.child
  split
  · rename_i target htarget
    refine ⟨⟨henv, fun hat => ⟨?_, calldata_of_step_eq_child hstep (by simp [htarget])⟩⟩, good'⟩
    refine step_eq_child_callsCode hstep (by simp [htarget]) (by rw [hat]; exact Ne.symm hne)
      CODE ?_ codeHyp.noDelegateAt
    rw [hat, good.1.1]
    exact good.1.2
  · rename_i htarget
    refine ⟨henv, fun hat => ?_, step_eq_child_codeAddress hstep htarget, good'⟩
    have hd := step_eq_child_deployable hstep htarget
    rw [hat, good.1.not_deployable codeHyp] at hd
    cases hd

/-- A frame resumes well after a message that kept the contract. -/
theorem frameOk_resumed {frame caller child after : Evm TARGET_FORK Nat}
    {message : Message TARGET_FORK}
    {resume : Evm TARGET_FORK Nat → Except EvmError (Evm TARGET_FORK Nat)}
    (ok : FrameOk env Inv frame) (running : frame.running = true)
    (hstep : step TARGET_FORK frame = .ok (.child caller message resume))
    (resumed : resume child = .ok after) (good : Good Inv child.state) : FrameOk env Inv after := by
  obtain ⟨hne, -⟩ := elsewhere_of_child ok running hstep
  have k := ((stepRules_keepsAt (fork := TARGET_FORK) (Meter := Nat) (address := DEPLOYED_ADDRESS)
    codeHyp).step hstep).1
  have same := sameContext_of_step_eq_child hstep resumed
  have hm : after.message = frame.message := by rw [same.message, message_incorporateChild, k.1]
  exact ⟨hm ▸ ok.1, .inl ⟨by rw [hm]; exact hne, by rw [same.state, state_incorporateChild]; exact good⟩⟩

/-- A certified run in a transaction ends in a state that shows the contract unchanged. -/
theorem good_of_runBurns (hnum : env.number < 2 ^ 256) {start : BurnStart TARGET_FORK Nat}
    {ended : Evm TARGET_FORK Nat} {log : BurnLog} (run : RunBurns TARGET_FORK Nat start ended log)
    (fair : ReachesAll Fair start) (ok : StartOk env Inv start) : Good Inv ended.state := by
  induction run with
  | stopped frame halted =>
    rcases ok.2 with ⟨-, good⟩ | ⟨-, stopped, reach, -, good⟩
    · exact good
    · rwa [reach.eq_of_stopped Step.running halted] at good
  | halt running hstep notAborts => exact good_of_halt ok running hstep notAborts
  | next running hstep _ ih =>
    exact ih (fun r hr => fair r (.next running hstep hr)) (frameOk_next ok running hstep)
  | child running hstep run resumed _ ihRun ihTail =>
    have good := ihRun (fun r hr => fair r (.childRun running hstep hr))
      (startOk_child ok running hstep)
    exact ihTail (fun r hr => fair r (.childTail running hstep run resumed hr))
      (frameOk_resumed ok running hstep resumed good)
  | failedResume running hstep _ _ _ _ =>
    exact (elsewhere_of_child ok running hstep).2.of_keepsAt
      (keepsAt_staticStep (staticStep_exceptionalHalt _ _))
  | bodyFrame selected _ ih =>
    obtain ⟨message, entry, substate, meter, rfl, hm, good⟩ := ok
    exact ih (fun r hr => fair r (.body selected hr))
      (frameOk_startFrame hnum hm good (fair _ (.body selected (.here _))))
  | skipPrecompile =>
    obtain ⟨message, entry, substate, meter, rfl, hm, good⟩ := ok
    exact good
  | precompile _ _ hrun =>
    obtain ⟨message, entry, substate, meter, rfl, hm, good⟩ := ok
    exact good.of_keepsAt (keepsAt_staticStep (staticStep_runPrecompile hrun))
  | @call message state entry substate entrySubstate meter ended log entered _ same ih =>
    obtain ⟨hm, good⟩ := ok
    have hended := ih (fun r hr => fair r (.call entered hr))
      ⟨_, _, _, _, rfl, hm, good.of_keepsAt (keepsAt_entered codeHyp entered)⟩
    rcases rollbackOnError_cases state ended with ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hr]
    · exact good.of_keepsAt (keepsAt_restoreTxState same)
    · exact hended
  | createRollback _ _ _ rolled same _ =>
    obtain ⟨-, -, -, good⟩ := ok
    rw [rolled]
    exact good.of_keepsAt (keepsAt_restoreTxState same)
  | @createKeep message state prepared substate meter evm after log preparation run deposit _ ih =>
    obtain ⟨henv, hne, hcode, good⟩ := ok
    have runFair : ReachesAll Fair (.call message prepared substate meter) :=
      fun r hr => fair r (.create preparation hr)
    exact goodAt_depositCode codeHyp run run.message_eq
      ((blockState_of_runBurns run).trans (blockState_prepareCreation preparation))
      (fun r hr => (runFair r hr).1) hcode hne good
      (ih runFair ⟨⟨henv, fun hat => absurd hat hne⟩,
        good.of_keepsAt (keepsAt_prepareCreation codeHyp preparation (Ne.symm hne))⟩) deposit

/-- Every frame that a transaction reaches is as `FrameOk` says. -/
theorem frameOk_of_runReaches (hnum : env.number < 2 ^ 256) {start : BurnStart TARGET_FORK Nat}
    {reached : Evm TARGET_FORK Nat} (run : RunReaches TARGET_FORK Nat start reached)
    (fair : ReachesAll Fair start) (ok : StartOk env Inv start) : FrameOk env Inv reached := by
  induction run with
  | here => exact ok
  | next running hstep _ ih =>
    exact ih (fun r hr => fair r (.next running hstep hr)) (frameOk_next ok running hstep)
  | childRun running hstep _ ih =>
    exact ih (fun r hr => fair r (.childRun running hstep hr)) (startOk_child ok running hstep)
  | childTail running hstep run resumed _ ih =>
    refine ih (fun r hr => fair r (.childTail running hstep run resumed hr))
      (frameOk_resumed ok running hstep resumed ?_)
    exact good_of_runBurns hnum run (fun r hr => fair r (.childRun running hstep hr))
      (startOk_child ok running hstep)
  | body selected _ ih =>
    obtain ⟨message, entry, substate, meter, rfl, hm, good⟩ := ok
    exact ih (fun r hr => fair r (.body selected hr))
      (frameOk_startFrame hnum hm good (fair _ (.body selected (.here _))))
  | call entered _ ih =>
    exact ih (fun r hr => fair r (.call entered hr))
      ⟨_, _, _, _, rfl, ok.1, ok.2.of_keepsAt (keepsAt_entered codeHyp entered)⟩
  | create preparation _ ih =>
    obtain ⟨henv, hne, -, good⟩ := ok
    exact ih (fun r hr => fair r (.create preparation hr)) ⟨⟨henv, fun hat => absurd hat hne⟩,
      good.of_keepsAt (keepsAt_prepareCreation codeHyp preparation (Ne.symm hne))⟩

/-- The first frame of a message runs in the block of the message, on its calldata. -/
theorem firstFrame_block_calldata {chainId : Nat} {message : Message TARGET_FORK}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame TARGET_FORK Nat}
    (h : prepareFirstFrame (Meter := Nat) chainId message state substate auths paid = .ok first) :
    first.message.blockEnv = message.blockEnv ∧ first.message.calldata = message.calldata := by
  cases htarget : message.target with
  | none =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_create_steps htarget h
    exact ⟨rfl, rfl⟩
  | some target =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps htarget h
    exact run.result_of (P := fun first => first.message.blockEnv = message.blockEnv ∧
      first.message.calldata = message.calldata) (fun _ => ⟨rfl, rfl⟩) fun _ _ _ => ⟨rfl, rfl⟩

/-- The run of a transaction starts well. -/
theorem startOk_firstFrame {chainId : Nat} {message : Message TARGET_FORK}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame TARGET_FORK Nat}
    (h : prepareFirstFrame (Meter := Nat) chainId message state substate auths paid = .ok first)
    (recipient : ∀ target, message.target = some target → target = message.currentTarget)
    (creates : message.target = none → message.codeAddress = none)
    (delegations : ∀ auth ∈ auths, ¬Collides CODE (delegationCode auth))
    (henv : message.blockEnv = env) (hdata : message.calldata.size < 2 ^ 256)
    (good : Good Inv state) : StartOk env Inv first.start := by
  obtain ⟨keeps, runs, hcodeAddress⟩ := prepareFirstFrame_keepsAt codeHyp recipient delegations h
  obtain ⟨hblock, hcalldata⟩ := firstFrame_block_calldata h
  have htarget := (substate_prepareFirstFrame h).2.2.1
  have good' := good.of_keepsAt keeps
  unfold FirstFrame.start
  split
  · exact ⟨⟨hblock.trans henv, fun hat => ⟨(runs good.1 hat).1, by rw [hcalldata]; exact hdata⟩⟩,
      good'⟩
  · rename_i hnone
    exact ⟨hblock.trans henv, fun hat => (runs good.1 hat).2 hnone,
      (hcodeAddress (htarget ▸ hnone)).trans (creates (htarget ▸ hnone)), good'⟩

/-- The storage that the block left to the contract. -/
def AsIn (block : BlockState) (read : Bytes32 → U256) : Prop :=
  ∀ slot : U256, read (U256.toBeBytes slot) = contractStorage (.ofBlock block) slot

variable {block : BlockState} {included : Included} {tx : Transaction} {out : TransactionOutput}

/-- Each frame that a transaction reaches, at any call depth, is as `FrameOk` says. -/
theorem frameOk_of_transaction (hnum : env.number < 2 ^ 256) (hdata : tx.data.size < 2 ^ 256)
    (deployed : SystemDeployed (.ofBlock block))
    (only : TransactionAll Nat NoSystemWrite env block included tx out)
    (apart : TransactionApart CODE env block included tx out) :
    TransactionAll Nat (FrameOk env (AsIn block)) env block included tx out := by
  intro target bought message output settled run first hfirst reached hreached
  obtain ⟨delegations, noCollision⟩ := apart.1 (by decide)
  obtain ⟨htarget, hbought, hmessage, -⟩ := id run
  have hparts : message.blockEnv = env ∧ message.calldata.size < 2 ^ 256 := by
    cases transactionMessage_eq.symm.trans hmessage
    refine ⟨rfl, ?_⟩
    dsimp only
    split
    · exact hdata
    · exact (by decide : ByteArray.empty.size < 2 ^ 256)
  refine frameOk_of_runReaches hnum hreached
    (fun r hr => ⟨noCollision run first hfirst r hr, only run first hfirst r hr⟩)
    (startOk_firstFrame hfirst
      (recipient_of_transactionMessage (message := message) htarget hmessage)
      (codeAddress_transactionMessage (message := message) hmessage) delegations hparts.1 hparts.2 ?_)
  exact GoodAt.of_keepsAt ⟨deployed, fun _ => rfl⟩ (keepsAt_buyGas codeHyp hbought)

/-- During a transaction, every frame at another account sees the contract as the block left it. -/
theorem others_see_contract (hnum : env.number < 2 ^ 256) (hdata : tx.data.size < 2 ^ 256)
    (deployed : SystemDeployed (.ofBlock block))
    (only : TransactionAll Nat NoSystemWrite env block included tx out)
    (apart : TransactionApart CODE env block included tx out) :
    TransactionAll Nat (fun frame => frame.message.currentTarget ≠ DEPLOYED_ADDRESS →
      ShowsContractOf block frame.state) env block included tx out := by
  intro _ _ _ _ _ run first hfirst frame hreached hne
  rcases (frameOk_of_transaction hnum hdata deployed only apart run first hfirst frame hreached).2
    with ⟨-, good⟩ | ⟨hat, -⟩
  · exact good
  · exact absurd hat hne

/-- Every call to the contract in a transaction, at any depth, runs the pinned code from a state that
shows the contract as the block left it. -/
theorem calls_see_contract (hnum : env.number < 2 ^ 256) (hdata : tx.data.size < 2 ^ 256)
    (deployed : SystemDeployed (.ofBlock block))
    (only : TransactionAll Nat NoSystemWrite env block included tx out)
    (apart : TransactionApart CODE env block included tx out) :
    TransactionAll Nat (fun frame => ∀ msg state sub gas, frame = startFrame msg state sub gas →
      msg.currentTarget = DEPLOYED_ADDRESS →
        ContractFrame msg state ∧ ShowsContractOf block state ∧ msg.blockEnv = env)
      env block included tx out := by
  rintro _ _ _ _ _ run first hfirst frame hreached msg state sub gas rfl hat
  obtain ⟨hm, ⟨hne, -⟩ | ⟨-, stopped, reach, halted, good⟩⟩ :=
    frameOk_of_transaction hnum hdata deployed only apart run first hfirst _ hreached
  · exact absurd hat hne
  obtain ⟨hcode, hsize⟩ : msg.code = CODE ∧ msg.calldata.size < 2 ^ 256 := hm.2 hat
  have hblock : msg.blockEnv = env := hm.1
  -- The run of the frame writes nothing, so its start shows the contract as its end does.
  obtain ⟨stopped', reach', halted', reads⟩ := read_only_unless_write (state := state) (sub := sub)
    (gas := gas) hcode (by rw [hblock]; exact hnum) (only run first hfirst _ hreached hat) _ rfl
  obtain rfl := Reaches.stopped_unique Step.running Step.deterministic reach reach' halted halted'
  have good' : Good (AsIn block) state := (good_of_readsAs reads.1).1 good
  exact ⟨⟨hcode, hat, exists_of_deployed good'.1, by rw [hblock]; exact hnum, hsize⟩, good', hblock⟩

/-! ## User transactions, as the locked specification states them -/

/-- A user transaction makes no writing call as `SYSTEM_ADDRESS`. -/
theorem noSystemWrite_of_user (user : UserTransaction env block included tx out) :
    TransactionAll Nat NoSystemWrite env block included tx out := by
  intro _ _ _ _ _ run first hfirst frame hreached hat hc
  exact absurd hc (user.2.1 run first hfirst frame hreached hat)

/-- During a user transaction, every frame at another account sees the contract as the block left it.
-/
theorem contract_unchanged_during_transaction (hnum : env.number < 2 ^ 256)
    (hdata : tx.data.size < 2 ^ 256) (deployed : SystemDeployed (.ofBlock block))
    (user : UserTransaction env block included tx out) :
    TransactionAll Nat (fun frame => frame.message.currentTarget ≠ DEPLOYED_ADDRESS →
      ShowsContractOf block frame.state) env block included tx out :=
  others_see_contract hnum hdata deployed (noSystemWrite_of_user user) user.2.2

/-- Every call to the contract in a user transaction, at any depth, is a `ReadInBlock`. -/
theorem calls_in_transaction_are_reads (h1 : 1 ≤ env.number) (hnum : env.number < 2 ^ 256)
    (hdata : tx.data.size < 2 ^ 256) (deployed : SystemDeployed (.ofBlock block))
    (user : UserTransaction env block included tx out) :
    TransactionAll Nat (fun frame => ∀ msg state sub gas, frame = startFrame msg state sub gas →
      msg.currentTarget = DEPLOYED_ADDRESS → ReadInBlock env.number block msg state)
      env block included tx out := by
  rintro _ _ _ _ _ run first hfirst frame hreached msg state sub gas hframe hat
  obtain ⟨hcontract, shows, hblock⟩ := calls_see_contract hnum hdata deployed
    (noSystemWrite_of_user user) user.2.2 run first hfirst frame hreached msg state sub gas hframe hat
  have hc := user.2.1 run first hfirst frame hreached
  rw [hframe] at hc
  exact ⟨hcontract, shows, hc hat, by rw [hblock], h1⟩

/-- **I-2 for every call that a user transaction makes, at any depth.** After any history, if the
call succeeds then it returns the hash of the block that it asks for, when that block is `m` or
later. -/
theorem correct_answers_in_transaction {hashOf : Nat → Hash32} {m b : Nat} {start : U256 → U256}
    (hist : History hashOf m start b block) (number : env.number = b) (h1 : 1 ≤ b)
    (hb : b < 2 ^ 256) (hdata : tx.data.size < 2 ^ 256)
    (user : UserTransaction env block included tx out) :
    TransactionAll Nat (fun frame => ∀ msg state sub gas, frame = startFrame msg state sub gas →
      msg.currentTarget = DEPLOYED_ADDRESS → m ≤ queried msg.calldata →
        Eip2935BlockHashVerify.Spec.Eip2935BlockHash.Ends msg state sub gas fun evm =>
          evm.error = none → evm.output = hashBytes (hashOf (queried msg.calldata)))
      env block included tx out := by
  subst number
  intro _ _ _ _ _ run first hfirst frame hreached msg state sub gas hframe hat hm
  exact i2_correct_answer hashOf m start _ block msg state sub gas hist
    (calls_in_transaction_are_reads h1 hb hdata (i2_ring_buffer hashOf m start _ block hist).1 user
      run first hfirst frame hreached msg state sub gas hframe hat) hm

end

end Eip2935BlockHashVerify.Proofs.Transactions
