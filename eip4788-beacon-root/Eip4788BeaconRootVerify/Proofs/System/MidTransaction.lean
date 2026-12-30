import Eip4788BeaconRootVerify.Proofs.OneFrame
import Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.NoCalls
import Eip4788BeaconRootVerify.Proofs.System.Chain
import EthLib.Execution.Proofs.Evm.Call.StorageAway

/-!
# The contract in the middle of a transaction

`user_transaction_cannot_write` is about the state after a transaction. The usual reader of a beacon
root is a contract that runs inside one. This module shows that the contract is the same there: when
any frame of a user transaction sends a message, at any depth, the contract still holds its code and
the storage that it had before the transaction.

So the premises on `now` in the end-to-end obligations hold for every such lookup. Their premises on
the message hold too. A message that a frame sends to the contract is a call that runs `CODE`, it has
fewer than `2 ^ 256` bytes of calldata, and `UserTransaction` says that its caller is not
`SYSTEM_ADDRESS`.

No frame sends the first message of a transaction. The last section shows the same for that message.
-/

namespace Eip4788BeaconRootVerify.Proofs.System.MidTransaction

open EthLib.Base (Fork U256 Address Bytes32)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Transactions
open Eip4788BeaconRootVerify.Evm
open Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.System
open Eip4788BeaconRootVerify.Proofs.OneFrame
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.NoCalls (contract_sends_nothing)
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Rules (codeHyp)
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Get (get_frame)
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Message (no_precompile)
open Eip4788BeaconRootVerify.Proofs.System.Chain

variable {Inv : (Bytes32 → U256) → Prop}

/-! ## The invariant -/

/-- What `UserTransaction` says about a frame. -/
def Allowed (frame : Evm TARGET_FORK Nat) : Prop :=
  ¬Collides CODE frame.output ∧ NotCalledBySystem frame

/-- The contract is intact in this frame. Either the frame runs at another account, and the contract
holds its code and its storage. Or the frame is a read of the contract that started in such a state. -/
def Fine (Inv : (Bytes32 → U256) → Prop) (e : Evm TARGET_FORK Nat) : Prop :=
  (e.message.currentTarget ≠ DEPLOYED_ADDRESS ∧ GoodAt DEPLOYED_ADDRESS CODE Inv e.state) ∨
  ∃ first message state sub gas, Start message gas state sub first ∧
    message.currentTarget = DEPLOYED_ADDRESS ∧ message.caller ≠ SYSTEM_ADDRESS ∧
    GoodAt DEPLOYED_ADDRESS CODE Inv state ∧ Reaches (Step TARGET_FORK) first e ∧
    e.message = message ∧ e.code = CODE

/-- The same for the start of a run. A message to the contract runs `CODE`. No creation is at the
address of the contract. -/
def Valid (Inv : (Bytes32 → U256) → Prop) : BurnStart TARGET_FORK Nat → Prop
  | .frame e => Fine Inv e
  | .body e => ∃ message entry sub gas, e = startFrame message entry sub gas ∧
      GoodAt DEPLOYED_ADDRESS CODE Inv entry ∧ RunsCode DEPLOYED_ADDRESS CODE message
  | .call m s _ _ => GoodAt DEPLOYED_ADDRESS CODE Inv s ∧ RunsCode DEPLOYED_ADDRESS CODE m
  | .create m s _ _ => GoodAt DEPLOYED_ADDRESS CODE Inv s ∧ m.codeAddress = none ∧
      m.currentTarget ≠ DEPLOYED_ADDRESS

/-! ## One step -/

/-- No step of another account changes the code or the storage of the contract. -/
abbrev keepsRules :=
  stepRules_keepsAt (fork := TARGET_FORK) (Meter := Nat) (address := DEPLOYED_ADDRESS) codeHyp

/-- A read of the contract that has stopped left its code and its storage as they were. -/
theorem read_ends {first e : Evm TARGET_FORK Nat} {message state sub gas}
    (start : Start message gas state sub first) (hat : message.currentTarget = DEPLOYED_ADDRESS)
    (hc : message.caller ≠ SYSTEM_ADDRESS) (good : GoodAt DEPLOYED_ADDRESS CODE Inv state)
    (reach : Reaches (Step TARGET_FORK) first e) (stopped : e.running = false) :
    GoodAt DEPLOYED_ADDRESS CODE Inv e.state :=
  EthLib.Execution.Blocks.goodAt_of_readsAs good
    (stopped_meets (get_frame (gas := gas) (state := state) (sub := sub) hat hc) start reach
      stopped).1.1

theorem fine_next {e after : Evm TARGET_FORK Nat} (v : Fine Inv e) (running : e.running = true)
    (h : step TARGET_FORK e = .ok (.next after)) : Fine Inv after := by
  rcases v with ⟨hne, good⟩ | ⟨first, message, state, sub, gas, st, hat, hc, good, reach, hm, hcode⟩
  · have k := keepsRules.step h
    exact .inl ⟨by rw [k.1]; exact hne, good.of_keepsAt (k.2 hne)⟩
  · obtain ⟨after', e', m, c, -⟩ := step_next (by rw [hcode]; exact contract_sends_nothing) h
    cases e'
    exact .inr ⟨first, message, state, sub, gas, st, hat, hc, good,
      reach.trans (.step (.next running h) (.refl _)), m.trans hm, c.trans hcode⟩

/-- Only a frame at another account sends a message. The contract is intact when it starts. -/
theorem fine_child {e caller : Evm TARGET_FORK Nat} {message resume} (v : Fine Inv e)
    (h : step TARGET_FORK e = .ok (.child caller message resume)) :
    e.message.currentTarget ≠ DEPLOYED_ADDRESS ∧ caller.message = e.message ∧
      GoodAt DEPLOYED_ADDRESS CODE Inv caller.state ∧
      Valid Inv (BurnStart.child caller message) := by
  rcases v with ⟨hne, good⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, hcode⟩
  · have k := (keepsRules.step h).1
    have gcaller := good.of_keepsAt (k.2 hne)
    refine ⟨hne, k.1, gcaller, ?_⟩
    unfold BurnStart.child
    split <;> rename_i htarget
    · refine ⟨gcaller, fun hat => ⟨?_, by simp [htarget]⟩⟩
      refine step_eq_child_callsCode h (by simp [htarget]) (by rw [hat]; exact Ne.symm hne)
        CODE ?_ codeHyp.noDelegateAt
      rw [hat, good.1.1]
      exact good.1.2
    · refine ⟨gcaller, step_eq_child_codeAddress h htarget, fun hat => ?_⟩
      have hd := step_eq_child_deployable h htarget
      rw [hat, good.1.not_deployable codeHyp] at hd
      cases hd
  · obtain ⟨_, e', -⟩ := step_next (by rw [hcode]; exact contract_sends_nothing) h
    cases e'

theorem fine_start {message : Message TARGET_FORK} {entry sub} {gas : Nat}
    (good : GoodAt DEPLOYED_ADDRESS CODE Inv entry) (runs : RunsCode DEPLOYED_ADDRESS CODE message)
    (allowed : Allowed (startFrame message entry sub gas)) :
    Fine Inv (startFrame message entry sub gas) := by
  by_cases hat : message.currentTarget = DEPLOYED_ADDRESS
  · have hcode := (runs hat).1
    exact .inr ⟨_, message, entry, sub, gas,
      ⟨hcode, by rw [← hcode]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      hat, allowed.2 hat, good, .refl _, rfl, hcode⟩
  · exact .inl ⟨hat, good⟩

/-! ## A call to the contract -/

/-- A call that follows no delegate takes its code from the called address. -/
theorem accessDelegation_codeAddress {e after : Evm TARGET_FORK Nat} {address : Address}
    {known : Nat} {callee : Callee}
    (h : accessDelegation e address known = .ok (callee, after)) {code : ByteArray}
    (hc : e.state.getCode (e.state.getAccount address).codeHash = .ok code)
    (hnone : delegateOf e.message.txEnv address code = none) : callee.codeAddress = address := by
  unfold accessDelegation at h
  obtain ⟨read, hread, h⟩ := EthLib.Base.bind_ok_iff.mp h
  have hsame : read = code := by
    unfold TransactionState.getAccountCode at hread
    rw [hc] at hread
    exact (Except.ok.inj hread).symm
  subst hsame
  dsimp only at h
  split at h
  · rename_i delegate hdelegate
    rw [hnone] at hdelegate
    cases hdelegate
  · cases h
    rfl

/-- The fields of a call that a step sends. It has a target, and fewer than `2 ^ 256` bytes of
calldata, since the size is a word of the stack. A call to another account takes its code from there,
unless that code names a delegate. -/
theorem sent_call {e caller : Evm TARGET_FORK Nat} {message : Message TARGET_FORK} {resume}
    (h : step TARGET_FORK e = .ok (.child caller message resume)) (call : message.target ≠ none) :
    message.target = some message.currentTarget ∧ message.calldata.size < 2 ^ 256 ∧
      (message.currentTarget ≠ e.message.currentTarget → ∀ code,
        e.state.getCode (e.state.getAccount message.currentTarget).codeHash = .ok code →
        delegateOf e.message.txEnv message.currentTarget code = none →
        message.codeAddress = some message.currentTarget) := by
  rcases step_eq_ok_iff.mp h with ⟨-, c⟩ | ⟨_, op, _, ⟨_, _, -, -, c⟩ | ⟨run, -, hrun, h⟩⟩
  · cases c
  · cases c
  rcases messageInstruction_eq_some hrun with ⟨kind, rfl⟩ | ⟨kind, rfl⟩
  · -- CALL, CALLCODE, DELEGATECALL or STATICCALL.
    rw [callStep_eq] at h
    obtain ⟨⟨operands, e1⟩, h1, h⟩ := EthLib.Base.bind_ok_iff.mp h
    dsimp only at h
    split at h
    · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h; cases h
    obtain ⟨_, -, h⟩ := EthLib.Base.bind_ok_iff.mp h
    rcases keepReads_eq_ok h with h | ⟨_, c⟩
    · obtain ⟨⟨callee, e4⟩, h4, h⟩ := EthLib.Base.bind_ok_iff.mp h
      dsimp only at h
      rcases keepReads_eq_ok h with h | ⟨_, c⟩
      · obtain ⟨⟨subCall, e5⟩, h5, h⟩ := EthLib.Base.bind_ok_iff.mp h
        rcases (finishCall_eq_ok h).2 with ⟨_, c, -⟩ | ⟨-, -, c⟩
        · cases c
        · cases c
          refine ⟨rfl, Nat.lt_of_le_of_lt (size_memoryReadBytes_le _ _ _) (BitVec.isLt _),
            fun hne code hc hnone => ?_⟩
          have pre := ((staticStep_popCallOperands h1).1.trans
            (staticStep_accessAddress e1 operands.address)).trans
              (staticStep_recordAccountRead _ operands.address)
          by_cases hk : kind = .call ∨ kind = .staticcall
          · simp only [currentTarget_callMessage, codeAddress_callMessage, hk, ↓reduceIte]
              at hc hnone ⊢
            refine congrArg some (accessDelegation_codeAddress h4 (code := code) ?_ ?_)
            · rw [getAccount_of_staticStep pre, pre.tracker.rest]
              exact hc
            · rw [pre.message]
              exact hnone
          · -- CALLCODE and DELEGATECALL run at the account of the frame itself.
            refine absurd ?_ hne
            have same := (payCall_message h5).trans ((accessDelegation_message h4).trans pre.message)
            simp only [currentTarget_callMessage, hk, ↓reduceIte]
            exact congrArg Message.currentTarget same
      · cases c
    · cases c
  · -- CREATE or CREATE2 has no target.
    obtain ⟨run, launched⟩ := createStepUsing_run h
    refine absurd ?_ call
    unfold launchCreateUsing at launched
    dsimp only at launched
    split at launched
    · obtain ⟨_, -, c⟩ := EthLib.Base.map_ok_iff.mp launched
      cases c
    obtain ⟨_, -, launched⟩ := EthLib.Base.bind_ok_iff.mp launched
    rcases keepReads_eq_ok launched with launched | ⟨_, c⟩
    · obtain ⟨_, -, launched⟩ := EthLib.Base.bind_ok_iff.mp launched
      obtain ⟨_, -, launched⟩ := EthLib.Base.bind_ok_iff.mp launched
      obtain ⟨_, -, launched⟩ := EthLib.Base.bind_ok_iff.mp launched
      split at launched
      · cases launched
        rfl
      · obtain ⟨_, -, launched⟩ := EthLib.Base.bind_ok_iff.mp launched
        cases launched
    · cases c

/-- Every frame of a run has the transaction environment that the run starts with. -/
theorem reached_txEnv {start : BurnStart TARGET_FORK Nat} {reached : Evm TARGET_FORK Nat}
    (hr : RunReaches TARGET_FORK Nat start reached) :
    reached.message.txEnv = start.message.txEnv := by
  induction hr with
  | here e => rfl
  | next running h _ ih => exact ih.trans (congrArg Message.txEnv (keepsRules.step h).1)
  | @childRun e caller reached message resume running h _ ih =>
    refine ih.trans (Eq.trans (congrArg Message.txEnv ?_) (env_of_step_eq_child h).2)
    unfold BurnStart.child
    split <;> rfl
  | childTail running h _ resumed _ ih =>
    exact ih.trans (congrArg Message.txEnv ((sameContext_of_step_eq_child h resumed).message.trans
      ((message_incorporateChild _ _).trans (keepsRules.step h).1.1)))
  | body _ _ ih | call _ _ ih | create _ _ ih => exact ih

/-- A message to the contract, from a frame at another account in which the contract is intact, is a
call that runs the contract. -/
theorem runs_of_sent {e caller : Evm TARGET_FORK Nat} {message : Message TARGET_FORK} {resume}
    (v : Fine Inv e) (precompiles : e.message.txEnv.precompiles = some)
    (h : step TARGET_FORK e = .ok (.child caller message resume))
    (hat : message.currentTarget = DEPLOYED_ADDRESS) :
    RunsContract message ∧ message.calldata.size < 2 ^ 256 := by
  obtain ⟨hne, -, -, valid⟩ := fine_child v h
  rcases v with ⟨-, good⟩ | ⟨-, m, -, -, -, -, hat', -, -, -, hm, -⟩
  swap
  · exact absurd (hm ▸ hat') hne
  have call : message.target ≠ none := by
    intro create
    rw [BurnStart.child_eq_create create] at valid
    exact valid.2.2 hat
  rw [BurnStart.child_eq_call call] at valid
  obtain ⟨target, size, address⟩ := sent_call h call
  rw [hat] at target address
  refine ⟨⟨target, hat, address (Ne.symm hne) CODE ?_ codeHyp.noDelegateAt, (valid.2 hat).1, ?_⟩,
    size⟩
  · rw [good.1.1]
    exact good.1.2
  · rw [(env_of_step_eq_child h).2]
    exact precompiles

/-- If the value of a message can be paid, its first frame starts. -/
theorem entered_of_paid {message : Message TARGET_FORK} {state : TransactionState} (sub : Substate)
    (paid : ValuePaid message state) :
    ∃ entry entrySub, Entered TARGET_FORK message state sub entry entrySub := by
  by_cases transfers : message.shouldTransferValue = true ∧ message.value ≠ 0
  · obtain ⟨moved, hm⟩ := paid transfers.1 transfers.2
    exact ⟨moved, _, .inr ⟨transfers, hm, rfl⟩⟩
  · exact ⟨_, _, .inl ⟨transfers, rfl, rfl⟩⟩

/-- If no frame at the contract has `SYSTEM_ADDRESS` as its caller, no message to it has. -/
theorem caller_of_sent {start : BurnStart TARGET_FORK Nat} {e caller : Evm TARGET_FORK Nat}
    {message : Message TARGET_FORK} {resume} (all : ReachesAll Allowed start)
    (hr : RunReaches TARGET_FORK Nat start e) (running : e.running = true)
    (h : step TARGET_FORK e = .ok (.child caller message resume)) (runs : RunsContract message)
    (paid : ValuePaid message caller.state) : message.caller ≠ SYSTEM_ADDRESS := by
  obtain ⟨entry, entrySub, entered⟩ := entered_of_paid caller.substate.child paid
  refine (all (startFrame message entry entrySub (GasMeter.start message.gas message.reservoir))
    (hr.trans (.childRun running h ?_))).2 runs.currentTarget
  rw [BurnStart.child_eq_call (by simp [runs.target])]
  exact .call entered (.body (no_precompile runs.codeAddress runs.precompiles) (.here _))

/-! ## A whole run -/

theorem call_blockState {message : Message TARGET_FORK} {state sub} {gas : Nat} {ended log}
    (run : RunBurns TARGET_FORK Nat (.call message state sub gas) ended log) :
    ended.state.blockState = state.blockState := by
  cases run with
  | call _ _ same => exact (blockState_rollbackOnError _ _).trans same

/-- A run that starts with an intact contract ends with one. -/
theorem ended_good {start : BurnStart TARGET_FORK Nat} {ended : Evm TARGET_FORK Nat} {log}
    (run : RunBurns TARGET_FORK Nat start ended log) :
    Valid Inv start → ReachesAll Allowed start →
      GoodAt DEPLOYED_ADDRESS CODE Inv ended.state := by
  induction run with
  | stopped e h =>
    rintro (⟨-, good⟩ | ⟨first, message, state, sub, gas, st, hat, hc, good, reach, -, -⟩) -
    · exact good
    · exact read_ends st hat hc good reach h
  | @halt e error running h notAborts =>
    rintro (⟨hne, good⟩ | ⟨first, message, state, sub, gas, st, hat, hc, good, reach, -, -⟩) -
    · exact good.of_keepsAt ((keepsRules.static (staticStep_exceptionalHalt e error)).2 hne)
    · exact read_ends st hat hc good (reach.trans (.step (.halt running h notAborts) (.refl _))) rfl
  | next running h _ ih =>
    exact fun v all => ih (fine_next v running h) fun r hr => all r (.next running h hr)
  | @child e caller child after ended message resume middle rest running h run resumed _ ihRun ihTail =>
    intro v all
    obtain ⟨hne, hm, -, vc⟩ := fine_child v h
    have gchild := ihRun vc fun r hr => all r (.childRun running h hr)
    have same := sameContext_of_step_eq_child h resumed
    refine ihTail (.inl ⟨?_, ?_⟩) fun r hr => all r (.childTail running h run resumed hr)
    · rw [same.message, message_incorporateChild, hm]; exact hne
    · rw [same.state, state_incorporateChild]; exact gchild
  | @failedResume e caller child message resume middle error running h _ _ _ _ =>
    intro v _
    have hne := (fine_child v h).1
    rcases v with ⟨-, good⟩ | ⟨-, m, -, -, -, -, hat, -, -, -, hm, -⟩
    · exact good.of_keepsAt ((keepsRules.static (staticStep_exceptionalHalt e error)).2 hne)
    · exact absurd (hm ▸ hat) hne
  | bodyFrame selected _ ih =>
    rintro ⟨message, entry, sub, gas, rfl, good, runs⟩ all
    exact ih (fine_start good runs (all _ (.body selected (.here _))))
      fun r hr => all r (.body selected hr)
  | skipPrecompile e _ _ _ =>
    rintro ⟨message, entry, sub, gas, rfl, good, runs⟩ -
    exact good
  | precompile _ _ h =>
    rintro ⟨message, entry, sub, gas, rfl, good, runs⟩ -
    exact (show GoodAt DEPLOYED_ADDRESS CODE Inv (startFrame message entry sub gas).state from
      good).of_keepsAt (keepsAt_staticStep (staticStep_runPrecompile h))
  | @call message state entry sub entrySub meter ended log entered _ same ih =>
    rintro ⟨good, runs⟩ all
    have g := ih ⟨_, _, _, _, rfl, good.of_keepsAt (keepsAt_entered codeHyp entered), runs⟩
      fun r hr => all r (.call entered hr)
    rcases rollbackOnError_cases state ended with ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hr]
    · exact good.of_keepsAt (keepsAt_restoreTxState same)
    · exact g
  | createRollback prep run deposit _ same ih | createKeep prep run deposit _ ih =>
    rintro ⟨good, hcode, hne⟩ all
    have g := ih ⟨good.of_keepsAt (keepsAt_prepareCreation codeHyp prep (Ne.symm hne)),
      fun hat => absurd hat hne⟩ fun r hr => all r (.create prep hr)
    exact goodAt_depositCode codeHyp run run.message_eq
      ((call_blockState run).trans (blockState_prepareCreation prep))
      (fun r hr => (all r (.create prep hr)).1) hcode hne good g deposit

/-- The contract is intact in every frame that such a run reaches. -/
theorem reached_fine {start : BurnStart TARGET_FORK Nat} {reached : Evm TARGET_FORK Nat}
    (hr : RunReaches TARGET_FORK Nat start reached) :
    Valid Inv start → ReachesAll Allowed start → Fine Inv reached := by
  induction hr with
  | here e => exact fun v _ => v
  | next running h _ ih =>
    exact fun v all => ih (fine_next v running h) fun r hr => all r (.next running h hr)
  | childRun running h _ ih =>
    exact fun v all => ih (fine_child v h).2.2.2 fun r hr => all r (.childRun running h hr)
  | @childTail e caller child after reached message resume middle running h run resumed _ ih =>
    intro v all
    obtain ⟨hne, hm, -, vc⟩ := fine_child v h
    have gchild := ended_good run vc fun r hr => all r (.childRun running h hr)
    have same := sameContext_of_step_eq_child h resumed
    refine ih (.inl ⟨?_, ?_⟩) fun r hr => all r (.childTail running h run resumed hr)
    · rw [same.message, message_incorporateChild, hm]; exact hne
    · rw [same.state, state_incorporateChild]; exact gchild
  | body selected _ ih =>
    rintro ⟨message, entry, sub, gas, rfl, good, runs⟩ all
    exact ih (fine_start good runs (all _ (.body selected (.here _))))
      fun r hr => all r (.body selected hr)
  | call entered _ ih =>
    rintro ⟨good, runs⟩ all
    exact ih ⟨_, _, _, _, rfl, good.of_keepsAt (keepsAt_entered codeHyp entered), runs⟩
      fun r hr => all r (.call entered hr)
  | create prep _ ih =>
    rintro ⟨good, hcode, hne⟩ all
    exact ih ⟨good.of_keepsAt (keepsAt_prepareCreation codeHyp prep (Ne.symm hne)),
      fun hat => absurd hat hne⟩ fun r hr => all r (.create prep hr)

/-! ## A user transaction -/

/-- **The contract in the middle of a user transaction.** Whenever a frame of the transaction sends a
message, at any depth, the contract holds its code and the storage of the block state. If the message
goes to the contract, it is a call that runs it, and `SYSTEM_ADDRESS` is not the caller.

Only the last part needs that the frame is running and that its value can be paid. Otherwise the
message never starts, and `UserTransaction` says nothing about its caller. -/
theorem p_mid_transaction {env : BlockEnvironment TARGET_FORK} {block : BlockState}
    {included : Included} {tx : Transaction} {out : TransactionOutput}
    (deployed : SystemDeployed (.ofBlock block)) (user : UserTransaction env block included tx out) :
    TransactionAll Nat (fun sender => ∀ caller message resume,
      step TARGET_FORK sender = .ok (.child caller message resume) →
        SystemDeployed caller.state ∧ SameStorage (.ofBlock block) caller.state ∧
          (message.currentTarget = DEPLOYED_ADDRESS →
            RunsContract message ∧ message.calldata.size < 2 ^ 256 ∧
              (sender.running = true → ValuePaid message caller.state →
                message.caller ≠ SYSTEM_ADDRESS)))
      env block included tx out := by
  intro target bought message output settled run first hfirst sender hr caller msg resume h
  have apart := user.noCollision.1 (by decide)
  have good : GoodAt DEPLOYED_ADDRESS CODE
      (fun st => st = (TransactionState.ofBlock block).getStorage DEPLOYED_ADDRESS)
      (.ofBlock block) := ⟨deployed, rfl⟩
  have good1 := good.of_keepsAt (keepsAt_buyGas codeHyp run.2.1)
  let m' := { message with
    reservoir := (allocateGas TARGET_FORK tx included.intrinsicGas).reservoir }
  have recipient : ∀ t, m'.target = some t → t = m'.currentTarget :=
    recipient_of_transactionMessage (message := message) run.1 run.2.2.1
  obtain ⟨keeps, runs, hcodeAddress⟩ :=
    prepareFirstFrame_keepsAt codeHyp recipient apart.1 hfirst
  have good2 := good1.of_keepsAt keeps
  have sub := substate_prepareFirstFrame hfirst
  have runs1 := runs good1.1
  have valid : Valid (fun st => st = (TransactionState.ofBlock block).getStorage DEPLOYED_ADDRESS)
      first.start := by
    unfold FirstFrame.start
    split <;> rename_i htarget
    · exact ⟨good2, runs1⟩
    · refine ⟨good2, (hcodeAddress (sub.2.2.1.symm.trans htarget)).trans
        (codeAddress_transactionMessage (message := message) run.2.2.1
          (sub.2.2.1.symm.trans htarget)), ?_⟩
      exact fun hat => absurd htarget (runs1 hat).2
  have all : ReachesAll Allowed first.start := fun r hr =>
    ⟨apart.2 run first hfirst r hr, user.notSystem run first hfirst r hr⟩
  have precompiles : sender.message.txEnv.precompiles = some := by
    obtain ⟨⟨_, _, _, hm⟩, -, -⟩ := prepareFirstFrame_fields hfirst
    have same : first.start.message = first.message := by
      unfold FirstFrame.start
      split <;> rfl
    rw [reached_txEnv hr, same, hm]
    exact congrArg TransactionEnvironment.precompiles (txEnv_transactionMessage run.2.2.1)
  have fine := reached_fine hr valid all
  have intact := (fine_child fine h).2.2.1
  refine ⟨intact.1, fun _ => congrFun intact.2 _, fun hat => ?_⟩
  obtain ⟨runsContract, size⟩ := runs_of_sent fine precompiles h hat
  exact ⟨runsContract, size, fun running => caller_of_sent all hr running h runsContract⟩

/-- **A lookup made in the middle of a user transaction returns the right root.** No premise is left
on the state in which the lookup runs, nor on its message. -/
theorem p_mid_transaction_correct_answer {blocks : List (BlockEnvironment TARGET_FORK)}
    {env : BlockEnvironment TARGET_FORK} {block : BlockState} {included : Included}
    {tx : Transaction} {out : TransactionOutput} (chain : ChainRun blocks block)
    (user : UserTransaction env block included tx out) :
    TransactionAll Nat (fun sender => sender.running = true → ∀ caller message resume sub ended,
      step TARGET_FORK sender = .ok (.child caller message resume) →
      message.currentTarget = DEPLOYED_ADDRESS →
      processMessage (Meter := Nat) TARGET_FORK message caller.state sub = .ok ended →
      ended.val.error = none →
      ∃ t, t ≠ 0 ∧ message.calldata = wordBytes t ∧ ∃ b, latestBlock blocks t = some b ∧
        ended.val.output = rootBytes (parentRoot b)) env block included tx out := by
  have deployed := (p_end_to_end_storage blocks block chain).1
  intro target bought message output settled run first hfirst sender hr running caller msg resume sub
    ended h hat hrun ok
  obtain ⟨hcode, same, call⟩ :=
    p_mid_transaction deployed user run first hfirst sender hr caller msg resume h
  obtain ⟨runs, size, notSystem⟩ := call hat
  have paid : ValuePaid msg caller.state :=
    fun h1 h2 => moveEther_of_processMessage_eq_ok ⟨h1, h2⟩ hrun
  exact p_end_to_end_correct_answer blocks block chain caller.state hcode same msg sub ended runs
    (notSystem running paid) size hrun ok

/-- **A recent root can be read in the middle of a user transaction**, with at least 4,320 gas and
any value that the caller can pay. -/
theorem p_mid_transaction_available {blocks : List (BlockEnvironment TARGET_FORK)}
    {env : BlockEnvironment TARGET_FORK} {block : BlockState} {included : Included}
    {tx : Transaction} {out : TransactionOutput} (chain : ChainRun blocks block)
    (user : UserTransaction env block included tx out) {b : BlockEnvironment TARGET_FORK}
    (hne : b.timestamp ≠ 0) (recent : Recent blocks b) :
    TransactionAll Nat (fun sender => sender.running = true → ∀ caller message resume sub,
      step TARGET_FORK sender = .ok (.child caller message resume) →
      message.currentTarget = DEPLOYED_ADDRESS → message.calldata = wordBytes b.timestamp →
      ValuePaid message caller.state → 4320 ≤ message.gas →
      ∃ ended, processMessage (Meter := Nat) TARGET_FORK message caller.state sub = .ok ended ∧
        ended.val.error = none ∧ ended.val.output = rootBytes (parentRoot b))
      env block included tx out := by
  have deployed := (p_end_to_end_storage blocks block chain).1
  intro target bought message output settled run first hfirst sender hr running caller msg resume sub
    h hat asks paid hgas
  obtain ⟨hcode, same, call⟩ :=
    p_mid_transaction deployed user run first hfirst sender hr caller msg resume h
  obtain ⟨runs, -, notSystem⟩ := call hat
  exact recent_is_read chain hne recent hcode same runs (notSystem running paid) asks paid hgas

/-! ## The transaction's own message -/

/-- **The contract at the start of a user transaction.** `p_mid_transaction` is about the messages that
frames send. No frame sends the first message of a transaction, so it needs its own statement: when it
starts, the contract holds its code and the storage of the block state. If the transaction calls the
contract, the message runs it with the calldata and the sender of the transaction. -/
theorem p_direct_transaction {env : BlockEnvironment TARGET_FORK} {block : BlockState}
    {included : Included} {tx : Transaction} {out : TransactionOutput}
    (deployed : SystemDeployed (.ofBlock block)) (user : UserTransaction env block included tx out)
    {target bought message output settled}
    (run : TransactionRun Nat env block included tx out target bought message output settled)
    {first : FirstFrame TARGET_FORK Nat}
    (hfirst : prepareFirstFrame env.chainId.toNat
      { message with reservoir := (allocateGas TARGET_FORK tx included.intrinsicGas).reservoir }
      bought (startSubstate TARGET_FORK env.coinbase included.sender target tx) tx.authorizations
      (paidWrites included.sender target tx) = .ok first) :
    SystemDeployed first.state ∧ SameStorage (.ofBlock block) first.state ∧
      (first.message.currentTarget = DEPLOYED_ADDRESS →
        RunsContract first.message ∧ first.message.calldata = tx.data ∧
          first.message.caller = included.sender ∧
          (ValuePaid first.message first.state → included.sender ≠ SYSTEM_ADDRESS)) := by
  have apart := user.noCollision.1 (by decide)
  have good : GoodAt DEPLOYED_ADDRESS CODE
      (fun st => st = (TransactionState.ofBlock block).getStorage DEPLOYED_ADDRESS)
      (.ofBlock block) := ⟨deployed, rfl⟩
  have good1 := good.of_keepsAt (keepsAt_buyGas codeHyp run.2.1)
  let m' := { message with
    reservoir := (allocateGas TARGET_FORK tx included.intrinsicGas).reservoir }
  have recipient : ∀ t, m'.target = some t → t = m'.currentTarget :=
    recipient_of_transactionMessage (message := message) run.1 run.2.2.1
  obtain ⟨keeps, runs, -⟩ := prepareFirstFrame_keepsAt codeHyp recipient apart.1 hfirst
  have good2 := good1.of_keepsAt keeps
  have sub := substate_prepareFirstFrame hfirst
  have runs1 := runs good1.1
  refine ⟨good2.1, fun _ => congrFun good2.2 _, fun hat => ?_⟩
  obtain ⟨hcode, htarget⟩ := runs1 hat
  -- the message is a call to the contract
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (sub.2.2.1 ▸ htarget)
  have hte : t = DEPLOYED_ADDRESS := (recipient t ht).trans (sub.2.2.2.symm.trans hat)
  subst hte
  obtain ⟨⟨_, _, _, hm⟩, -, -⟩ := prepareFirstFrame_fields hfirst
  -- the message of the transaction itself
  have hmsg := run.2.2.1
  have hto : tx.to = some DEPLOYED_ADDRESS := by
    unfold transactionMessage at hmsg
    split at hmsg <;> cases hmsg <;> exact ht
  have fields : message.calldata = tx.data ∧ message.caller = included.sender ∧
      message.codeAddress = some DEPLOYED_ADDRESS ∧ message.txEnv.precompiles = some := by
    unfold transactionMessage at hmsg
    rw [hto] at hmsg
    cases hmsg
    exact ⟨rfl, rfl, rfl, rfl⟩
  -- no delegate is followed, so the code comes from the contract
  have address : first.message.codeAddress = some DEPLOYED_ADDRESS := by
    obtain ⟨steps, hres⟩ := prepareFirstFrame_call_steps ht hfirst
    subst hres
    have hread : steps.code = CODE := by
      have h1 := steps.codeOk
      have h2 : HoldsCode DEPLOYED_ADDRESS CODE steps.read :=
        FirstFrameCallRun.result_of (P := fun f => HoldsCode DEPLOYED_ADDRESS CODE f.state →
          HoldsCode DEPLOYED_ADDRESS CODE steps.read) steps (fun _ h => h) (fun _ _ _ h => h) good2.1
      have h3 : steps.read.getCode (steps.read.getAccount DEPLOYED_ADDRESS).codeHash = .ok CODE := by
        rw [h2.1]; exact h2.2
      exact Except.ok.inj (h1.symm.trans h3)
    have hnone : steps.delegate = none := by
      rw [← steps.delegateOk, hread]; exact codeHyp.noDelegateAt
    refine FirstFrameCallRun.result_of
      (P := fun f => f.message.codeAddress = some DEPLOYED_ADDRESS) steps
      (fun _ => fields.2.2.1) (fun d hd _ => ?_)
    rw [hnone] at hd; cases hd
  have runsContract : RunsContract first.message :=
    ⟨by rw [sub.2.2.1]; exact ht, hat, address, hcode, by rw [hm]; exact fields.2.2.2⟩
  have hcaller : first.message.caller = included.sender := by rw [hm]; exact fields.2.1
  refine ⟨runsContract, by rw [hm]; exact fields.1, hcaller, fun paid => ?_⟩
  -- A-1 at the first frame: the sender is not SYSTEM_ADDRESS
  obtain ⟨entry, entrySub, entered⟩ := entered_of_paid first.substate paid
  have hstart : first.start = .call first.message first.state first.substate first.meter := by
    unfold FirstFrame.start
    rw [runsContract.target]
  rw [← hcaller]
  refine user.notSystem run first hfirst (startFrame first.message entry entrySub first.meter) ?_ hat
  rw [hstart]
  exact .call entered (.body (no_precompile runsContract.codeAddress runsContract.precompiles) (.here _))

/-- **A user's own lookup returns the right root**, with any value, gas, access list and delegations.
If a transaction to the contract succeeds, it asked for a timestamp `t ≠ 0` of a block of the chain, and
its output is the root that the protocol supplied in the latest such block. -/
theorem p_direct_transaction_correct_answer {blocks : List (BlockEnvironment TARGET_FORK)}
    {env : BlockEnvironment TARGET_FORK} {block : BlockState} {included : Included} {tx : Transaction}
    {out : TransactionOutput} (chain : ChainRun blocks block)
    (user : UserTransaction env block included tx out)
    (runs : processTransaction env block included tx = .ok out)
    (target : tx.to = some DEPLOYED_ADDRESS) (size : tx.data.size < 2 ^ 256) (ok : out.error = none) :
    ∃ t, t ≠ 0 ∧ tx.data = wordBytes t ∧ ∃ b, latestBlock blocks t = some b ∧
      out.messageOutput = rootBytes (parentRoot b) := by
  have deployed := (p_end_to_end_storage blocks block chain).1
  rw [processTransaction_of_lt_glamsterdam (by decide)] at runs
  obtain ⟨dst, bought, message, output, settled, used, final, h1, h2, h3, h4, h5, h6, hout⟩ :=
    runTransaction_eq_ok_iff.mp runs
  have run : TransactionRun Nat env block included tx out dst bought message output settled := by
    subst hout
    exact ⟨h1, h2, h3, h4, rfl, h5, h6⟩
  replace ok : output.error = none := by subst hout; exact ok
  rw [show out.messageOutput = output.output by subst hout; rfl]
  have ht : message.target = some DEPLOYED_ADDRESS ∧ message.currentTarget = dst := by
    unfold transactionMessage at h3
    rw [target] at h3
    cases h3
    exact ⟨rfl, rfl⟩
  have hdst : dst = DEPLOYED_ADDRESS := by
    simp only [messageTarget, target] at h1
    exact (Except.ok.inj h1).symm
  rw [processMessageCall_unfold] at h4
  split at h4
  · rename_i e read hbad
    split at h4
    · cases h4
    · cases h4
      cases ok
  · rename_i first hfirst
    obtain ⟨hcode, same, call⟩ := p_direct_transaction deployed user run hfirst
    obtain ⟨hrun, hdata, hcaller, notSystem⟩ :=
      call ((substate_prepareFirstFrame hfirst).2.2.2.trans (ht.2.trans hdst))
    simp only [ht.1] at h4
    obtain ⟨ended, hended, h4⟩ := EthLib.Base.bind_ok_iff.mp h4
    have hgas : first.meter = first.message.gas := by
      obtain ⟨⟨_, _, _, hm⟩, -, -⟩ := prepareFirstFrame_fields hfirst
      rw [hm]; rfl
    have hended' : processMessage (Meter := Nat) TARGET_FORK first.message first.state
        first.substate = .ok ended := by
      revert hended
      generalize first.held = held
      revert held
      rw [hgas]
      exact fun _ h => h
    cases h4
    have herr : ended.val.error = none := by
      by_contra hne
      have some : ended.val.error.isSome = true := Option.isSome_iff_ne_none.mpr hne
      simp only [CallOutput.ofFrame, some, ite_true] at ok
      exact hne ok
    have paid : ValuePaid first.message first.state := fun a b =>
      moveEther_of_processMessage_eq_ok ⟨a, b⟩ hended'
    obtain ⟨t, hne, hd, b, hb, ho⟩ :=
      p_end_to_end_correct_answer blocks block chain first.state hcode same first.message first.substate ended hrun
        (hcaller ▸ notSystem paid) (hdata ▸ size) hended' herr
    refine ⟨t, hne, hdata ▸ hd, b, hb, ?_⟩
    simpa only [CallOutput.ofFrame, herr, Option.isSome_none, Bool.false_eq_true, ite_false] using ho

end Eip4788BeaconRootVerify.Proofs.System.MidTransaction
