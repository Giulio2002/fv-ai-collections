import AaveV3EthereumVerify.Spec.System

/-!
# No run changes the code of the two contracts (`AaveV3EthereumVerify.Proofs.Both.CodeKept`)

This proves the locked statement `AaveV3EthereumVerify.Spec.System.code_never_changes`. It runs no bytecode:
in the EVM, no frame can change the code of an account that has one. EthLib proves that for each step, and here
an induction over the run puts the steps together.

`runBurns_holdsCode` and `runReaches_holdsCode` are for any code, so other statements about whole runs can use them.
-/

namespace AaveV3EthereumVerify.Proofs.Both

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState EMPTY_CODE_HASH)
open EthLib.Execution.State.TransactionState
open EthLib.Cryptography.Hash.Keccak (keccak256)
open AaveV3EthereumVerify.Spec AaveV3EthereumVerify.Spec.System

variable {address : Address} {code : ByteArray}

/-- A change keeps the code of `address`, when the account holds `code`. Unlike EthLib's `KeepsAt`, this
says nothing about the storage, so it also holds of the steps of `address` itself. -/
def KeepsCode (address : Address) (code : ByteArray) (tx tx' : TransactionState) : Prop :=
  HoldsCode address code tx → HoldsCode address code tx'

theorem KeepsCode.of_keepsAt {tx tx' : TransactionState} (h : KeepsAt address code tx tx') :
    KeepsCode address code tx tx' := fun hold => (h hold).1

/-- Each step of each frame keeps the code of `address`. -/
theorem stepRules_keepsCode (hyp : CodeHyp code) :
    StepRules F (fun a b : Frame => KeepsCode address code a.state b.state) where
  trans hab hbc := fun hold => hbc (hab hold)
  static h := .of_keepsAt (keepsAt_staticStep h)
  sstore _ _ _ state h := fun hold => by
    have same : (state.getAccount address).codeHash = keccak256 code := by
      unfold getAccount
      rw [getAccountOptional_setStorage h]
      exact hold.1
    exact ⟨same, (getCode_setStorage h _).trans hold.2⟩
  tstore _ _ _ _ := fun hold => hold
  log _ hs _ _ _ := fun hold => by rw [hs]; exact hold
  selfdestruct _ _ h := by
    obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
    exact .of_keepsAt (keepsAt_selfdestructTransfer hyp run.stateOk)
  incrementNonce _ _ _ h := .of_keepsAt (keepsAt_incrementNonce hyp h)
  incorporate h := fun hold => by
    rw [state_incorporateChild]
    exact h hold

/-- A creation as the EVM starts it: it runs the code of no account, and it does not go to an account that
holds `code`. Nothing is asked of the other starts. -/
def Fine (address : Address) (code : ByteArray) : BurnStart F Nat → Prop
  | .create message state _ _ => message.codeAddress = none ∧
      (HoldsCode address code state → message.currentTarget ≠ address)
  | _ => True

/-- The message that a step sends starts a fine run. -/
theorem fine_child (hyp : CodeHyp code) {evm caller : Frame} {message : Msg}
    {resume : Frame → Except EvmError Frame} (h : step F evm = .ok (.child caller message resume))
    (hold : HoldsCode address code evm.state) : Fine address code (BurnStart.child caller message) := by
  unfold BurnStart.child
  split
  · trivial
  · rename_i target
    refine ⟨step_eq_child_codeAddress h target, fun _ hat => ?_⟩
    have free := step_eq_child_deployable h target
    rw [hat, hold.not_deployable hyp] at free
    cases free

/-- A frame, or a call, ends with the message that it started with. -/
theorem runBurns_message {start : BurnStart F Nat} {ended : Frame} {log : BurnLog}
    (run : RunBurns F Nat start ended log) :
    match start with
    | .frame evm | .body evm => ended.message = evm.message
    | .call message .. => ended.message = message
    | .create .. => True := by
  let T := stepRules_messageCode (fork := F) (Meter := Nat)
  induction run with
  | stopped | halt | failedResume | skipPrecompile => rfl
  | next _ h _ ih => exact ih.trans (T.step h).1
  | child _ h _ resumed _ _ ih =>
    exact ih.trans (by rw [(sameContext_of_step_eq_child h resumed).message, message_incorporateChild]
                       exact (T.step h).1.1)
  | bodyFrame _ _ ih => exact ih
  | precompile _ _ h => exact (staticStep_runPrecompile h).message
  | call _ _ _ ih => exact (message_rollbackOnError _ _).trans ih
  | createRollback | createKeep => trivial

/-- A call ends on the block state that it started on. -/
theorem runBurns_call_blockState {message : Msg} {state : TransactionState} {substate : Substate}
    {meter : Nat} {ended : Frame} {log : BurnLog}
    (run : RunBurns F Nat (.call message state substate meter) ended log) :
    ended.state.blockState = state.blockState := by
  cases run with
  | call _ _ same => exact (blockState_rollbackOnError _ _).trans same

/-- The end of a run holds the code, if its start does and no frame outputs a colliding code. -/
theorem runBurns_holdsCode (hyp : CodeHyp code) {start : BurnStart F Nat} {ended : Frame} {log : BurnLog}
    (run : RunBurns F Nat start ended log) (fine : Fine address code start)
    (apart : NoCollision code start) (hold : HoldsCode address code start.state) :
    HoldsCode address code ended.state := by
  let T := stepRules_keepsCode (address := address) hyp
  induction run with
  | stopped => exact hold
  | halt => exact hold
  | next running h _ ih =>
    exact ih trivial (fun r hr => apart r (.next running h hr)) (T.step h hold)
  | @child evm caller child after ended message resume middle rest running h run resumed _ ihChild ihTail =>
    have atCaller : HoldsCode address code caller.state := (T.step h).1 hold
    have atChild := ihChild (fine_child hyp h hold) (fun r hr => apart r (.childRun running h hr))
      (by rw [BurnStart.state_child]; exact atCaller)
    refine ihTail trivial (fun r hr => apart r (.childTail running h run resumed hr)) ?_
    show HoldsCode address code after.state
    rw [(sameContext_of_step_eq_child h resumed).state, state_incorporateChild]
    exact atChild
  | failedResume => exact hold
  | bodyFrame selected _ ih => exact ih trivial (fun r hr => apart r (.body selected hr)) hold
  | skipPrecompile => exact hold
  | precompile _ _ h => exact KeepsCode.of_keepsAt (keepsAt_staticStep (staticStep_runPrecompile h)) hold
  | @call message state entry substate entrySubstate meter ended log entered _ same ih =>
    have atEntry : HoldsCode address code entry := KeepsCode.of_keepsAt (keepsAt_entered hyp entered) hold
    have atEnd := ih trivial (fun r hr => apart r (.call entered hr)) atEntry
    rcases rollbackOnError_cases state ended with ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hr]
    · exact KeepsCode.of_keepsAt (keepsAt_restoreTxState same) hold
    · exact atEnd
  | createRollback _ _ _ rolled same =>
    rw [rolled]
    exact KeepsCode.of_keepsAt (keepsAt_restoreTxState same) hold
  | @createKeep message state prepared substate meter evm after log preparation run deposit kept ih =>
    have elsewhere := fine.2 hold
    have atPrepared : HoldsCode address code prepared :=
      KeepsCode.of_keepsAt (keepsAt_prepareCreation hyp preparation (Ne.symm elsewhere)) hold
    have inner : NoCollision code (.call message prepared substate meter) :=
      fun r hr => apart r (.create preparation hr)
    have atEnd := ih trivial inner atPrepared
    rcases kept with same | stored
    · rw [same]; exact atEnd
    · by_cases noError : evm.error = none
      · -- The code that the creation leaves is an output of its run, so it does not collide.
        have out := inner evm (run.reaches_of_call (by simp [precompileAddress, fine.1]) noError)
        have message_eq : evm.message = message := runBurns_message run
        rw [message_eq] at stored
        exact KeepsCode.of_keepsAt (keepsAt_setCode hyp stored (Ne.symm elsewhere) out) atEnd
      · -- After a failure the creation is undone.
        have undone : after.state = evm.state.restoreTxState state := by
          unfold depositCode at deposit
          simp only [Option.isSome_iff_ne_none.mpr noError, ↓reduceIte] at deposit
          cases deposit
          rfl
        rw [undone]
        exact KeepsCode.of_keepsAt (keepsAt_restoreTxState
          ((runBurns_call_blockState run).trans (blockState_prepareCreation preparation))) hold

/-- Every frame that a run reaches sees the code at `address`. -/
theorem runReaches_holdsCode (hyp : CodeHyp code) {start : BurnStart F Nat} {evm : Frame}
    (reached : RunReaches F Nat start evm) (fine : Fine address code start)
    (apart : NoCollision code start) (hold : HoldsCode address code start.state) :
    HoldsCode address code evm.state := by
  let T := stepRules_keepsCode (address := address) hyp
  induction reached with
  | here => exact hold
  | next running h _ ih =>
    exact ih trivial (fun r hr => apart r (.next running h hr)) (T.step h hold)
  | childRun running h _ ih =>
    exact ih (fine_child hyp h hold) (fun r hr => apart r (.childRun running h hr))
      (by rw [BurnStart.state_child]; exact (T.step h).1 hold)
  | childTail running h run resumed _ ih =>
    have atChild := runBurns_holdsCode hyp run (fine_child hyp h hold)
      (fun r hr => apart r (.childRun running h hr))
      (by rw [BurnStart.state_child]; exact (T.step h).1 hold)
    refine ih trivial (fun r hr => apart r (.childTail running h run resumed hr)) ?_
    have same := (sameContext_of_step_eq_child h resumed).state
    rw [state_incorporateChild] at same
    simpa only [BurnStart.state, same] using atChild
  | body selected _ ih => exact ih trivial (fun r hr => apart r (.body selected hr)) hold
  | call entered _ ih =>
    exact ih trivial (fun r hr => apart r (.call entered hr))
      (KeepsCode.of_keepsAt (keepsAt_entered hyp entered) hold)
  | create preparation _ ih =>
    exact ih trivial (fun r hr => apart r (.create preparation hr))
      (KeepsCode.of_keepsAt (keepsAt_prepareCreation hyp preparation (Ne.symm (fine.2 hold))) hold)

/-! ## The two contracts -/

/-- What EthLib asks of a pinned code, from its size and from the premise of the statement.

The hash of the code is not that of the empty code: the first frame of the run has an empty output, and
`NoCollision` speaks about it. So no hash has to be computed here. -/
theorem codeHyp {start : BurnStart F Nat} (size : 23 < code.size) {first : Frame}
    (reached : RunReaches F Nat start first) (empty : first.output = .empty)
    (apart : NoCollision code start) : CodeHyp code where
  hash_ne same := by
    refine apart first reached ⟨?_, ?_⟩
    · rw [empty]
      intro h
      rw [← h] at size
      exact absurd size (by decide)
    · rw [empty, same]
      rfl
  noDelegate := by
    have other : isValidDelegation code = false := by
      have not23 : code.size ≠ DELEGATION_SIZE := Nat.ne_of_gt size
      simp [isValidDelegation, not23]
    simp [delegatedAddress, other]

/-- A call or creation that reaches a frame reaches its first frame, which has no output yet. -/
theorem first_frame {start : BurnStart F Nat} {evm : Frame} (sent : AsSent start)
    (reached : RunReaches F Nat start evm) :
    ∃ first, RunReaches F Nat start first ∧ first.output = .empty := by
  have ofCall : ∀ {message : Msg} {state : TransactionState} {substate : Substate} {meter : Nat} {evm : Frame},
      RunReaches F Nat (.call message state substate meter) evm →
      ∃ first, RunReaches F Nat (.call message state substate meter) first ∧ first.output = .empty := by
    intro _ _ _ _ _ h
    cases h with
    | call entered inner => cases inner with
      | body selected _ => exact ⟨_, .call entered (.body selected (.here _)), rfl⟩
  obtain ⟨message, state, substate, -, -, -, ⟨-, rfl⟩ | ⟨-, -, -, -, -, rfl⟩⟩ := sent
  · exact ofCall reached
  · cases reached with
    | create preparation inner =>
      obtain ⟨first, h, empty⟩ := ofCall inner
      exact ⟨first, .create preparation h, empty⟩

/-- What EthLib asks of the two pinned codes. -/
theorem codeHyps {start : BurnStart F Nat} {evm : Frame} (sent : AsSent start)
    (apartProxy : NoCollision Code.AavePoolEth.CODE start)
    (apartImplementation : NoCollision Code.AavePoolEthImpl.CODE start) (reached : RunReaches F Nat start evm) :
    CodeHyp Code.AavePoolEth.CODE ∧ CodeHyp Code.AavePoolEthImpl.CODE := by
  obtain ⟨first, atFirst, empty⟩ := first_frame sent reached
  exact ⟨codeHyp (by rw [Code.AavePoolEth.size_CODE]; decide) atFirst empty apartProxy,
    codeHyp (by rw [Code.AavePoolEthImpl.size_CODE]; decide) atFirst empty apartImplementation⟩

theorem code_never_changes : System.code_never_changes := by
  intro start evm sent deployed apartProxy apartImplementation reached
  obtain ⟨proxy, implementation⟩ := codeHyps sent apartProxy apartImplementation reached
  have fine : Fine Code.AavePoolEth.DEPLOYED_ADDRESS Code.AavePoolEth.CODE start ∧
      Fine Code.AavePoolEthImpl.DEPLOYED_ADDRESS Code.AavePoolEthImpl.CODE start := by
    obtain ⟨message, state, substate, -, -, -, ⟨-, rfl⟩ | ⟨-, noCode, -, notPool, notImplementation, rfl⟩⟩ := sent
    · exact ⟨trivial, trivial⟩
    · exact ⟨⟨noCode, fun _ => notPool⟩, ⟨noCode, fun _ => notImplementation⟩⟩
  exact ⟨runReaches_holdsCode proxy reached fine.1 apartProxy deployed.1,
    runReaches_holdsCode implementation reached fine.2 apartImplementation deployed.2⟩

end AaveV3EthereumVerify.Proofs.Both
