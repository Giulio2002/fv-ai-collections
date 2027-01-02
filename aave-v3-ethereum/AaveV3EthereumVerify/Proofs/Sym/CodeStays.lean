import AaveV3EthereumVerify.Proofs.Sym.Frame

/-!
# An account that has code keeps some (`AaveV3EthereumVerify.Proofs.Sym.CodeStays`)

No message takes the code of an account away. EthLib proves for each step that an account keeps a known code, as long as no
other code collides with it. Here nothing is known about the code, and nothing is asked of the hashes: where a creation
writes another code under the same hash, this one is no longer than a creation may write, and not empty.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address Hash32)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState Account StateError EMPTY_CODE_HASH EMPTY_ACCOUNT)
open EthLib.Execution.State.TransactionState
open EthLib.Cryptography.Hash.Keccak (keccak256)
open AaveV3EthereumVerify.Spec

variable {a : Address} {h : Hash32} {tx tx' tx'' : TransactionState}

/-- The account has the code hash `h`, and the state has a code under `h` whose size is not zero as a word. -/
structure Coded (a : Address) (h : Hash32) (tx : TransactionState) : Prop where
  hash : (tx.getAccount a).codeHash = h
  code : ∃ code, tx.getCode h = .ok code ∧ BitVec.ofNat 256 code.size ≠ (0 : U256)

theorem Coded.ne (c : Coded a h tx) : h ≠ EMPTY_CODE_HASH := by
  rintro rfl
  obtain ⟨code, get, size⟩ := c.code
  unfold getCode at get
  rw [ite_eq_left rfl] at get
  cases get
  exact size rfl

theorem Coded.hasCode (c : Coded a h tx) : HasCode tx a := by
  obtain ⟨code, get, size⟩ := c.code
  unfold HasCode getAccountCode
  rw [c.hash, get]
  exact size

theorem coded_of (has : HasCode tx a) : Coded a (tx.getAccount a).codeHash tx := by
  refine ⟨rfl, ?_⟩
  unfold HasCode getAccountCode at has
  split at has
  · rename_i code get
    exact ⟨code, get, has⟩
  · exact has.elim

/-- A change keeps the code of the account, if it has some. -/
def KeepsCoded (a : Address) (h : Hash32) (tx tx' : TransactionState) : Prop := Coded a h tx → Coded a h tx'

theorem KeepsCoded.trans (one : KeepsCoded a h tx tx') (two : KeepsCoded a h tx' tx'') : KeepsCoded a h tx tx'' :=
  fun c => two (one c)

theorem keepsCoded_of_eq (account : tx'.getAccount a = tx.getAccount a) (codes : ∀ h, tx'.getCode h = tx.getCode h) :
    KeepsCoded a h tx tx' := fun c => ⟨account ▸ c.hash, by rw [codes]; exact c.code⟩

/-! ## Changes of a state -/

theorem keepsCoded_modifyState {other : Address} {f : Account → Except StateError Account}
    (hf : ∀ account account', f account = .ok account' → account'.codeHash = account.codeHash)
    (ok : tx.modifyState F other f = .ok tx') : KeepsCoded a h tx tx' := by
  intro c
  obtain ⟨account, at_, self, others⟩ := modifyState_eq_ok ok
  refine ⟨?_, by rw [getCode_modifyState ok]; exact c.code⟩
  by_cases ho : a = other
  · subst ho
    rw [self, hf _ _ at_, c.hash]
  · rw [others a ho, c.hash]

theorem keepsCoded_moveEther {sender recipient : Address} {amount : U256}
    (ok : tx.moveEther F sender recipient amount = .ok tx') : KeepsCoded a h tx tx' := by
  unfold moveEther at ok
  obtain ⟨mid, h1, h2⟩ := EthLib.Base.bind_ok_iff.mp ok
  exact (keepsCoded_modifyState (fun _ _ hd => by rw [Account.debit_frame hd]) h1).trans
    (keepsCoded_modifyState (fun _ _ hc => by rw [Account.credit_frame hc]) h2)

theorem keepsCoded_createEther {other : Address} {amount : U256}
    (ok : tx.createEther F other amount = .ok tx') : KeepsCoded a h tx tx' :=
  keepsCoded_modifyState (fun _ _ hc => by rw [Account.credit_frame hc]) ok

theorem keepsCoded_setAccountBalance {other : Address} {amount : U256}
    (ok : tx.setAccountBalance F other amount = .ok tx') : KeepsCoded a h tx tx' :=
  keepsCoded_modifyState (fun _ _ hc => by cases hc; rfl) ok

theorem keepsCoded_incrementNonce {other : Address} (ok : tx.incrementNonce F other = .ok tx') : KeepsCoded a h tx tx' :=
  keepsCoded_modifyState (fun _ _ hc => by cases hc; rfl) ok

theorem keepsCoded_selfdestructTransfer {originator beneficiary : Address}
    (ok : selfdestructTransfer F tx originator beneficiary = .ok tx') : KeepsCoded a h tx tx' := by
  rcases selfdestructTransfer_eq_ok ok with ⟨-, mid, h1, ⟨-, h⟩ | ⟨-, rfl⟩⟩ | ⟨-, mid, h1, h⟩
  · exact (keepsCoded_moveEther h1).trans (keepsCoded_setAccountBalance h)
  · exact keepsCoded_moveEther h1
  · exact (keepsCoded_createEther h1).trans (keepsCoded_setAccountBalance h)

/-- New code at another account. If it has the same hash, then it takes the place of the old one, and it is not empty. -/
theorem keepsCoded_setCode {other : Address} {code : ByteArray} (ok : tx.setCode F other code = .ok tx') (ne : a ≠ other)
    (small : code.size < 2 ^ 256) : KeepsCoded a h tx tx' := by
  intro c
  obtain ⟨-, others⟩ := getAccount_setCode ok
  refine ⟨by simp only [getAccount, others a ne]; exact c.hash, ?_⟩
  by_cases same : h = keccak256 code
  · have ne := c.ne
    rw [same] at ne ⊢
    refine ⟨code, getCode_setCode_self ok ne, fun zero => ne ?_⟩
    have size : code.size = 0 := by
      have := congrArg BitVec.toNat zero
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at this
    rw [ByteArray.size_eq_zero_iff.mp size]
    rfl
  · rw [getCode_setCode_of_ne ok same]
    exact c.code

theorem Coded.not_deployable (c : Coded a h tx) : tx.accountDeployable a = false := by
  unfold accountDeployable
  have : (tx.getAccount a).codeHash ≠ EMPTY_CODE_HASH := by rw [c.hash]; exact c.ne
  simp [this]

theorem keepsCoded_prepareCreation {target : Address} (ok : prepareCreation F tx target = .ok tx') :
    KeepsCoded a h tx tx' := by
  have wipe : KeepsCoded a h tx ((tx.destroyStorage target).markAccountCreated target) :=
    keepsCoded_of_eq rfl fun _ => rfl
  rcases prepareCreation_eq_ok ok with ⟨-, h⟩ | ⟨-, rfl⟩
  · exact wipe.trans (keepsCoded_incrementNonce h)
  · exact wipe

theorem keepsCoded_entered {message : Msg} {state entry : TransactionState} {substate entrySubstate : Substate}
    (entered : Entered F message state substate entry entrySubstate) : KeepsCoded a h state entry := by
  have start : KeepsCoded a h state (startState F message state) := by
    intro c
    rcases startState_cases message state with ⟨old, _⟩ | ⟨-, hs⟩
    · exact absurd old (by decide)
    · rw [hs]
      exact c
  rcases entered with ⟨-, rfl, -⟩ | ⟨-, moved, -⟩
  · exact start
  · exact start.trans (keepsCoded_moveEther moved)

theorem keepsCoded_restoreTxState {snapshot : TransactionState} (same : tx.blockState = snapshot.blockState) :
    KeepsCoded a h snapshot (tx.restoreTxState snapshot) :=
  keepsCoded_of_eq (by simp only [getAccount, getAccountOptional_restoreTxState same]) (getCode_restoreTxState same)

/-! ## Steps and runs -/

/-- Each step of each frame keeps the code of the account. -/
theorem stepRules_keepsCoded : StepRules F (fun x y : Frame => KeepsCoded a h x.state y.state) where
  trans one two := one.trans two
  static s := keepsCoded_of_eq (getAccount_of_staticStep s a) fun _ => by rw [s.tracker.rest]; rfl
  sstore _ _ _ state ok := fun c => by
    show Coded a h state
    exact keepsCoded_of_eq (by simp only [getAccount, getAccountOptional_setStorage ok]) (getCode_setStorage ok) c
  tstore _ _ _ _ := fun c => ⟨c.hash, c.code⟩
  log _ hs _ _ _ := fun c => by rw [hs]; exact c
  selfdestruct _ _ ok := by
    obtain ⟨run, rfl⟩ := finishSelfdestruct_steps ok
    exact keepsCoded_selfdestructTransfer run.stateOk
  incrementNonce _ _ _ ok := keepsCoded_incrementNonce ok
  incorporate one := fun c => by
    rw [state_incorporateChild]
    exact one c

/-- A creation as the EVM starts it does not go to the account, when this has code. -/
def Elsewhere (a : Address) (h : Hash32) : BurnStart F Nat → Prop
  | .create message state _ _ => Coded a h state → message.currentTarget ≠ a
  | _ => True

theorem elsewhere_child {evm caller : Frame} {message : Msg} {resume : Frame → Except EvmError Frame}
    (ok : step F evm = .ok (.child caller message resume)) (c : Coded a h evm.state) :
    Elsewhere a h (BurnStart.child caller message) := by
  unfold BurnStart.child
  split
  · trivial
  · rename_i target
    intro _ same
    have free := step_eq_child_deployable ok target
    rw [same, c.not_deployable] at free
    cases free

/-- A creation writes at most as much code as the limit allows. -/
theorem size_of_deposit {snapshot : TransactionState} {evm after : Frame} (ok : depositCode F snapshot evm = .ok after) :
    after.state = evm.state.restoreTxState snapshot ∨ after.state = evm.state ∨ (evm.output.size < 2 ^ 256 ∧
      evm.state.setCode F evm.message.currentTarget evm.output = .ok after.state) := by
  unfold depositCode at ok
  dsimp only at ok
  split at ok
  · cases ok; exact .inl rfl
  split at ok
  · cases ok; exact .inl rfl
  split at ok
  · cases ok; exact .inl rfl
  split at ok
  · cases ok
    split
    · exact .inl rfl
    · exact .inr (.inl rfl)
  split at ok
  · cases ok; exact .inl rfl
  rename_i cap
  obtain ⟨st, hst, ok⟩ := EthLib.Base.bind_ok_iff.mp ok
  cases ok
  refine .inr (.inr ⟨?_, EthLib.Base.mapError_ok_iff.mp hst⟩)
  rw [show maxCodeSize F = some 24576 from rfl] at cap
  have cap : evm.output.size ≤ 24576 := by simpa using cap
  omega

theorem message_of_call {message : Msg} {state : TransactionState} {substate : Substate} {meter : Nat} {ended : Frame}
    {log : BurnLog} (run : RunBurns F Nat (.call message state substate meter) ended log) : ended.message = message := by
  have all : ∀ {start : BurnStart F Nat} {ended : Frame} {log : BurnLog}, RunBurns F Nat start ended log →
      match start with
      | .frame evm | .body evm => ended.message = evm.message
      | .call message .. => ended.message = message
      | .create .. => True := by
    intro start ended log run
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
  exact all run

theorem blockState_of_call {message : Msg} {state : TransactionState} {substate : Substate} {meter : Nat} {ended : Frame}
    {log : BurnLog} (run : RunBurns F Nat (.call message state substate meter) ended log) :
    ended.state.blockState = state.blockState := by
  cases run with
  | call _ _ same => exact (blockState_rollbackOnError _ _).trans same

/-- The end of a run has the code, if its start does. -/
theorem runBurns_keepsCoded {start : BurnStart F Nat} {ended : Frame} {log : BurnLog}
    (run : RunBurns F Nat start ended log) (fine : Elsewhere a h start) (c : Coded a h start.state) :
    Coded a h ended.state := by
  let T := stepRules_keepsCoded (a := a) (h := h)
  induction run with
  | stopped => exact c
  | halt => exact c
  | next running step _ ih => exact ih trivial (T.step step c)
  | @child evm caller child after ended message resume middle rest running step run resumed _ ihChild ihTail =>
    have atCaller : Coded a h caller.state := (T.step step).1 c
    have atChild := ihChild (elsewhere_child step c) (by rw [BurnStart.state_child]; exact atCaller)
    refine ihTail trivial ?_
    show Coded a h after.state
    rw [(sameContext_of_step_eq_child step resumed).state, state_incorporateChild]
    exact atChild
  | failedResume => exact c
  | bodyFrame selected _ ih => exact ih trivial c
  | skipPrecompile => exact c
  | precompile _ _ ok =>
    have s := staticStep_runPrecompile ok
    exact keepsCoded_of_eq (getAccount_of_staticStep s a) (fun _ => by rw [s.tracker.rest]; rfl) c
  | @call message state entry substate entrySubstate meter ended log entered _ same ih =>
    have atEnd := ih trivial (keepsCoded_entered entered c)
    rcases rollbackOnError_cases state ended with ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hr]
    · exact keepsCoded_restoreTxState same c
    · exact atEnd
  | createRollback _ _ _ rolled same =>
    rw [rolled]
    exact keepsCoded_restoreTxState same c
  | @createKeep message state prepared substate meter evm after log preparation run deposit kept ih =>
    have atEnd := ih trivial (keepsCoded_prepareCreation preparation c)
    rcases size_of_deposit deposit with same | same | ⟨small, stored⟩
    · rcases kept with same' | stored
      · rw [same']; exact atEnd
      · rw [message_of_call run] at stored
        rw [same]
        refine keepsCoded_restoreTxState ?_ c
        exact (blockState_of_call run).trans (blockState_prepareCreation preparation)
    · rw [same]; exact atEnd
    · rw [message_of_call run] at stored
      exact keepsCoded_setCode stored (Ne.symm (fine c)) small atEnd

/-- An account that has code still has some after a message. -/
theorem hasCode_processMessage {message : Msg} {state : TransactionState} {substate : Substate} {meter : Nat}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (ran : processMessage F message state substate meter held = .ok ended) (has : HasCode state a) :
    HasCode ended.val.state a := by
  obtain ⟨_, run⟩ := (processMessage_runBurns message.gas).1 message state substate meter held rfl ended ran
  exact (runBurns_keepsCoded run trivial (coded_of has)).hasCode

end AaveV3EthereumVerify.Proofs.Sym
