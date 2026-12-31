import Weth9Verify.Proofs.Exec.Outcome

/-!
# Calls to WETH9 as messages (`Weth9Verify.Proofs.Exec.Message`)

`ends_iff` splits a call into its three parts: the value moves, the code runs, and a failure rolls
back. `Follows.success` and `Follows.enough` read an outcome off a run of the code.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (Address U256 toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState EMPTY_CODE_HASH EMPTY_ACCOUNT)
open Weth9Verify.Evm
open Weth9Verify.Code.Weth9
open Weth9Verify.Spec.Weth9

/-! ## The code of WETH9 -/

theorem noDelegate_CODE : delegatedAddress CODE = none := by
  have size : decide (CODE.size = EthLib.Execution.Evm.DELEGATION_SIZE) = false := by
    rw [size_CODE]; decide
  have invalid : isValidDelegation CODE = false := by
    unfold isValidDelegation
    rw [size, Bool.false_and]
  unfold delegatedAddress
  rw [dite_eq_right_iff.mpr]
  intro valid
  rw [invalid] at valid
  cases valid

/-- A state that holds the code shows that its hash is not the one of the empty code. -/
theorem codeHyp {state : TransactionState} (h : Deployed state) : CodeHyp CODE where
  hash_ne same := by
    have code := h.2
    rw [same] at code
    have empty : state.getCode EMPTY_CODE_HASH = .ok .empty := by
      unfold TransactionState.getCode
      simp
    rw [empty] at code
    have size := congrArg ByteArray.size (Except.ok.inj code)
    rw [size_CODE] at size
    exact absurd size (by decide)
  noDelegate := noDelegate_CODE

/-- An account that holds the code exists. -/
theorem account_of_deployed {state : TransactionState} (h : Deployed state) :
    state.getAccountOptional WETH ≠ none := by
  intro none
  have := h.1
  unfold TransactionState.getAccount at this
  rw [none] at this
  exact (codeHyp h).hash_ne this.symm

/-! ## The parts of a call -/

/-- What the arrival of a call to WETH9 changes: only ether. -/
structure Arrives (before : TransactionState) (sub : Substate) (entry : TransactionState)
    (entrySub : Substate) : Prop where
  deployed : Deployed entry
  store : storeOf entry = storeOf before
  logs : entrySub.logs = sub.logs
  accountsToDelete : entrySub.accountsToDelete = sub.accountsToDelete

theorem arrives {msg : Msg} {before entry : TransactionState} {sub entrySub : Substate}
    (deployed : Deployed before) (entered : Entered TARGET_FORK msg before sub entry entrySub) :
    Arrives before sub entry entrySub := by
  obtain ⟨holds, storage⟩ := keepsAt_entered (codeHyp deployed) entered deployed
  refine ⟨holds, ?_, ?_, ?_⟩
  · funext slot
    show entry.getStorage WETH _ = before.getStorage WETH _
    rw [storage]
  · rcases entered with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl
  · rcases entered with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl

/-- A call without value starts in the state in which it was sent. -/
theorem entered_of_noValue {msg : Msg} {before entry : TransactionState} {sub entrySub : Substate}
    (none : msg.value = 0) (entered : Entered TARGET_FORK msg before sub entry entrySub) :
    entry = before ∧ entrySub = sub := by
  obtain ⟨rfl, rfl⟩ := entered.of_not_transfers fun h => h.2 none
  exact ⟨rfl, rfl⟩

/-- The run of the code of `msg`, with EthLib's messages for its calls. -/
abbrev runs (msg : Msg) (entry : TransactionState) (sub : Substate) : Except EvmError Frame :=
  runFrame (step TARGET_FORK) (step_decreases TARGET_FORK) msg.gas
    (processRunner TARGET_FORK msg.gas)
    (startFrame msg entry sub (GasMeter.start msg.gas msg.reservoir)) (Nat.le_refl _)

theorem noPrecompile {msg : Msg} (h : TargetsWeth msg) :
    precompileAddress TARGET_FORK msg = none := by
  unfold precompileAddress
  rw [h.codeAddress, h.precompiles]
  show (if Precompiles.isPrecompile TARGET_FORK WETH.toU256.toNat = true then _ else _) = _
  exact ite_eq_right (by decide +kernel)

/-- The result of a call is the result of its code, rolled back after a failure. This holds for any
target that is not a precompile. -/
theorem message_eq {msg : Msg} (plain : precompileAddress TARGET_FORK msg = none)
    {before entry : TransactionState} {sub entrySub : Substate}
    (entered : Entered TARGET_FORK msg before sub entry entrySub) :
    (processMessage (Meter := Nat) TARGET_FORK msg before sub).map Subtype.val =
      (runs msg entry entrySub).map (rollbackOnError before) := by
  rcases entered with ⟨still, rfl, rfl⟩ | ⟨moves, moved, rfl⟩
  · exact processMessage_map_val still plain rfl
  · exact processMessage_map_val_value moves moved plain rfl

/-- The run of the code gives the end of the call. -/
theorem ends_of_run {msg : Msg} (plain : precompileAddress TARGET_FORK msg = none)
    {before entry : TransactionState} {sub entrySub : Substate} {last : Frame}
    (entered : Entered TARGET_FORK msg before sub entry entrySub)
    (ran : runs msg entry entrySub = .ok last) : Ends msg before sub (rollbackOnError before last) := by
  have eq := message_eq plain entered
  rw [ran] at eq
  cases ends : processMessage (Meter := Nat) TARGET_FORK msg before sub with
  | error e => rw [ends] at eq; cases eq
  | ok result =>
    rw [ends] at eq
    obtain ⟨val, within⟩ := result
    obtain rfl : val = rollbackOnError before last := Except.ok.inj eq
    exact ⟨within, ends⟩

/-- A call that ends has entered WETH9, and its code has run. -/
theorem ends_iff {msg : Msg} (h : TargetsWeth msg) {before : TransactionState} {sub : Substate}
    {ended : Frame} : Ends msg before sub ended ↔
      ∃ entry entrySub last, Entered TARGET_FORK msg before sub entry entrySub ∧
        runs msg entry entrySub = .ok last ∧ ended = rollbackOnError before last := by
  constructor
  · rintro ⟨within, ends⟩
    have entered : ∃ entry entrySub, Entered TARGET_FORK msg before sub entry entrySub := by
      by_cases moves : msg.shouldTransferValue = true ∧ msg.value ≠ 0
      · obtain ⟨moved, eq⟩ := moveEther_of_processMessage_eq_ok moves ends
        exact ⟨moved, _, .inr ⟨moves, eq, rfl⟩⟩
      · exact ⟨_, _, .inl ⟨moves, rfl, rfl⟩⟩
    obtain ⟨entry, entrySub, entered⟩ := entered
    have eq := message_eq (noPrecompile h) entered
    rw [ends] at eq
    cases ran : runs msg entry entrySub with
    | error e => rw [ran] at eq; cases eq
    | ok last =>
      rw [ran] at eq
      exact ⟨entry, entrySub, last, entered, ran, Except.ok.inj eq⟩
  · rintro ⟨entry, entrySub, last, entered, ran, rfl⟩
    exact ends_of_run (noPrecompile h) entered ran

/-! ## From the outcome to the run -/

section

variable {bound : Nat} {runChild : MessageRunner TARGET_FORK Nat bound} {start last : Frame}
  {within : GasMeter.gasHeld start.gas ≤ bound}

/-- The loop goes on from any frame that it reaches without a message. -/
theorem run_from {mid : Frame} (path : Reaches (Step TARGET_FORK) start mid)
    (within : GasMeter.gasHeld start.gas ≤ bound) : ∃ within',
    runFrame (step TARGET_FORK) (step_decreases TARGET_FORK) bound runChild start within =
      runFrame (step TARGET_FORK) (step_decreases TARGET_FORK) bound runChild mid within' :=
  ⟨_, runFrame_eq_of_reaches (fun s => s.gasHeld_le) (fun s within => s.runFrame_eq within) path
    within⟩

omit within in
/-- A run that ends has taken steps to a frame that stopped. -/
theorem reaches_of_run (within : GasMeter.gasHeld start.gas ≤ bound)
    (run : runFrame (step TARGET_FORK) (step_decreases TARGET_FORK) bound runChild start within =
      .ok last) :
    Reaches (StepBy TARGET_FORK bound runChild) start last ∧ last.running = false := by
  revert run
  refine runFrame_induct (motive := fun evm _ result => result = .ok last →
    Reaches (StepBy TARGET_FORK bound runChild) evm last ∧ last.running = false)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ start within
  · intro _ _ _ _ _ _ h; cases h
  · intro evm _ running e eq halts h
    cases h
    exact ⟨Reaches.single (.step (.halt running eq (by simpa using halts))), rfl⟩
  · intro evm _ running after eq _ ih h
    obtain ⟨path, stopped⟩ := ih h
    exact ⟨(Reaches.single (.step (.next running eq))).trans path, stopped⟩
  · intro _ _ _ _ _ _ _ _ _ _ h; cases h
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; cases h
  · intro evm within running caller message resume sent lower child used ran e failed halts h
    cases h
    exact ⟨Reaches.single (.childHalt running sent _ ran failed (by simpa using halts)), rfl⟩
  · intro evm within running caller message resume sent lower child used ran after resumed _ ih h
    obtain ⟨path, stopped⟩ := ih h
    exact ⟨(Reaches.single (.child running sent _ ran resumed)).trans path, stopped⟩
  · intro evm _ stopped h
    cases h
    exact ⟨.refl _, by simpa using stopped⟩

/-- A run with a step that fails does not succeed. -/
theorem StepFails.run {mid : Frame} (running : mid.running = true)
    (fails : StepFails (step TARGET_FORK mid)) {within : GasMeter.gasHeld mid.gas ≤ bound}
    (run : runFrame (step TARGET_FORK) (step_decreases TARGET_FORK) bound runChild mid within =
      .ok last) : last.error ≠ none := by
  rcases fails with ⟨e, he⟩ | ⟨after, he, stopped, error, -⟩
  · cases aborts : e.aborts with
    | true => rw [runFrame_of_step_eq_abort running he aborts] at run; cases run
    | false =>
      rw [runFrame_of_step_eq_error running he aborts] at run
      cases run
      exact fun h => by cases h
  · rw [runFrame_of_step_eq_next running he, runFrame_of_running_eq_false stopped] at run
    cases run
    exact error

theorem Stuck.run (stuck : Stuck start)
    (run : runFrame (step TARGET_FORK) (step_decreases TARGET_FORK) bound runChild start within =
      .ok last) : last.error ≠ none := by
  obtain ⟨mid, path, running, fails⟩ := stuck
  obtain ⟨within', eq⟩ := run_from (runChild := runChild) path within
  rw [eq] at run
  exact StepFails.run running fails run

/-- A run that succeeds has an outcome without a fault and without a revert. -/
theorem Follows.success {act : Act} {w : Bool} {c : Nat} (h : Follows act w c start)
    (run : runFrame (step TARGET_FORK) (step_decreases TARGET_FORK) bound runChild start within =
      .ok last) (ok : last.error = none) :
    match (motive := Act → Prop) act with
    | .unknown => True
    | .fault => False
    | .revert => False
    | .reads wrote store logs => ∃ mid, Comes wrote store logs start mid ∧ Reads mid last
    | .done wrote store logs output =>
      Comes wrote store logs start last ∧ last.running = false ∧ last.output = output
    | .pay .. => Follows act w c start := by
  cases act with
  | unknown => trivial
  | fault => exact Stuck.run h run ok
  | revert =>
    rcases h with ⟨-, stuck⟩ | ⟨after, path, stopped, error, -⟩
    · exact stuck.run run ok
    · rw [runFrame_of_reaches path stopped] at run
      cases run
      rw [error] at ok
      cases ok
  | reads wrote store logs =>
    rcases h with ⟨-, stuck⟩ | ⟨mid, comes, quiet⟩
    · exact absurd ok (stuck.run run)
    · obtain ⟨within', eq⟩ := run_from (runChild := runChild) comes.path within
      rw [eq] at run
      exact ⟨mid, comes, (quiet (reaches_of_run within' run).1).1⟩
  | done wrote store logs output =>
    rcases h with ⟨-, stuck⟩ | ⟨after, comes, stopped, error, out⟩
    · exact absurd ok (stuck.run run)
    · rw [runFrame_of_reaches comes.path stopped] at run
      cases run
      exact ⟨comes, stopped, out⟩
  | pay => exact h

/-- With enough gas, a run ends as the outcome says. -/
theorem Follows.enough {act : Act} {w : Bool} {c : Nat} (h : Follows act w c start)
    (gas : c ≤ start.gas) (account : w = true → start.state.getAccountOptional WETH ≠ none)
    (within : GasMeter.gasHeld start.gas ≤ bound) :
    match (motive := Act → Prop) act with
    | .unknown => True
    | .fault => True
    | .revert => ∃ last, runFrame (step TARGET_FORK) (step_decreases TARGET_FORK) bound runChild
        start within = .ok last ∧ last.error = some .revert ∧ last.output = .empty
    | .reads .. => True
    | .done wrote store logs output => ∃ last, runFrame (step TARGET_FORK)
        (step_decreases TARGET_FORK) bound runChild start within = .ok last ∧ last.error = none ∧
        Comes wrote store logs start last ∧ last.output = output
    | .pay .. => True := by
  have full : ¬Short w c start := by
    rintro ⟨short | none, -⟩
    · omega
    · exact account none.1 none.2
  cases act with
  | unknown => trivial
  | fault => trivial
  | revert =>
    obtain ⟨after, path, stopped, error, output⟩ := h.resolve_left full
    exact ⟨after, runFrame_of_reaches path stopped within, error, output⟩
  | reads => trivial
  | done wrote store logs output =>
    obtain ⟨after, comes, stopped, error, out⟩ := h.resolve_left full
    exact ⟨after, runFrame_of_reaches comes.path stopped within, error, comes, out⟩
  | pay => trivial

end

/-- A call that succeeds: the code ran from the state in which the value had arrived, and its last
frame is the end of the call. -/
theorem success_of_ends {msg : Msg} (calls : CallsWeth msg) {before : TransactionState}
    {sub : Substate} {ended : Frame} (deployed : Deployed before) (ends : Ends msg before sub ended)
    (ok : ended.error = none) :
    ∃ entry entrySub, Entered TARGET_FORK msg before sub entry entrySub ∧
      Arrives before sub entry entrySub ∧ runs msg entry entrySub = .ok ended ∧
      Follows (act msg (storeOf before) (weiOf entry) (decode msg.calldata)) true 82278
        (startFrame msg entry entrySub (GasMeter.start msg.gas msg.reservoir)) := by
  obtain ⟨entry, entrySub, last, entered, run, rfl⟩ := (ends_iff calls.2).mp ends
  have arrived := arrives deployed entered
  have error : last.error = none := by
    rcases rollbackOnError_cases before last with ⟨some, eq⟩ | ⟨none, eq⟩
    · rw [eq] at ok
      rw [show last.error = none from ok] at some
      cases some
    · simpa using none
  rw [rollbackOnError_of_error_eq_none error]
  refine ⟨entry, entrySub, entered, arrived, run, ?_⟩
  have h := follows calls entry entrySub (GasMeter.start msg.gas msg.reservoir)
  rwa [arrived.store] at h

end Weth9Verify.Proofs.Exec
