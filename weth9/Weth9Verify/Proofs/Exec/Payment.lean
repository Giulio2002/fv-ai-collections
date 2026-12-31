import Weth9Verify.Proofs.Exec.Functions
import Weth9Verify.Spec.System

/-!
# The payment of a withdrawal (`Weth9Verify.Proofs.Exec.Payment`)

F-3 and I-5. `Follows.sends` says that a run of WETH9 sends no message but the payment of a
withdrawal. `Follows.paid` follows a run that succeeds through its payment, for any runner of
messages. So the proofs of I-5 use no property of the callee.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (Address U256 toAddressMasked)
open EthLib.Execution.Blocks (Log)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Transactions (HasCodes)
open Weth9Verify.Evm
open Weth9Verify.Code.Weth9
open Weth9Verify.Spec.Weth9
open Weth9Verify.Spec.System

/-! ## What a write to the storage of WETH9 leaves alone -/

theorem accountCode_same {σ : Store} {s t : TransactionState} (h : SetsStorage σ s t)
    (account : Address) : t.getAccountCode account = s.getAccountCode account := by
  unfold TransactionState.getAccountCode
  rw [SetsStorage.account h account, h.1.2.2.2]

theorem etherHeld_same {σ : Store} {s t : TransactionState} (h : SetsStorage σ s t) :
    etherHeld t = etherHeld s := by
  show (t.getAccount WETH).balance.toNat = (s.getAccount WETH).balance.toNat
  rw [SetsStorage.account h WETH]

theorem receives_same {σ : Store} {s t : TransactionState} (h : SetsStorage σ s t)
    {txEnv : TransactionEnvironment TARGET_FORK} {recipient : Address} {receiver : Receiver} :
    Receives txEnv t recipient receiver ↔ Receives txEnv s recipient receiver := by
  unfold Receives
  simp only [accountCode_same h]

/-- If the state knows all codes, then every payment has a receiver. -/
theorem receives_exists {state : TransactionState} (codes : HasCodes state)
    (txEnv : TransactionEnvironment TARGET_FORK) (recipient : Address) :
    ∃ receiver, Receives txEnv state recipient receiver := by
  obtain ⟨own, hown⟩ := codes recipient
  cases delegate : delegateOf txEnv recipient own with
  | none => exact ⟨_, own, hown, by rw [delegate]⟩
  | some target =>
    obtain ⟨code, hcode⟩ := codes target
    exact ⟨_, own, hown, by rw [delegate]; exact ⟨code, hcode, rfl⟩⟩

/-! ## Which message a run sends -/

/-- The outcome is known, and it has no payment. -/
def Act.Silent : Act → Prop
  | .unknown | .pay .. => False
  | _ => True

section

variable {bound : Nat} {runChild : MessageRunner TARGET_FORK Nat bound} {start evm sender : Frame}
  {sent : Msg} {resume : Frame → Except EvmError Frame}

/-- A frame that sends a message comes after every frame that is reached without one. -/
theorem reaches_past {stop : Frame} (path : Reaches (Step TARGET_FORK) start stop)
    (reaches : Reaches (StepBy TARGET_FORK bound runChild) start evm)
    (sends : step TARGET_FORK evm = .ok (.child sender sent resume)) :
    Reaches (StepBy TARGET_FORK bound runChild) stop evm := by
  induction path with
  | refl => exact reaches
  | step first _ ih =>
    cases reaches with
    | refl => exact (first.not_child sends).elim
    | step first' rest =>
      obtain rfl := StepBy.deterministic (.step first) first'
      exact ih rest

theorem stays_stopped {stop : Frame} (stopped : stop.running = false)
    (reaches : Reaches (StepBy TARGET_FORK bound runChild) stop evm) : evm.running = false := by
  rw [reaches.eq_of_stopped (fun s => s.running) stopped]
  exact stopped

/-- After a step that fails, no message is sent. -/
theorem StepFails.sends {mid : Frame} (fails : StepFails (step TARGET_FORK mid))
    (reaches : Reaches (StepBy TARGET_FORK bound runChild) mid evm) (running : evm.running = true)
    (sends : step TARGET_FORK evm = .ok (.child sender sent resume)) : False := by
  cases reaches with
  | refl =>
    rcases fails with ⟨e, he⟩ | ⟨after, he, -⟩ <;> rw [he] at sends <;> cases sends
  | step first rest =>
    rename_i after'
    have stopped : after'.running = false := by
      rcases fails with ⟨e, he⟩ | ⟨after, he, stopped, -⟩
      · cases first with
        | step first => cases first with
          | next _ h => rw [he] at h; cases h
          | halt _ h _ => rfl
        | child _ h => rw [he] at h; cases h
        | childHalt _ h => rw [he] at h; cases h
      · cases first with
        | step first => cases first with
          | next _ h => rw [he] at h; cases h; exact stopped
          | halt _ h _ => rw [he] at h; cases h
        | child _ h => rw [he] at h; cases h
        | childHalt _ h => rw [he] at h; cases h
    rw [stays_stopped stopped rest] at running
    cases running

theorem Stuck.sends (stuck : Stuck start)
    (reaches : Reaches (StepBy TARGET_FORK bound runChild) start evm) (running : evm.running = true)
    (sends : step TARGET_FORK evm = .ok (.child sender sent resume)) : False := by
  obtain ⟨mid, path, -, fails⟩ := stuck
  exact StepFails.sends fails (reaches_past path reaches sends) running sends

/-- An outcome without a payment sends no message. -/
theorem Follows.silent {act : Act} {w : Bool} {c : Nat} (h : Follows act w c start)
    (silent : act.Silent) (reaches : Reaches (StepBy TARGET_FORK bound runChild) start evm)
    (running : evm.running = true)
    (sends : step TARGET_FORK evm = .ok (.child sender sent resume)) : False := by
  have ends : ∀ {stop : Frame}, Reaches (Step TARGET_FORK) start stop → stop.running = false →
      False := by
    intro stop path stopped
    rw [stays_stopped stopped (reaches_past path reaches sends)] at running
    cases running
  cases act with
  | unknown => exact silent
  | fault => exact Stuck.sends h reaches running sends
  | revert =>
    rcases h with ⟨-, stuck⟩ | ⟨after, path, stopped, -⟩
    · exact stuck.sends reaches running sends
    · exact ends path stopped
  | reads =>
    rcases h with ⟨-, stuck⟩ | ⟨mid, comes, quiet⟩
    · exact stuck.sends reaches running sends
    · exact (quiet (reaches_past comes.path reaches sends)).2 _ _ _ running sends
  | done =>
    rcases h with ⟨-, stuck⟩ | ⟨after, comes, stopped, -⟩
    · exact stuck.sends reaches running sends
    · exact ends comes.path stopped
  | pay => exact silent

variable {wrote writes w : Bool} {store : Store} {logs : List Log} {dst value : U256}
  {rest c : Nat} {next : U256 → Store → U256 → Act}

/-- The only message is the payment, sent once the storage is as the outcome says. -/
theorem Follows.sends (h : Follows (.pay wrote store logs dst value rest writes next) w c start)
    (silent : ∀ flag σ wei, (next flag σ wei).Silent)
    (reaches : Reaches (StepBy TARGET_FORK bound runChild) start evm) (running : evm.running = true)
    (sends : step TARGET_FORK evm = .ok (.child sender sent resume)) :
    ∃ receiver gas, sent = paymentTo start.message (toAddressMasked dst) value gas receiver ∧
      Receives start.message.txEnv start.state (toAddressMasked dst) receiver ∧
      IsPaymentGas value gas ∧ SetsStorage store start.state sender.state := by
  rcases h with ⟨-, stuck⟩ | ⟨mid, comes, running', -, cases⟩
  · exact (stuck.sends reaches running sends).elim
  have past := reaches_past comes.path reaches sends
  rcases cases with ⟨fails, -⟩ | ⟨-, after, eq, -, -, f⟩ |
    ⟨-, -, sender', receiver, gas, resume', eq, receives, isGas, -, -, state, -, after⟩
  · exact (StepFails.sends fails past running sends).elim
  · exact (f.silent (silent ..) (reaches_past (.single (.next running' eq)) past sends) running
      sends).elim
  · cases past with
    | refl =>
      rw [eq] at sends
      cases sends
      exact ⟨receiver, gas, rfl, (receives_same comes.state).mp receives, isGas, state⟩
    | step first later =>
      cases first with
      | step first => exact (first.not_child eq).elim
      | child _ sent' lt ran resumed =>
        rw [eq] at sent'
        cases sent'
        obtain ⟨after', resumed', -, -, -, -, -, f⟩ := after _
        rw [resumed'] at resumed
        cases resumed
        exact (f.silent (silent ..) later running sends).elim
      | childHalt _ sent' lt ran failed _ =>
        rw [eq] at sent'
        cases sent'
        obtain ⟨after', resumed', -⟩ := after _
        rw [resumed'] at failed
        cases failed

/-- A run that succeeds has made its payment, the callee succeeded, and the run went on from the
state that the callee left. -/
theorem Follows.paid (h : Follows (.pay wrote store logs dst value rest writes next) w c start)
    (reverts : ∀ σ wei, next 0 σ wei = .revert) {last : Frame}
    {within : GasMeter.gasHeld start.gas ≤ bound}
    (run : runFrame (step TARGET_FORK) (step_decreases TARGET_FORK) bound runChild start within =
      .ok last) (ok : last.error = none) :
    ∃ sender receiver gas paid after,
      CallsOut runChild start sender
        (paymentTo start.message (toAddressMasked dst) value gas receiver) paid ∧
      Receives start.message.txEnv start.state (toAddressMasked dst) receiver ∧
      IsPaymentGas value gas ∧ SetsStorage store start.state sender.state ∧
      Adds wrote logs start.substate sender.substate ∧ paid.error = none ∧
      after.state = paid.state ∧
      after.substate = (incorporateChild TARGET_FORK sender paid).substate ∧
      Follows (next 1 (storeOf paid.state) (weiOf paid.state)) writes rest after ∧
      ∃ within', runFrame (step TARGET_FORK) (step_decreases TARGET_FORK) bound runChild after
        within' = .ok last := by
  rcases h with ⟨-, stuck⟩ | ⟨mid, comes, running, -, cases⟩
  · exact absurd ok (stuck.run run)
  obtain ⟨within', eq⟩ := run_from (runChild := runChild) comes.path within
  rw [eq] at run
  rcases cases with ⟨fails, -⟩ | ⟨-, after, eq, -, -, f⟩ |
    ⟨-, -, sender, receiver, gas, resume, eq, receives, isGas, -, -, state, sub, after⟩
  · exact absurd ok (StepFails.run running fails run)
  · rw [runFrame_of_step_eq_next running eq] at run
    rw [reverts] at f
    exact (f.success run ok).elim
  · have lt := Nat.lt_of_lt_of_le (step_decreases TARGET_FORK running eq).1 within'
    cases ran : runChild sender _ lt with
    | error e =>
      rw [runFrame_of_runChild_eq_error running eq lt ran] at run
      cases run
    | ok child =>
      obtain ⟨paid, used⟩ := child
      obtain ⟨after, resumed, -, -, stateEq, subEq, -, f⟩ := after paid
      rw [runFrame_of_step_eq_child running eq lt ran resumed] at run
      have succeeded : paid.error = none := by
        cases error : paid.error with
        | none => rfl
        | some e =>
          rw [error] at f
          have f' : Follows (next 0 (storeOf paid.state) (weiOf paid.state)) writes rest after := f
          rw [reverts] at f'
          exact (f'.success run ok).elim
      rw [succeeded] at f
      exact ⟨sender, receiver, gas, paid, after,
        ⟨mid, resume, lt, used, comes.path.mono .step, running, eq, ran⟩,
        (receives_same comes.state).mp receives, isGas, state, sub, succeeded, stateEq, subEq, f,
        _, run⟩

end

/-! ## I-5: the debit comes first -/

theorem act_silent {msg : Msg} {σ : Store} {wei : U256} {action : Action}
    (h : ∀ wad, action ≠ .withdraw wad) : (act msg σ wei action).Silent := by
  cases action <;> simp only [act] <;> repeat' split
  all_goals first
    | trivial
    | exact absurd rfl (h _)

theorem masked_caller (msg : Msg) : toAddressMasked msg.caller.toU256 = msg.caller :=
  EthLib.Base.toAddressMasked_toU256 _

/-- **I-5**, the balance is reduced before the payment, and nothing else is ever sent. -/
theorem i5_debits_before_paying_holds : i5_debits_before_paying := by
  intro bound runChild msg entry sub gas evm sender sent resume calls reaches running sends
  have h := follows calls entry sub gas
  cases action : decode msg.calldata with
  | withdraw wad =>
    rw [action] at h
    simp only [act] at h
    split at h
    · exact (h.silent trivial reaches running sends).elim
    rename_i value
    split at h
    · exact (h.silent trivial reaches running sends).elim
    rename_i covered
    split at h
    · exact (h.silent trivial reaches running sends).elim
    rename_i dynamic
    have dynamic : msg.isStatic = false := by simpa using dynamic
    obtain ⟨receiver, paymentGas, rfl, receives, isGas, state⟩ :=
      h.sends (fun flag _ _ => by split <;> trivial) reaches running sends
    rw [masked_caller] at receives
    refine ⟨wad, paymentGas, receiver, rfl, Decidable.not_not.mp value, BitVec.not_lt.mp covered,
      isGas, receives, ?_, state⟩
    rw [masked_caller]
    exact paymentTo_caller dynamic ..
  | _ =>
    exact (h.silent (act_silent (by rw [action]; intro _ h; cases h)) reaches running sends).elim

/-- What the code does with a withdrawal that is covered, in a call that may write. -/
theorem act_withdraw {msg : Msg} {σ : Store} {wei wad : U256} (value : msg.value = 0)
    (covered : wad ≤ σ (balanceSlot msg.caller)) (dynamic : msg.isStatic = false) :
    act msg σ wei (.withdraw wad) =
      .pay true (debit msg.caller wad σ) [] msg.caller.toU256 wad 1489 false fun flag store' _ =>
        if flag = 0 then .revert
        else .done false store' [withdrawalEvent msg.caller wad] .empty := by
  simp only [act]
  rw [ite_eq_right (fun h => h value), ite_eq_right (BitVec.not_lt.mpr covered),
    ite_eq_right (by rw [dynamic]; exact Bool.false_ne_true)]

/-- A withdrawal that succeeds, for any runner of messages. -/
theorem withdraw_success {bound : Nat} {runChild : MessageRunner TARGET_FORK Nat bound} {msg : Msg}
    {entry : TransactionState} {sub : Substate} {gas : Nat} {wad : U256} {last : Frame}
    {within : GasMeter.gasHeld (startFrame msg entry sub gas).gas ≤ bound} (calls : CallsWeth msg)
    (action : decode msg.calldata = .withdraw wad)
    (run : runFrame (step TARGET_FORK) (step_decreases TARGET_FORK) bound runChild
      (startFrame msg entry sub gas) within = .ok last) (ok : last.error = none) :
    msg.value = 0 ∧ wad ≤ balanceOf entry msg.caller ∧ ∃ sender receiver paymentGas paid,
      CallsOut runChild (startFrame msg entry sub gas) sender
        (payment msg wad paymentGas receiver) paid ∧
      Receives msg.txEnv entry msg.caller receiver ∧ IsPaymentGas wad paymentGas ∧
      SetsStorage (debit msg.caller wad (storeOf entry)) entry sender.state ∧
      paid.error = none ∧ SetsStorage (storeOf paid.state) paid.state last.state ∧
      last.substate.logs =
        (sub.logs ++ paid.substate.logs).push (withdrawalEvent msg.caller wad) ∧
      last.output = .empty := by
  have h := follows calls entry sub gas
  rw [action] at h
  simp only [act] at h
  split at h
  · exact (h.success run ok).elim
  rename_i value
  split at h
  · exact (h.success run ok).elim
  rename_i covered
  split at h
  · exact (h.success run ok).elim
  rename_i dynamic
  have dynamic : msg.isStatic = false := by simpa using dynamic
  obtain ⟨sender, receiver, paymentGas, paid, after, out, receives, isGas, state, sub', succeeded,
    stateEq, subEq, f, within', run'⟩ := h.paid (fun _ _ => rfl) run ok
  rw [masked_caller] at receives out
  have sentEq : paymentTo (startFrame msg entry sub gas).message msg.caller wad paymentGas receiver =
      payment msg wad paymentGas receiver := paymentTo_caller dynamic ..
  rw [sentEq] at out
  obtain ⟨comes, -, output⟩ := f.success run' ok
  refine ⟨Decidable.not_not.mp value, BitVec.not_lt.mp covered, sender, receiver, paymentGas, paid,
    out, receives, isGas, state, succeeded, stateEq ▸ comes.state, ?_, output⟩
  rw [comes.sub.logs, subEq, (incorporateChild_of_success succeeded).1, sub'.logs]
  show (sub.logs ++ #[]) ++ paid.substate.logs ++ #[withdrawalEvent msg.caller wad] = _
  rw [Array.append_empty]
  rfl

/-- **I-5**, a withdrawal that succeeds ends in the state that its callee left. -/
theorem i5_writes_nothing_after_paying_holds : i5_writes_nothing_after_paying := by
  intro bound runChild msg entry sub gas ended wad calls action ⟨within, run⟩ ok
  obtain ⟨-, -, sender, receiver, paymentGas, paid, out, -, -, -, succeeded, state, -⟩ :=
    withdraw_success calls action run ok
  exact ⟨sender, _, paid, out, succeeded, SetsStorage.readsAs state⟩

/-! ## F-3: withdrawals -/

/-- With EthLib's runner, the callee of the payment is a message of its own. -/
theorem ends_of_callsOut {bound : Nat} {start sender : Frame} {msg : Msg} {wad : U256} {gas : Nat}
    {receiver : Receiver} {paid : Frame}
    (out : CallsOut (processRunner TARGET_FORK bound) start sender (payment msg wad gas receiver)
      paid) : Ends (payment msg wad gas receiver) sender.state sender.substate.child paid := by
  obtain ⟨_, _, _, within, -, -, -, ran⟩ := out
  exact ⟨within, ran⟩

/-- **F-3**, what `withdraw(wad)` does when it succeeds, for an arbitrary recipient. -/
theorem f3_withdraw_effect_holds : f3_withdraw_effect := by
  intro wad msg before sub ended calls deployed action ends ok
  obtain ⟨entry, entrySub, last, entered, run, rfl⟩ := (ends_iff calls.2).mp ends
  have error : last.error = none := by
    rcases rollbackOnError_cases before last with ⟨some, eq⟩ | ⟨none, eq⟩
    · rw [eq] at ok
      rw [show last.error = none from ok] at some
      cases some
    · simpa using none
  rw [rollbackOnError_of_error_eq_none error]
  obtain ⟨value, covered, sender, receiver, paymentGas, paid, out, receives, isGas, state,
    succeeded, state', logs, output⟩ := withdraw_success calls action run error
  obtain ⟨rfl, rfl⟩ := entered_of_noValue value entered
  exact ⟨value, covered, sender.state, sender.substate.child, paymentGas, receiver, paid, state,
    isGas, receives, rfl, ends_of_callsOut out, succeeded, SetsStorage.readsAs state', logs,
    output⟩

/-- The end of a run that reverts, as the end of the call. -/
theorem reverts_of_run {msg : Msg} (calls : CallsWeth msg) {before entry : TransactionState}
    {sub entrySub : Substate} {last : Frame} (entered : Entered TARGET_FORK msg before sub entry entrySub)
    (run : runs msg entry entrySub = .ok last) (error : last.error = some .revert) :
    ∃ ended, Ends msg before sub ended ∧ Reverts before ended ∧ ended.output = last.output := by
  have ends := (ends_iff calls.2).mpr ⟨entry, entrySub, last, entered, run, rfl⟩
  have error' : (rollbackOnError before last).error = some .revert := by
    rcases rollbackOnError_cases before last with ⟨-, eq⟩ | ⟨-, eq⟩ <;> rw [eq] <;> exact error
  have output : (rollbackOnError before last).output = last.output := by
    rcases rollbackOnError_cases before last with ⟨-, eq⟩ | ⟨-, eq⟩ <;> rw [eq]
  obtain ⟨within, eq⟩ := ends
  exact ⟨_, ⟨within, eq⟩, ⟨processMessage_reads_of_error eq (by rw [error']; rfl), error'⟩, output⟩

/-- The run from `start` sends the message `sent`, from the frame `sender`. That frame has the state
from which the message starts, and it knows which accounts and slots are warm then. -/
def SendsOut (start sender : Frame) (sent : Msg) : Prop :=
  ∃ evm resume, Reaches (Step TARGET_FORK) start evm ∧ evm.running = true ∧
    step TARGET_FORK evm = .ok (.child sender sent resume)

/-- With enough gas and a covered `wad`, the withdrawal makes its payment, and the payment alone
decides the outcome, if the state knows the code that it runs. The withdrawal returns no data in
either case. -/
theorem withdraw_pays {msg : Msg} {before : TransactionState} {wad : U256} (sub : Substate)
    (calls : CallsWeth msg) (account : before.getAccountOptional WETH ≠ none)
    (known : ∃ receiver, Receives msg.txEnv before msg.caller receiver)
    (action : decode msg.calldata = .withdraw wad) (value : msg.value = 0)
    (dynamic : msg.isStatic = false) (covered : wad ≤ balanceOf before msg.caller)
    (runnable : Runnable 82278 msg before) :
    (etherHeld before < wad.toNat ∨ STACK_DEPTH_LIMIT ≤ msg.depth →
      ∃ ended, Ends msg before sub ended ∧ Reverts before ended) ∧
    (wad.toNat ≤ etherHeld before → msg.depth < STACK_DEPTH_LIMIT →
      ∃ sender receiver,
        SendsOut (startFrame msg before sub (GasMeter.start msg.gas msg.reservoir)) sender
          (payment msg wad PAYMENT_GAS receiver) ∧
        SetsStorage (debit msg.caller wad (storeOf before)) before sender.state ∧
        Receives msg.txEnv before msg.caller receiver ∧
        ∀ paid, Ends (payment msg wad PAYMENT_GAS receiver) sender.state sender.substate.child paid →
          ∃ ended, Ends msg before sub ended ∧
            (paid.error = none → ended.error = none) ∧
            (paid.error ≠ none → Reverts before ended) ∧ ended.output = .empty) := by
  obtain ⟨entry, entrySub, entered⟩ := entered_of_funded sub runnable.funded runnable.supply
  obtain ⟨rfl, rfl⟩ := entered_of_noValue value entered
  have h := follows calls entry entrySub (GasMeter.start msg.gas msg.reservoir)
  rw [action, act_withdraw value covered dynamic] at h
  have full : ¬Short true 82278
      (startFrame msg entry entrySub (GasMeter.start msg.gas msg.reservoir)) := by
    rintro ⟨short | none, -⟩
    · exact Nat.not_lt.mpr runnable.enough short
    · exact account none.2
  obtain ⟨mid, comes, running, -, cases⟩ := h.resolve_left full
  rw [masked_caller] at cases
  have held : etherHeld mid.state = etherHeld entry := etherHeld_same comes.state
  obtain ⟨some, receives⟩ := known
  have receives' : Receives msg.txEnv mid.state msg.caller some :=
    (receives_same comes.state).mpr receives
  obtain ⟨within, toMid⟩ := run_from (runChild := processRunner TARGET_FORK msg.gas) comes.path
    (Nat.le_refl _)
  rcases cases with ⟨-, none⟩ | ⟨why, after, eq, comes', enough, f⟩ |
    ⟨rich, shallow, sender, receiver, sent, resume, eq, receives, -, -, enough, state, sub', after⟩
  · exact (none ⟨some, receives'⟩).elim
  · constructor
    · intro _
      obtain ⟨last, run, error, -⟩ := Follows.enough (act := .revert)
        (runChild := processRunner TARGET_FORK msg.gas) f (enough runnable.enough)
        (fun h => by cases h) (gasHeld_le_of_measure_lt (step_decreases TARGET_FORK running eq) |>.trans
          within)
      obtain ⟨ended, ends, reverts, -⟩ := reverts_of_run calls entered (last := last) (by
        show runFrame _ _ _ _ _ _ = _
        rw [toMid, runFrame_of_step_eq_next running eq]
        exact run) error
      exact ⟨ended, ends, reverts⟩
    · intro rich shallow
      rw [held] at why
      rcases why with poor | deep
      · exact absurd rich (Nat.not_le.mpr poor)
      · exact absurd shallow (Nat.not_lt.mpr deep)
  · constructor
    · rw [← held]
      rintro (poor | deep)
      · exact absurd rich (Nat.not_le.mpr poor)
      · exact absurd shallow (Nat.not_lt.mpr deep)
    · intro _ _
      obtain ⟨rfl, restGas⟩ := enough runnable.enough
      have sentEq : paymentTo msg msg.caller wad PAYMENT_GAS receiver =
          payment msg wad PAYMENT_GAS receiver := paymentTo_caller dynamic ..
      change step TARGET_FORK mid = .ok (.child sender (paymentTo msg msg.caller wad PAYMENT_GAS
        receiver) resume) at eq
      rw [sentEq] at eq
      refine ⟨sender, receiver, ⟨mid, resume, comes.path, running, eq⟩, state,
        (receives_same comes.state).mp receives, fun paid ends => ?_⟩
      obtain ⟨used, ran⟩ := ends
      have lt := Nat.lt_of_lt_of_le (step_decreases TARGET_FORK running eq).1 within
      have ran' : processRunner TARGET_FORK msg.gas sender (payment msg wad PAYMENT_GAS receiver)
          lt = .ok ⟨paid, used⟩ := ran
      obtain ⟨after, resumed, -, -, stateEq, -, gasEq, f⟩ := after paid
      have within' : GasMeter.gasHeld after.gas ≤ msg.gas := Nat.le_trans
        (gasHeld_le_of_measure_lt ((step_decreases TARGET_FORK running eq).2 paid after used
          resumed)) within
      have runEq : runs msg entry entrySub = runFrame (step TARGET_FORK)
          (step_decreases TARGET_FORK) msg.gas (processRunner TARGET_FORK msg.gas) after
          within' := by
        unfold runs
        rw [toMid, runFrame_of_step_eq_child running eq lt ran' resumed]
      have gas : 1489 ≤ after.gas := by
        rw [gasEq]
        exact Nat.le_trans restGas (Nat.le_add_right _ _)
      cases error : paid.error with
      | none =>
        rw [error] at f
        obtain ⟨last, run, ok, -, output⟩ := Follows.enough (act := .done false (storeOf paid.state)
          [withdrawalEvent msg.caller wad] .empty) (runChild := processRunner TARGET_FORK msg.gas)
          f gas (fun h => by cases h) within'
        refine ⟨last, (ends_iff calls.2).mpr ⟨entry, entrySub, last, entered, runEq.trans run, ?_⟩,
          fun _ => ok, fun h => absurd rfl h, output⟩
        exact (rollbackOnError_of_error_eq_none ok).symm
      | some e =>
        rw [error] at f
        obtain ⟨last, run, reverted, output⟩ := Follows.enough (act := .revert)
          (runChild := processRunner TARGET_FORK msg.gas) f gas (fun h => by cases h) within'
        obtain ⟨ended, ends, reverts, same⟩ :=
          reverts_of_run calls entered (runEq.trans run) reverted
        exact ⟨ended, ends, fun h => (by cases h), fun _ => reverts, same.trans output⟩

/-- The same, without the frame that sends the payment. -/
theorem withdraw_follows {msg : Msg} {before : TransactionState} {wad : U256} (sub : Substate)
    (calls : CallsWeth msg) (account : before.getAccountOptional WETH ≠ none)
    (known : ∃ receiver, Receives msg.txEnv before msg.caller receiver)
    (action : decode msg.calldata = .withdraw wad) (value : msg.value = 0)
    (dynamic : msg.isStatic = false) (covered : wad ≤ balanceOf before msg.caller)
    (runnable : Runnable 82278 msg before) :
    (etherHeld before < wad.toNat ∨ STACK_DEPTH_LIMIT ≤ msg.depth →
      ∃ ended, Ends msg before sub ended ∧ Reverts before ended) ∧
    (wad.toNat ≤ etherHeld before → msg.depth < STACK_DEPTH_LIMIT →
      ∃ debited paymentSub receiver,
        SetsStorage (debit msg.caller wad (storeOf before)) before debited ∧
        Receives msg.txEnv before msg.caller receiver ∧ paymentSub.logs = #[] ∧
        ∀ paid, Ends (payment msg wad PAYMENT_GAS receiver) debited paymentSub paid →
          ∃ ended, Ends msg before sub ended ∧
            (paid.error = none → ended.error = none) ∧
            (paid.error ≠ none → Reverts before ended) ∧ ended.output = .empty) :=
  have h := withdraw_pays sub calls account known action value dynamic covered runnable
  ⟨h.1, fun rich shallow =>
    let ⟨sender, receiver, _, state, receives, h⟩ := h.2 rich shallow
    ⟨sender.state, sender.substate.child, receiver, state, receives, rfl, h⟩⟩

/-- **F-3**, with enough gas and a covered `wad`, the payment alone decides the outcome. -/
theorem f3_withdraw_follows_payment_holds : f3_withdraw_follows_payment :=
  ⟨82278, affordable, fun msg _ sub _ calls deployed codes action value dynamic covered runnable =>
    have h := withdraw_follows sub calls (account_of_deployed deployed)
      (receives_exists codes msg.txEnv msg.caller) action value dynamic covered runnable
    ⟨h.1, fun rich shallow =>
      let ⟨debited, paymentSub, receiver, state, receives, logs, h⟩ := h.2 rich shallow
      ⟨debited, paymentSub, receiver, state, receives, logs, fun paid ends =>
        let ⟨ended, ends, succeeds, reverts, _⟩ := h paid ends
        ⟨ended, ends, succeeds, reverts⟩⟩⟩⟩

end Weth9Verify.Proofs.Exec
