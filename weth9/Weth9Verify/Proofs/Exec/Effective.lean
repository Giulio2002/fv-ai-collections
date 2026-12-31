import Weth9Verify.Proofs.Exec.Invariants

/-!
# The calls that take effect (`Weth9Verify.Proofs.Exec.Effective`)

The ledger after a run is the ledger before it, changed by exactly the calls to WETH9 that succeed and are not
rolled back. I-3, I-4 and the second sentence of I-7 follow from it for every admissible run.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (Address U256 toAddressMasked)
open EthLib.Execution.Blocks (Log)
open EthLib.Execution.Evm EthLib.Execution.Evm.Logic EthLib.Execution.State
open EthLib.Execution.Transactions (HasCodes)
open Weth9Verify.Evm Weth9Verify.Code.Weth9 Weth9Verify.Spec.Weth9 Weth9Verify.Spec.System

/-- The calls, one after the other, take the ledger from `σ` to `τ`. Each starts from the ledger that the ones before
it left, has passed the checks of its function, and has exactly the effect of its function. -/
def EffectChain : List Frame → Store → Store → Prop
  | [], σ, τ => τ = σ
  | evm :: rest, σ, τ => storeOf evm.state = σ ∧ Allowed evm.message σ (decode evm.message.calldata) ∧
      EffectChain rest (effect evm.message σ (decode evm.message.calldata)) τ

variable {users : List Address} {E : Frame → Prop} {X : Prop} {start : Start} {ended last : Frame}
  {calls : List Frame} {msg : Msg}

theorem EffectChain.append {xs ys : List Frame} : ∀ {σ τ υ : Store}, EffectChain xs σ τ → EffectChain ys τ υ →
    EffectChain (xs ++ ys) σ υ := by
  induction xs with
  | nil => intro σ τ υ h k; cases h; exact k
  | cons evm rest ih => intro σ τ υ h k; exact ⟨h.1, h.2.1, ih h.2.2 k⟩

/-! ## Every run that ends has such a list, and the list has only calls of the run -/

theorem _root_.Weth9Verify.Spec.System.Effective.ran (h : Effective start ended calls) : Ran start ended := by
  induction h with
  | stopped evm h => exact ⟨_, .stopped evm h⟩
  | halt running h notAborts => exact ⟨_, .halt running h notAborts⟩
  | next running h _ ih => exact ⟨_, .next running h ih.choose_spec⟩
  | child running h _ resumed _ run tail => exact ⟨_, .child running h run.choose_spec resumed tail.choose_spec⟩
  | failedResume running h _ resumed quiet run => exact ⟨_, .failedResume running h run.choose_spec resumed quiet⟩
  | body selected _ ih => exact ⟨_, .bodyFrame selected ih.choose_spec⟩
  | precompile _ ran => exact ran
  | callFails entered _ block _ ih | call entered _ block _ ih => exact ⟨_, .call entered ih.choose_spec block⟩
  | createFails preparation _ deposit error ih =>
    rcases depositCode_cases_error deposit with ⟨rolled, -⟩ | ⟨-, ok, -, -⟩
    · exact ⟨_, .createRollback preparation ih.choose_spec deposit rolled
        ((call_kept ih).2.trans (blockState_prepareCreation preparation))⟩
    · exact absurd ok error
  | create preparation _ deposit ok ih =>
    rcases depositCode_cases_error deposit with ⟨-, error⟩ | ⟨-, -, -, kept⟩
    · exact absurd ok error
    · exact ⟨_, .createKeep preparation ih.choose_spec deposit kept⟩

theorem effective_of_run {log : BurnLog} (h : RunBurns TARGET_FORK Nat start ended log) :
    ∃ calls, Effective start ended calls := by
  induction h with
  | stopped evm h => exact ⟨_, .stopped evm h⟩
  | halt running h notAborts => exact ⟨_, .halt running h notAborts⟩
  | next running h _ ih => exact ⟨_, .next running h ih.choose_spec⟩
  | child running h _ resumed _ run tail => exact ⟨_, .child running h run.choose_spec resumed tail.choose_spec⟩
  | failedResume running h _ resumed quiet run => exact ⟨_, .failedResume running h run.choose_spec resumed quiet⟩
  | bodyFrame selected _ ih => exact ⟨_, .body selected ih.choose_spec⟩
  | skipPrecompile evm _ selected skip => exact ⟨_, .precompile selected ⟨_, .skipPrecompile evm _ selected skip⟩⟩
  | precompile selected enabled h => exact ⟨_, .precompile selected ⟨_, .precompile selected enabled h⟩⟩
  | @call _ _ _ _ _ _ last _ entered _ block ih =>
    by_cases ok : last.error = none
    · exact ⟨_, .call entered ih.choose_spec block ok⟩
    · exact ⟨_, .callFails entered ih.choose_spec block ok⟩
  | @createRollback _ _ _ _ _ _ after _ preparation _ deposit _ _ ih
  | @createKeep _ _ _ _ _ _ after _ preparation _ deposit _ ih =>
    by_cases ok : after.error = none
    · exact ⟨_, .create preparation ih.choose_spec deposit ok⟩
    · exact ⟨_, .createFails preparation ih.choose_spec deposit ok⟩

theorem _root_.Weth9Verify.Spec.System.Effective.enters (h : Effective start ended calls) : ∀ evm ∈ calls, Hits start evm ∧ IsStart evm := by
  induction h with
  | stopped | halt | failedResume | precompile | callFails | createFails => exact fun _ mem => by cases mem
  | next running h _ ih => exact fun evm mem => ⟨.next running h (ih evm mem).1, (ih evm mem).2⟩
  | child running h run resumed _ inner rest =>
    intro evm mem
    rcases List.mem_append.mp mem with mem | mem
    · exact ⟨.childRun running h (inner evm mem).1, (inner evm mem).2⟩
    · exact ⟨.childTail running h run.ran.choose_spec resumed (rest evm mem).1, (rest evm mem).2⟩
  | body selected _ ih => exact fun evm mem => ⟨.body selected (ih evm mem).1, (ih evm mem).2⟩
  | @call message _ _ _ _ _ _ _ entered _ _ _ ih =>
    intro evm mem
    by_cases here : message.currentTarget = WETH ∧ precompileAddress TARGET_FORK message = none
    · rw [ite_eq_left here] at mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨.call entered (.body here.2 (.here _)), here.1, rfl⟩
      · exact ⟨.call entered (ih evm mem).1, (ih evm mem).2⟩
    · rw [ite_eq_right here] at mem
      exact ⟨.call entered (ih evm mem).1, (ih evm mem).2⟩
  | create preparation _ _ _ ih => exact fun evm mem => ⟨.create preparation (ih evm mem).1, (ih evm mem).2⟩

/-! ## A frame of WETH9 sends only its payment -/

theorem _root_.Weth9Verify.Spec.System.Effective.along {a b : Frame} (path : Reaches (Step TARGET_FORK) a b) (run : Effective (.frame a) last calls) :
    Effective (.frame b) last calls := by
  induction path with
  | refl => exact run
  | step first _ ih =>
    refine ih ?_
    cases first with
    | next running h =>
      cases run with
      | stopped _ stopped => rw [running] at stopped; cases stopped
      | next _ h' tail => rw [h] at h'; cases h'; exact tail
      | halt _ h' | child _ h' | failedResume _ h' => rw [h] at h'; cases h'
    | halt running h =>
      cases run with
      | stopped _ stopped => rw [running] at stopped; cases stopped
      | halt _ h' => rw [h] at h'; cases h'; exact .stopped _ rfl
      | next _ h' | child _ h' | failedResume _ h' => rw [h] at h'; cases h'

theorem _root_.Weth9Verify.Spec.System.Effective.silent {bound : Nat} (run : Effective start last calls) : ∀ evm, start = .frame evm →
    (∀ mid sender sent resume, Reaches (StepBy TARGET_FORK bound (certRunner bound)) evm mid → mid.running = true →
      step TARGET_FORK mid ≠ .ok (.child sender sent resume)) → calls = [] := by
  induction run with
  | stopped | halt | failedResume => intro _ he _; cases he; rfl
  | next running h _ ih =>
    intro _ he quiet; cases he
    exact ih _ rfl fun mid sender sent resume path =>
      quiet mid sender sent resume (.step (.step (.next running h)) path)
  | child running h => intro _ he quiet; cases he; exact absurd h (quiet _ _ _ _ (.refl _) running)
  | _ => intro _ he; cases he

theorem _root_.Weth9Verify.Spec.System.Effective.loop {evm : Frame} (run : Effective (.frame evm) last calls) :
    runFrame (step TARGET_FORK) (step_decreases TARGET_FORK) (GasMeter.gasHeld evm.gas)
      (certRunner (GasMeter.gasHeld evm.gas)) evm (Nat.le_refl _) = .ok last :=
  run_of_cert run.ran.choose_spec _ rfl _

theorem paid_calls {wrote writes w : Bool} {store : Store} {logs : List Log} {dst value : U256} {rest c : Nat}
    {next : U256 → Store → U256 → Act} {first : Frame}
    (h : Follows (.pay wrote store logs dst value rest writes next) w c first)
    (reverts : ∀ σ wei, next 0 σ wei = .revert) (silent : ∀ flag σ wei, (next flag σ wei).Silent)
    (run : Effective (.frame first) last calls) (ok : last.error = none) :
    ∃ mid sender receiver gas paid resume after, Reaches (Step TARGET_FORK) first mid ∧ mid.running = true ∧
      step TARGET_FORK mid =
        .ok (.child sender (paymentTo first.message (toAddressMasked dst) value gas receiver) resume) ∧
      SetsStorage store first.state sender.state ∧
      Effective (BurnStart.child sender (paymentTo first.message (toAddressMasked dst) value gas receiver)) paid
        calls ∧ after.state = paid.state ∧ Effective (.frame after) last [] ∧
      Follows (next 1 (storeOf paid.state) (weiOf paid.state)) writes rest after := by
  rcases h with ⟨-, stuck⟩ | ⟨mid, comes, running, -, cases⟩
  · exact absurd ok (stuck.run run.loop)
  have tail := run.along comes.path
  rcases cases with ⟨fails, -⟩ | ⟨-, after, eq, -, -, f⟩ |
    ⟨-, -, sender, receiver, gas, resume, eq, -, -, -, -, state, -, after⟩
  · exact absurd ok (StepFails.run running fails tail.loop)
  · rw [reverts] at f
    exact (f.success (tail.along (.single (.next running eq))).loop ok).elim
  · cases tail with
    | stopped _ stopped => rw [running] at stopped; cases stopped
    | halt _ h' | next _ h' => rw [eq] at h'; cases h'
    | failedResume _ h' _ failed =>
      rw [eq] at h'; cases h'
      obtain ⟨_, resumed, -⟩ := after _
      rw [resumed] at failed; cases failed
    | @child _ _ paid after' _ _ _ inner rest' _ h' inside resumed tail =>
      rw [eq] at h'; cases h'
      obtain ⟨_, resumed', -, -, same, -, -, f⟩ := after paid
      rw [resumed'] at resumed; cases resumed
      have none : rest' = [] := tail.silent (bound := GasMeter.gasHeld after'.gas) _ rfl
        fun mid sender sent resume path running sends => f.silent (silent ..) path running sends
      subst none
      rw [List.append_nil]
      have succeeded : paid.error = none := by
        cases error : paid.error with
        | none => rfl
        | some e =>
          rw [error] at f
          have f' : Follows (next 0 (storeOf paid.state) (weiOf paid.state)) writes rest after' := f
          rw [reverts] at f'
          exact (f'.success tail.loop ok).elim
      rw [succeeded] at f
      exact ⟨mid, sender, receiver, gas, paid, resume, after', comes.path, running, eq, state, inside, same, tail,
        f⟩

/-! ## The induction on the depth, as in `Runs.lean` -/

def CallChain (users : List Address) (E : Frame → Prop) (X : Prop) (msg : Msg) : Prop :=
  ∀ state sub meter ended calls out, Effective (.call msg state sub meter) ended calls → Ready users msg state out →
    ReachesAll (Fine users E X) (.call msg state sub meter) → EffectChain calls (storeOf state) (storeOf ended.state)

def CreationChain (users : List Address) (E : Frame → Prop) (X : Prop) (msg : Msg) : Prop :=
  ∀ state sub meter ended calls, msg.target = none → Effective (.create msg state sub meter) ended calls →
    Ready users msg state 0 → ReachesAll (Fine users E X) (.create msg state sub meter) →
    EffectChain calls (storeOf state) (storeOf ended.state)

theorem child_chain {evm caller child : Frame} {resume : Frame → Except EvmError Frame} {out : Nat}
    (deeper : Deeper (fun msg => CallChain users E X msg ∧ CreationChain users E X msg) evm.message.depth)
    (h : step TARGET_FORK evm = .ok (.child caller msg resume)) (ready : Ready users msg caller.state out)
    (zero : msg.target = none → out = 0) (run : Effective (BurnStart.child caller msg) child calls)
    (fine : ReachesAll (Fine users E X) (BurnStart.child caller msg)) :
    EffectChain calls (storeOf caller.state) (storeOf child.state) := by
  have below := deeper msg (by rw [depth_of_step_eq_child h]; exact Nat.lt_succ_self _) (depth_le_of_step_eq_child h)
  by_cases target : msg.target = none
  · rw [BurnStart.child_eq_create target] at run fine
    exact below.2 _ _ _ _ _ target run (zero target ▸ ready) fine
  · rw [BurnStart.child_eq_call target] at run fine
    exact below.1 _ _ _ _ _ _ run ready fine

theorem foreign_chain (apart : SlotsApart users) (h : Effective start ended calls) : ∀ evm, start = .frame evm →
    Deeper (fun msg => CallChain users E X msg ∧ CreationChain users E X msg) evm.message.depth →
    evm.message.currentTarget ≠ WETH → evm.message.txEnv.precompiles = some →
    Deployed evm.state → Solvent users evm.state → ReachesAll (Fine users E X) (.frame evm) →
    EffectChain calls (storeOf evm.state) (storeOf ended.state) := by
  induction h with
  | stopped | halt | failedResume => intro _ he _ _ _ _ _ _; cases he; exact rfl
  | @next evm after ended calls running h _ ih =>
    intro e he deeper away plain deployed solvent fine
    cases he
    obtain ⟨message, kept, -⟩ := foreign_next away running deployed h
    have solvent' : Solvent users after.state := by
      unfold Solvent at solvent ⊢
      rw [totalBalance_eq] at solvent ⊢
      rw [kept.store]
      exact Nat.le_trans solvent kept.ether
    have chain := ih after rfl (by rw [message]; exact deeper) (by rw [message]; exact away)
      (by rw [message]; exact plain) kept.deployed solvent' fun r hr => fine r (.next running h hr)
    rwa [kept.store] at chain
  | @child evm caller child after ended message resume inner rest running h run resumed _ _ ih =>
    intro e he deeper away plain deployed solvent fine
    cases he
    obtain ⟨same, ready⟩ := child_ready away plain deployed solvent h
    have fine' : ReachesAll (Fine users E X) (BurnStart.child caller message) :=
      fun r hr => fine r (.childRun running h hr)
    obtain ⟨deployed', flows⟩ := child_flow (fun message _ _ => every_message apart message) h ready run.ran fine'
    obtain ⟨message', state⟩ := resumed_state h resumed
    have first := child_chain deeper h ready (fun _ => rfl) run fine'
    rw [same.store] at first
    have second := ih after rfl (by rw [message']; exact deeper) (by rw [message']; exact away)
      (by rw [message']; exact plain) (by rw [state]; exact deployed')
      (by rw [state]; exact flows.solvent (by have := ready.solvent; omega))
      fun r hr => fine r (.childTail running h run.ran.choose_spec resumed hr)
    rw [state] at second
    exact first.append second
  | _ => intro _ he; cases he

theorem weth_chain (apart : SlotsApart users) {entry : TransactionState} {sub : Substate} {meter : Nat}
    (deeper : Deeper (fun msg => CallChain users E X msg ∧ CreationChain users E X msg) msg.depth)
    (weth : CallsWeth msg) (other : msg.caller ≠ WETH) (deployed : Deployed entry)
    (solvent : totalBalance users entry + msg.value.toNat ≤ etherHeld entry)
    (run : Effective (.frame (startFrame msg entry sub meter)) last calls)
    (fine : ReachesAll (Fine users E X) (.frame (startFrame msg entry sub meter))) (ok : last.error = none) :
    Allowed msg (storeOf entry) (decode msg.calldata) ∧
      EffectChain calls (effect msg (storeOf entry) (decode msg.calldata)) (storeOf last.state) := by
  by_cases action : ∃ wad, decode msg.calldata = .withdraw wad
  · obtain ⟨wad, action⟩ := action
    have h := follows weth entry sub meter
    rw [action] at h ⊢
    simp only [act] at h
    split at h
    · exact (h.success run.loop ok).elim
    rename_i value
    split at h
    · exact (h.success run.loop ok).elim
    rename_i covered
    split at h
    · exact (h.success run.loop ok).elim
    rename_i dynamic
    have dynamic : msg.isStatic = false := by simpa using dynamic
    have covered : wad ≤ storeOf entry (balanceSlot msg.caller) := BitVec.not_lt.mp covered
    obtain ⟨mid, sender, receiver, gas, paid, resume, after, path, running, sent, state, inside, same, tail, f⟩ :=
      paid_calls h (fun _ _ => rfl) (fun flag _ _ => by split <;> trivial) run ok
    obtain ⟨comes, -, -⟩ := f.success tail.loop ok
    have sentEq : paymentTo (startFrame msg entry sub meter).message (toAddressMasked msg.caller.toU256) wad gas
        receiver = payment msg wad gas receiver := by rw [masked_caller]; exact paymentTo_caller dynamic ..
    rw [sentEq] at sent inside
    refine ⟨⟨fun _ => Decidable.not_not.mp value, fun _ h => by cases h; exact covered, nofun, nofun⟩, ?_⟩
    have debited : total users (debit msg.caller wad (storeOf entry)) + wad.toNat = total users (storeOf entry) :=
      total_debit apart ((fine _ (.here _)).users weth.2.currentTarget).1 covered
    have first : mid.message = msg :=
      message_of_reaches (bound := meter) (runChild := certRunner meter) (path.mono .step)
    have reached := hits_of_reaches (bound := meter) (path.mono .step) running
    have chain := child_chain (evm := mid) (by rw [first]; exact deeper) sent
      (payment_ready weth.2.precompiles other (deployed_same state deployed) (by
        rw [totalBalance_eq] at solvent ⊢
        rw [etherHeld_same state, SetsStorage.store state]
        show total users (debit msg.caller wad (storeOf entry)) + wad.toNat ≤ etherHeld entry
        omega)) (fun none => by cases none) inside fun r hr => fine r (reached.trans (.childRun running sent hr))
    rw [SetsStorage.store state] at chain
    rw [SetsStorage.store comes.state]
    exact chain
  · have other' : ∀ wad, decode msg.calldata ≠ .withdraw wad := fun wad h => action ⟨wad, h⟩
    obtain ⟨allowed, state⟩ := call_success weth other' run.loop ok
    have none : calls = [] := run.silent (bound := meter) _ rfl fun mid sender sent resume path running sends => by
      obtain ⟨wad, _, _, is, -⟩ := i5_debits_before_paying_holds _ _ _ _ _ _ _ _ _ _ weth path running sends
      exact other' wad is
    subst none
    exact ⟨allowed, SetsStorage.store state⟩

theorem call_chain (apart : SlotsApart users) (msg : Msg)
    (deeper : Deeper (fun msg => CallChain users E X msg ∧ CreationChain users E X msg) msg.depth) :
    CallChain users E X msg := by
  intro state sub meter ended calls out run ready fine
  cases run with
  | @callFails _ _ _ _ _ _ last _ entered run block error =>
    rcases rollbackOnError_cases state last with ⟨-, eq⟩ | ⟨ok, -⟩
    · rw [eq]
      exact (SameWeth.of_outside (TransactionState.sameOutside_restoreTxState block) List.not_mem_nil).store
    · exact absurd ok error
  | @call _ _ entry _ entrySub _ last inner entered run block ok =>
    obtain ⟨deployed, store, ether⟩ := ready.entered entered
    rw [rollbackOnError_of_error_eq_none ok]
    have solvent := ready.solvent
    have solvent' : totalBalance users entry + arriving msg ≤ etherHeld entry := by
      rw [totalBalance_eq] at solvent ⊢
      rw [store]
      omega
    unfold arriving at solvent'
    by_cases here : msg.currentTarget = WETH
    · obtain ⟨weth, other⟩ := ready.ordinary here
      have selected := noPrecompile weth.2
      rw [ite_eq_left here] at solvent'
      rw [ite_eq_left ⟨here, selected⟩]
      cases run with
      | precompile selected' => exact absurd (selected'.symm.trans selected) (by simp)
      | body _ run =>
        obtain ⟨allowed, chain⟩ := weth_chain apart deeper weth other deployed solvent' run
          (fun r hr => fine r (.call entered (.body selected hr))) ok
        rw [store] at allowed chain
        exact ⟨store, allowed, chain⟩
    · rw [ite_eq_right here] at solvent'
      rw [ite_eq_right fun both => here both.1]
      cases run with
      | precompile selected ran =>
        obtain ⟨log, ran⟩ := ran
        cases ran with
        | bodyFrame selected' => rw [selected] at selected'; cases selected'
        | skipPrecompile => exact store
        | precompile _ _ h =>
          exact (SameWeth.of_outside (staticStep_runPrecompile h).state List.not_mem_nil).store.trans store
      | body selected run =>
        rw [← store]
        exact foreign_chain apart run _ rfl deeper here ready.precompiles deployed solvent'
          fun r hr => fine r (.call entered (.body selected hr))

theorem creation_chain (onCall : CallChain users E X msg) : CreationChain users E X msg := by
  intro state sub meter ended calls target run ready fine
  have away : msg.currentTarget ≠ WETH := fun here => by
    rw [(ready.ordinary here).1.2.target] at target
    cases target
  cases run with
  | createFails preparation run deposit error =>
    rcases depositCode_cases_error deposit with ⟨rolled, -⟩ | ⟨-, ok, -, -⟩
    · rw [rolled]
      exact (SameWeth.of_outside (TransactionState.sameOutside_restoreTxState
        ((call_kept run.ran).2.trans (blockState_prepareCreation preparation))) List.not_mem_nil).store
    · exact absurd ok error
  | create preparation run deposit ok =>
    rcases depositCode_cases_error deposit with ⟨-, error⟩ | ⟨-, -, -, kept⟩
    · exact absurd ok error
    obtain ⟨same, ready'⟩ := ready.prepared target preparation
    have chain := onCall _ _ _ _ _ 0 run ready' fun r hr => fine r (.create preparation hr)
    rw [same.store] at chain
    rcases kept with eq | coded
    · rwa [eq]
    · rw [(call_kept run.ran).1] at coded
      rwa [(SameWeth.of_outside (TransactionState.sameOutside_setCode coded) (by simpa using Ne.symm away)).store]

/-! ## The result -/

/-- The ledger after an admissible run is the ledger before it, changed by exactly the calls to WETH9 that succeed and
are not rolled back, each once, in the order in which they start, and each by exactly the effect of its function. -/
theorem ledger_is_the_effective_calls {run : Launch} (admissible : Admissible users run) (ends : run.EndsIn ended) :
    (∃ calls, Effective run.start ended calls) ∧ ∀ calls, Effective run.start ended calls →
      (∀ evm ∈ calls, run.EntersWeth evm) ∧ EffectChain calls (storeOf run.before) (storeOf ended.state) := by
  refine ⟨effective_of_run (ran_of_endsIn ends).choose_spec, fun calls list => ⟨list.enters, ?_⟩⟩
  have ready := ready_of_admissible admissible
  have fine := fine_of_admissible admissible
  obtain ⟨onCall, onCreation⟩ := depth_induction (P := fun msg =>
      CallChain users run.EntersWeth (Forced run) msg ∧ CreationChain users run.EntersWeth (Forced run) msg)
    (fun msg deeper => have onCall := call_chain admissible.2.2.2.1 msg deeper; ⟨onCall, creation_chain onCall⟩)
    run.msg
  unfold Launch.start at list fine
  cases target : run.msg.target with
  | some _ => rw [target] at list fine; exact onCall _ _ _ _ _ 0 list ready fine
  | none => rw [target] at list fine; exact onCreation _ _ _ _ _ target list ready fine

theorem EffectChain.changes (apart : SlotsApart users) : ∀ {σ τ : Store}, EffectChain calls σ τ → (∀ evm ∈ calls,
      Involves users evm.message ∧ total users (storeOf evm.state) + evm.message.value.toNat < 2 ^ 256) →
    Changes users (· ∈ calls) σ τ := by
  induction calls with
  | nil => intro σ τ h _; cases h; exact .refl _ _ _
  | cons evm rest ih =>
    intro σ τ ⟨store, allowed, tail⟩ fits
    obtain ⟨involves, room⟩ := fits evm List.mem_cons_self
    rw [store] at room
    exact (effect_changes (E := (· ∈ evm :: rest)) apart involves allowed room rfl store List.mem_cons_self).trans
      ((ih tail fun evm mem => fits evm (List.mem_cons_of_mem _ mem)).mono fun _ mem => List.mem_cons_of_mem _ mem)

/-- I-3 and I-4 with these calls instead of all calls that start. So a balance falls only by a call that succeeded, was
not rolled back, and may debit it (field `debit` of `Changes`). -/
theorem changes_need_effective_calls {run : Launch} (admissible : Admissible users run) (ends : run.EndsIn ended)
    (list : Effective run.start ended calls) :
    Changes users (· ∈ calls) (storeOf run.before) (storeOf ended.state) := by
  obtain ⟨enters, chain⟩ := (ledger_is_the_effective_calls admissible ends).2 calls list
  refine chain.changes admissible.2.2.2.1 fun evm mem => ?_
  have enters := enters evm mem
  have solvent := (run_visits admissible enters.1).start enters.2
  rw [totalBalance_eq] at solvent
  have small := etherHeld_lt evm.state
  exact ⟨admissible.2.2.2.2.users evm enters.1 enters.2.1, by omega⟩

/-- The same chain in the words of `Spec/`. -/
theorem EffectChain.chain {calls : List Frame} : ∀ {σ τ : Store}, EffectChain calls σ τ → Chain calls σ τ := by
  induction calls with
  | nil => exact fun h => h
  | cons evm rest ih =>
    intro σ τ ⟨store, ⟨value, withdraw, transfer, transferFrom⟩, tail⟩
    refine ⟨store, _, ih tail, ?_⟩
    generalize decode evm.message.calldata = action at value withdraw transfer transferFrom ⊢
    cases action with
    | deposit => rfl
    | withdraw wad => exact ⟨value nofun, withdraw _ rfl, rfl⟩
    | approve => exact ⟨value nofun, rfl⟩
    | transferFrom => exact ⟨value nofun, transferFrom _ _ _ rfl, rfl⟩
    | transfer => exact ⟨value nofun, transfer _ _ rfl, rfl⟩
    | _ => exact ⟨value nofun, rfl⟩

/-! ## I-3, I-4 and I-7 -/

/-- The ledger after a run is the ledger before it, changed by exactly the calls that take effect. -/
theorem ledger_is_trace_holds {users : List Address} {run : Launch} {ended : Frame}
    (admissible : Admissible users run) (ends : run.EndsIn ended) :
    ∃ calls, Effective run.start ended calls ∧ Chain calls (storeOf run.before) (storeOf ended.state) :=
  let ⟨⟨calls, list⟩, all⟩ := ledger_is_the_effective_calls admissible ends
  ⟨calls, list, (all calls list).2.chain⟩

/-- **I-3**. If a balance falls, a call that may debit it took effect. -/
theorem i3_no_unauthorised_debit_holds : i3_no_unauthorised_debit := by
  intro users run ended owner admissible ends mem
  obtain ⟨calls, list⟩ := (ledger_is_the_effective_calls admissible ends).1
  exact ⟨calls, list, (changes_need_effective_calls admissible ends list).debit owner mem⟩

/-- **I-4**, for any run. -/
theorem i4_allowance_integrity_holds : i4_allowance_integrity := by
  intro users run ended owner spender admissible ends ho hs
  obtain ⟨calls, list⟩ := (ledger_is_the_effective_calls admissible ends).1
  exact ⟨calls, list, (changes_need_effective_calls admissible ends list).allowance owner ho spender hs⟩

/-- If no call that may debit `owner` takes effect, its balance does not fall. -/
theorem balance_kept {users : List Address} {run : Launch} {ended : Frame} {owner : Address}
    (admissible : Admissible users run) (ends : run.EndsIn ended) (mem : owner ∈ users) :
    ∃ calls, Effective run.start ended calls ∧ ((∀ evm ∈ calls, ¬MayDebit owner evm) →
      balanceOf run.before owner ≤ balanceOf ended.state owner) :=
  let ⟨calls, list, debit⟩ := i3_no_unauthorised_debit_holds _ _ _ owner admissible ends mem
  ⟨calls, list, fun quiet => BitVec.not_lt.mp fun less =>
    let ⟨evm, listed, may⟩ := debit less
    quiet evm listed may⟩

/-- **I-7**, no other account can prevent it. -/
theorem i7_no_lockout_holds : i7_no_lockout := by
  refine ⟨82278, affordable, ?_⟩
  intro users run ended owner wad admissible ends mem covered codes
  obtain ⟨calls, list, kept⟩ := balance_kept admissible ends mem
  refine ⟨calls, list, fun quiet msg sub redeems accepts runnable => ?_⟩
  obtain ⟨deployed, solvent⟩ := i1_solvency_preserved_holds _ _ _ admissible ends
  exact redeem sub (account_of_deployed deployed) solvent mem (BitVec.le_trans covered (kept quiet)) redeems
    (receives_exists (hasCodes_of_endsIn ends codes) msg.txEnv msg.caller) accepts runnable

/-- **I-7**, no other account can prevent it, for every recipient. -/
theorem i7_no_lockout_actual_holds : ∃ minGas, minGas ≤ AFFORDABLE_GAS ∧
    ∀ users run ended owner wad, Admissible users run → run.EndsIn ended →
      owner ∈ users → wad ≤ balanceOf run.before owner → HasCodes run.before →
      ∃ calls, Effective run.start ended calls ∧ ((∀ evm ∈ calls, ¬MayDebit owner evm) →
        ∀ msg sub, Redeems owner wad msg → Runnable minGas msg ended.state →
          PaymentDecides wad msg ended.state sub) := by
  refine ⟨82278, affordable, ?_⟩
  intro users run ended owner wad admissible ends mem covered codes
  obtain ⟨calls, list, kept⟩ := balance_kept admissible ends mem
  refine ⟨calls, list, fun quiet msg sub redeems runnable => ?_⟩
  obtain ⟨deployed, solvent⟩ := i1_solvency_preserved_holds _ _ _ admissible ends
  exact payment_decides sub (account_of_deployed deployed) solvent mem
    (BitVec.le_trans covered (kept quiet)) redeems (hasCodes_of_endsIn ends codes) runnable

end Weth9Verify.Proofs.Exec
