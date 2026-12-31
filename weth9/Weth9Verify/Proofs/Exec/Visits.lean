import Weth9Verify.Proofs.Exec.Runs

/-!
# Every frame of a run (`Weth9Verify.Proofs.Exec.Visits`)

`every_visit` says that WETH9 is solvent in each frame that runs elsewhere, and that the value of a
call has arrived when it starts at WETH9. It holds at any depth, and also in a run that never ends.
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

/-- What holds in each frame of a run. -/
structure Checked (users : List Address) (evm : Frame) : Prop where
  /-- Elsewhere, WETH9 is solvent. -/
  elsewhere : evm.message.currentTarget ≠ WETH → Solvent users evm.state
  /-- At the start of a call to WETH9, the value has arrived and is not credited yet. -/
  start : IsStart evm → totalBalance users evm.state + evm.message.value.toNat ≤ etherHeld evm.state

variable {users : List Address} {E : Frame → Prop} {X : Prop}

/-- Each frame that a call goes through is checked. -/
def CallChecks (users : List Address) (E : Frame → Prop) (X : Prop) (msg : Msg) : Prop :=
  ∀ state sub meter reached out, Hits (.call msg state sub meter) reached →
    Ready users msg state out → ReachesAll (Fine users E X) (.call msg state sub meter) →
    Checked users reached

/-- Each frame that a creation goes through is checked. -/
def CreationChecks (users : List Address) (E : Frame → Prop) (X : Prop) (msg : Msg) : Prop :=
  ∀ state sub meter reached, msg.target = none → Hits (.create msg state sub meter) reached →
    Ready users msg state 0 → ReachesAll (Fine users E X) (.create msg state sub meter) →
    Checked users reached

theorem child_checks {evm caller reached : Frame} {message : Msg}
    {resume : Frame → Except EvmError Frame}
    (deeper : Deeper (fun msg => CallChecks users E X msg ∧ CreationChecks users E X msg)
      evm.message.depth)
    (h : step TARGET_FORK evm = .ok (.child caller message resume)) {out : Nat}
    (ready : Ready users message caller.state out) (zero : message.target = none → out = 0)
    (hits : Hits (BurnStart.child caller message) reached)
    (fine : ReachesAll (Fine users E X) (BurnStart.child caller message)) :
    Checked users reached := by
  have below := deeper message (by rw [depth_of_step_eq_child h]; exact Nat.lt_succ_self _)
    (depth_le_of_step_eq_child h)
  by_cases target : message.target = none
  · rw [BurnStart.child_eq_create target] at hits fine
    exact below.2 _ _ _ _ target hits (zero target ▸ ready) fine
  · rw [BurnStart.child_eq_call target] at hits fine
    exact below.1 _ _ _ _ _ hits ready fine

/-- Each frame that a frame elsewhere leads to is checked. -/
theorem foreign_checks (apart : SlotsApart users) {start : Start} {reached : Frame}
    (h : Hits start reached) : ∀ evm, start = .frame evm →
    Deeper (fun msg => CallChecks users E X msg ∧ CreationChecks users E X msg) evm.message.depth →
    evm.message.currentTarget ≠ WETH → evm.message.txEnv.precompiles = some →
    Deployed evm.state → Solvent users evm.state → ReachesAll (Fine users E X) (.frame evm) →
    Checked users reached := by
  induction h with
  | here evm =>
    intro e he _ away _ _ solvent _
    cases he
    exact ⟨fun _ => solvent, fun start => absurd start.1 away⟩
  | @next evm after reached running h _ ih =>
    intro e he deeper away plain deployed solvent fine
    cases he
    obtain ⟨message, kept, -⟩ := foreign_next away running deployed h
    have solvent' : Solvent users after.state := by
      unfold Solvent at solvent ⊢
      rw [totalBalance_eq] at solvent ⊢
      rw [kept.store]
      exact Nat.le_trans solvent kept.ether
    exact ih after rfl (by rw [message]; exact deeper) (by rw [message]; exact away)
      (by rw [message]; exact plain) kept.deployed solvent' fun r hr => fine r (.next running h hr)
  | @childRun evm caller reached message resume running h run _ =>
    intro e he deeper away plain deployed solvent fine
    cases he
    obtain ⟨-, ready⟩ := child_ready away plain deployed solvent h
    exact child_checks deeper h ready (fun _ => rfl) run fun r hr => fine r (.childRun running h hr)
  | @childTail evm caller child after reached message resume _ running h run resumed _ ih =>
    intro e he deeper away plain deployed solvent fine
    cases he
    obtain ⟨same, ready⟩ := child_ready away plain deployed solvent h
    obtain ⟨deployed', flows⟩ := child_flow (fun message _ _ => every_message apart message) h ready
      ⟨_, run⟩ fun r hr => fine r (.childRun running h hr)
    obtain ⟨message', state⟩ := resumed_state h resumed
    exact ih after rfl (by rw [message']; exact deeper) (by rw [message']; exact away)
      (by rw [message']; exact plain) (by rw [state]; exact deployed')
      (by rw [state]; exact flows.solvent (by have := ready.solvent; omega))
      fun r hr => fine r (.childTail running h run resumed hr)
  | _ => intro _ he; cases he

/-- Each frame that a call to WETH9 leads to is checked. -/
theorem weth_frame_checks (apart : SlotsApart users) {msg : Msg} {entry : TransactionState}
    {sub : Substate} {meter : Nat} {reached : Frame}
    (deeper : Deeper (fun msg => CallChecks users E X msg ∧ CreationChecks users E X msg) msg.depth)
    (calls : CallsWeth msg) (other : msg.caller ≠ WETH) (deployed : Deployed entry)
    (solvent : totalBalance users entry + msg.value.toNat ≤ etherHeld entry)
    (hits : Hits (.frame (startFrame msg entry sub meter)) reached)
    (fine : ReachesAll (Fine users E X) (.frame (startFrame msg entry sub meter))) :
    Checked users reached := by
  rcases split_hits (bound := meter) hits _ rfl (Nat.le_refl _) with
    path | ⟨mid, sender, sent, resume, path, running, h, below⟩
  · -- A frame of this call: only the first one is a start.
    have message := message_of_reaches path
    refine ⟨fun away => absurd (by rw [message]; exact calls.2.currentTarget) away, fun start => ?_⟩
    have pc : reached.pc = 0 := by rw [start.2]; rfl
    have running : reached.running = true := by rw [start.2]; rfl
    obtain rfl := starts_once (by rw [← calls.1]; rfl) path running pc
    exact solvent
  · -- A frame of the payment: the balance of the caller is already reduced.
    obtain ⟨wad, gas, receiver, -, value, covered, -, -, rfl, state⟩ :=
      i5_debits_before_paying_holds _ _ _ _ _ _ _ _ _ _ calls path running h
    have known := (fine _ (.here _)).users calls.2.currentTarget
    have debited : total users (debit msg.caller wad (storeOf entry)) + wad.toNat =
        total users (storeOf entry) := total_debit apart known.1 covered
    have start := message_of_reaches path
    refine child_checks (evm := mid) (by rw [start]; exact deeper) h
      (payment_ready calls.2.precompiles other (deployed_same state deployed) ?_)
      (fun none => by cases none) below
      fun r hr => fine r ((hits_of_reaches path running).trans (.childRun running h hr))
    rw [totalBalance_eq] at solvent ⊢
    rw [etherHeld_same state, SetsStorage.store state]
    show total users (debit msg.caller wad (storeOf entry)) + wad.toNat ≤ _
    omega

theorem call_checks (apart : SlotsApart users) (msg : Msg)
    (deeper : Deeper (fun msg => CallChecks users E X msg ∧ CreationChecks users E X msg)
      msg.depth) : CallChecks users E X msg := by
  intro state sub meter reached out hits ready fine
  cases hits with
  | @call _ _ entry _ entrySub _ _ entered run =>
    obtain ⟨deployed, store, ether⟩ := ready.entered entered
    have solvent := ready.solvent
    have solvent' : totalBalance users entry + arriving msg ≤ etherHeld entry := by
      rw [totalBalance_eq] at solvent ⊢
      rw [store]
      omega
    cases run with
    | body selected run =>
      have fine' : ReachesAll (Fine users E X) (.frame (startFrame msg entry entrySub meter)) :=
        fun r hr => fine r (.call entered (.body selected hr))
      unfold arriving at solvent'
      by_cases here : msg.currentTarget = WETH
      · rw [ite_eq_left here] at solvent'
        exact weth_frame_checks apart deeper (ready.ordinary here).1 (ready.ordinary here).2
          deployed solvent' run fine'
      · rw [ite_eq_right here] at solvent'
        exact foreign_checks apart run _ rfl deeper here ready.precompiles deployed solvent' fine'

/-- Each frame of any call and any creation is checked. -/
theorem every_visit (apart : SlotsApart users) (msg : Msg) :
    CallChecks users E X msg ∧ CreationChecks users E X msg := by
  refine depth_induction (P := fun msg => CallChecks users E X msg ∧ CreationChecks users E X msg)
    (fun msg deeper => ?_) msg
  have calls := call_checks apart msg deeper
  refine ⟨calls, fun state sub meter reached target hits ready fine => ?_⟩
  cases hits with
  | create preparation run =>
    exact calls _ _ _ _ 0 run (ready.prepared target preparation).2
      fun r hr => fine r (.create preparation hr)

end Weth9Verify.Proofs.Exec
