import Weth9Verify.Proofs.Exec.Payment
import Weth9Verify.Proofs.Exec.Ledger

/-!
# One call to WETH9 and the ledger (`Weth9Verify.Proofs.Exec.Effect`)

`effect` is what a call writes, and `Allowed` what it has checked before. `call_success` proves both
for any runner of messages. The system invariants need nothing else about the code.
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

/-- The storage after the only writes of a call. For a withdrawal, that is before its payment. -/
def effect (msg : Msg) (σ : Store) : Action → Store
  | .deposit => credit msg.caller msg.value σ
  | .withdraw wad => debit msg.caller wad σ
  | .approve guy wad => setAllowance msg.caller guy wad σ
  | .transferFrom src dst wad => transferEffect msg.caller src dst wad σ
  | .transfer dst wad => credit dst wad (debit msg.caller wad σ)
  | _ => σ

/-- What a call has checked when it writes. -/
structure Allowed (msg : Msg) (σ : Store) (action : Action) : Prop where
  /-- Only a deposit takes ether. -/
  value : action ≠ .deposit → msg.value = 0
  /-- A withdrawal is covered. -/
  withdraw : ∀ wad, action = .withdraw wad → wad ≤ σ (balanceSlot msg.caller)
  /-- A transfer is covered. -/
  transfer : ∀ dst wad, action = .transfer dst wad → wad ≤ σ (balanceSlot msg.caller)
  /-- So is a transfer for another account, and it is approved. -/
  transferFrom : ∀ src dst wad, action = .transferFrom src dst wad →
    ¬TransferBlocked msg.caller src wad σ

/-- What the outcome of a call says about the ledger. -/
def Act.Fits (msg : Msg) (σ : Store) (action : Action) : Act → Prop
  | .unknown => False
  | .fault | .revert => True
  | .reads _ store _ | .done _ store _ _ | .pay _ store _ _ _ _ _ _ =>
    store = effect msg σ action ∧ Allowed msg σ action

theorem act_fits (msg : Msg) (σ : Store) (wei : U256) (action : Action) :
    (act msg σ wei action).Fits msg σ action := by
  have simple : msg.value = 0 → (∀ wad, action ≠ .withdraw wad) → (∀ dst wad, action ≠ .transfer
      dst wad) → (∀ src dst wad, action ≠ .transferFrom src dst wad) → Allowed msg σ action :=
    fun value h h' h'' => ⟨fun _ => value, fun _ e => (h _ e).elim, fun _ _ e => (h' _ _ e).elim,
      fun _ _ _ e => (h'' _ _ _ e).elim⟩
  cases action with
  | deposit =>
    simp only [act]
    split
    · trivial
    · exact ⟨rfl, ⟨fun h => absurd rfl h, nofun, nofun, nofun⟩⟩
  | withdraw wad =>
    simp only [act]
    split
    · trivial
    rename_i value
    split
    · trivial
    rename_i covered
    split
    · trivial
    refine ⟨rfl, ⟨fun _ => Decidable.not_not.mp value, ?_, nofun, nofun⟩⟩
    intro _ h
    cases h
    exact BitVec.not_lt.mp covered
  | transfer dst wad =>
    simp only [act]
    split
    · trivial
    rename_i value
    split
    · trivial
    rename_i covered
    split
    · trivial
    refine ⟨rfl, ⟨fun _ => Decidable.not_not.mp value, nofun, ?_, nofun⟩⟩
    intro _ _ h
    cases h
    exact BitVec.not_lt.mp covered
  | transferFrom src dst wad =>
    simp only [act]
    split
    · trivial
    rename_i value
    split
    · trivial
    rename_i covered
    split
    · trivial
    rename_i allowed
    split
    · trivial
    refine ⟨rfl, ⟨fun _ => Decidable.not_not.mp value, nofun, nofun, ?_⟩⟩
    intro _ _ _ h
    cases h
    exact fun blocked => blocked.elim covered allowed
  | _ =>
    simp only [act]
    split
    · trivial
    rename_i value
    first
      | exact ⟨rfl, simple (Decidable.not_not.mp value) nofun nofun nofun⟩
      | (split
         · trivial
         · exact ⟨rfl, simple (Decidable.not_not.mp value) nofun nofun nofun⟩)

/-- A call without a payment that succeeds: the ledger has changed as `effect` says. -/
theorem call_success {bound : Nat} {runChild : MessageRunner TARGET_FORK Nat bound} {msg : Msg}
    {entry : TransactionState} {sub : Substate} {gas : Nat} {last : Frame}
    {within : GasMeter.gasHeld (startFrame msg entry sub gas).gas ≤ bound} (calls : CallsWeth msg)
    (other : ∀ wad, decode msg.calldata ≠ .withdraw wad)
    (run : runFrame (step TARGET_FORK) (step_decreases TARGET_FORK) bound runChild
      (startFrame msg entry sub gas) within = .ok last) (ok : last.error = none) :
    Allowed msg (storeOf entry) (decode msg.calldata) ∧
      SetsStorage (effect msg (storeOf entry) (decode msg.calldata)) entry last.state := by
  have h := follows calls entry sub gas
  have fits := act_fits msg (storeOf entry) (weiOf entry) (decode msg.calldata)
  have silent := act_silent (msg := msg) (σ := storeOf entry) (wei := weiOf entry) other
  revert h fits silent
  cases act msg (storeOf entry) (weiOf entry) (decode msg.calldata) with
  | unknown => exact fun _ fits => fits.elim
  | fault => exact fun h _ _ => (h.success run ok).elim
  | revert => exact fun h _ _ => (h.success run ok).elim
  | reads wrote store logs =>
    rintro h ⟨rfl, allowed⟩ -
    obtain ⟨mid, comes, reads⟩ := h.success run ok
    refine ⟨allowed, ?_⟩
    have := SetsStorage.trans comes.state reads.state
    rwa [SetsStorage.store comes.state] at this
  | done wrote store logs output =>
    rintro h ⟨rfl, allowed⟩ -
    exact ⟨allowed, (h.success run ok).1.state⟩
  | pay => exact fun _ _ silent => silent.elim

/-! ## The sum of the balances -/

section

variable {users : List Address} {msg : Msg} {σ : Store}

/-- What each call adds to the sum of the balances. -/
def flow (msg : Msg) : Action → Int
  | .deposit => msg.value.toNat
  | .withdraw wad => -wad.toNat
  | _ => 0

/-- A call to WETH9 changes the sum of the balances by exactly `flow`, if that sum and the value of
the call are below `2^256` wei. -/
theorem total_effect (apart : SlotsApart users) (involves : Involves users msg)
    (allowed : Allowed msg σ (decode msg.calldata))
    (fits : total users σ + msg.value.toNat < 2 ^ 256) :
    (total users (effect msg σ (decode msg.calldata)) : Int) =
      total users σ + flow msg (decode msg.calldata) := by
  obtain ⟨caller, others⟩ := involves
  revert others allowed
  cases decode msg.calldata with
  | deposit =>
    intro _ _
    have := balance_le_total caller σ
    have := total_credit (σ := σ) (wad := msg.value) apart caller (by omega)
    simp only [effect, flow]
    omega
  | withdraw wad =>
    intro allowed _
    have := total_debit apart caller (allowed.withdraw wad rfl)
    simp only [effect, flow]
    omega
  | approve guy wad =>
    intro _ others
    have := total_setAllowance (σ := σ) apart caller (others guy (by simp [affected])) wad
    simp only [effect, flow, setAllowance, this]
    omega
  | transfer dst wad =>
    intro allowed others
    have := total_move apart caller (others dst (by simp [affected])) (allowed.transfer dst wad rfl)
      (by omega)
    simp only [effect, flow, this]
    omega
  | transferFrom src dst wad =>
    intro allowed others
    have hs := others src (by simp [affected])
    have hd := others dst (by simp [affected])
    have covered : wad ≤ spendAllowance msg.caller src wad σ (balanceSlot src) := by
      rw [spend_balance apart hs caller hs]
      exact BitVec.not_lt.mp fun h => allowed.transferFrom src dst wad rfl (.inl h)
    have same := total_spend (σ := σ) (wad := wad) apart hs caller
    have := total_move apart hs hd covered (by omega)
    simp only [effect, flow, transferEffect, this, same]
    omega
  | _ => intro _ _; simp only [effect, flow]; omega

end

theorem etherHeld_lt (state : TransactionState) : etherHeld state < 2 ^ 256 :=
  (state.getAccount WETH).balance.isLt

/-- **I-5**, no nested sequence can withdraw the same balance twice. -/
theorem i5_solvent_with_any_callee_holds : i5_solvent_with_any_callee := by
  intro users bound runChild msg entry sub gas ended apart calls involves solvent callees ⟨within,
    run⟩ ok
  rw [totalBalance_eq] at solvent
  have small := etherHeld_lt entry
  by_cases action : ∃ wad, decode msg.calldata = .withdraw wad
  · obtain ⟨wad, action⟩ := action
    obtain ⟨value, covered, sender, receiver, paymentGas, paid, out, -, -, state, succeeded, state',
      -⟩ := withdraw_success calls action run ok
    have kept := callees _ _ _ out succeeded
    have debited := total_debit apart involves.1 covered
    have : Solvent users paid.state := by
      refine kept ?_
      rw [totalBalance_eq, etherHeld_same state, SetsStorage.store state]
      show total users (debit msg.caller wad (storeOf entry)) + wad.toNat ≤ _
      omega
    unfold Solvent
    rw [totalBalance_eq, SetsStorage.store state', etherHeld_same state']
    exact this
  · have other : ∀ wad, decode msg.calldata ≠ .withdraw wad := fun wad h => action ⟨wad, h⟩
    obtain ⟨allowed, state⟩ := call_success calls other run ok
    have := total_effect apart involves allowed (by omega)
    unfold Solvent
    rw [totalBalance_eq, SetsStorage.store state, etherHeld_same state]
    have small : flow msg (decode msg.calldata) ≤ msg.value.toNat := by
      cases h : decode msg.calldata with
      | withdraw wad => exact (other wad h).elim
      | _ => simp only [flow]; omega
    omega

end Weth9Verify.Proofs.Exec
