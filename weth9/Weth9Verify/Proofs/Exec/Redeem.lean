import Weth9Verify.Proofs.Exec.Effect

/-!
# Redeemability of one holder (`Weth9Verify.Proofs.Exec.Redeem`)

I-7 for a given state: a holder that accepts the payment can withdraw, and a holder without code
always accepts it. `payment_decides` needs no premise on the holder: the withdrawal succeeds if the
payment that it really sends does.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (Address U256 toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState EMPTY_CODE_HASH)
open EthLib.Execution.Transactions (HasCodes)
open Weth9Verify.Evm
open Weth9Verify.Code.Weth9
open Weth9Verify.Spec.Weth9
open Weth9Verify.Spec.System

/-- Whoever accepts the payment can redeem, if the state knows the code that receives it. -/
theorem redeem {users : List Address} {state : TransactionState} {owner : Address} {wad : U256}
    {msg : Msg} (sub : Substate) (account : state.getAccountOptional WETH ≠ none)
    (solvent : Solvent users state)
    (mem : owner ∈ users) (covered : wad ≤ balanceOf state owner) (redeems : Redeems owner wad msg)
    (known : ∃ receiver, Receives msg.txEnv state msg.caller receiver)
    (accepts : AcceptsPayment wad state msg) (runnable : Runnable 82278 msg state) :
    ∃ ended, Ends msg state sub ended ∧ ended.error = none := by
  obtain ⟨-, h⟩ := withdraw_follows sub redeems.call account known redeems.action redeems.value
    redeems.notStatic (by rw [redeems.sender]; exact covered) runnable
  obtain ⟨debited, paymentSub, receiver, sets, receives, logs, h⟩ := h
    (Nat.le_trans (BitVec.le_def.mp covered)
      (Nat.le_trans (balance_le_total mem (storeOf state)) solvent)) redeems.depth
  obtain ⟨paid, ends, ok⟩ := accepts debited paymentSub receiver sets receives logs
  obtain ⟨ended, ends, succeeds, -⟩ := h paid ends
  exact ⟨ended, ends, succeeds ok⟩

/-- **I-7**. A holder whose account accepts the payment can withdraw any part of its balance. -/
theorem i7_redeemable_holds : i7_redeemable :=
  ⟨82278, affordable, fun _ _ _ _ _ deployed codes solvent mem covered msg sub redeems accepts
    runnable => redeem sub (account_of_deployed deployed) solvent mem covered redeems
      (receives_exists codes msg.txEnv msg.caller) accepts runnable⟩

/-! ## Every recipient -/

/-- The withdrawal `msg` pays `wad` to its sender with 2,300 gas. It succeeds if this payment does, and
reverts if not. The payment starts from the state and the substate of the frame that sends it, so
with exactly the accounts and slots warm that are warm at that moment. -/
def PaymentDecides (wad : U256) (msg : Msg) (state : TransactionState) (sub : Substate) : Prop :=
  ∃ sender receiver,
    SendsOut (startFrame msg state sub (GasMeter.start msg.gas msg.reservoir)) sender
      (payment msg wad PAYMENT_GAS receiver) ∧
    ∀ paid, Ends (payment msg wad PAYMENT_GAS receiver) sender.state sender.substate.child paid →
      ∃ ended, Ends msg state sub ended ∧ (paid.error = none → ended.error = none) ∧
        (paid.error ≠ none → Reverts state ended)

theorem payment_decides {users : List Address} {state : TransactionState} {owner : Address}
    {wad : U256} {msg : Msg} (sub : Substate) (account : state.getAccountOptional WETH ≠ none)
    (solvent : Solvent users state) (mem : owner ∈ users) (covered : wad ≤ balanceOf state owner)
    (redeems : Redeems owner wad msg) (codes : HasCodes state) (runnable : Runnable 82278 msg state) :
    PaymentDecides wad msg state sub := by
  obtain ⟨-, h⟩ := withdraw_pays sub redeems.call account
    (receives_exists codes msg.txEnv msg.caller) redeems.action redeems.value redeems.notStatic
    (by rw [redeems.sender]; exact covered) runnable
  obtain ⟨sender, receiver, sends, -, -, h⟩ := h
    (Nat.le_trans (BitVec.le_def.mp covered)
      (Nat.le_trans (balance_le_total mem (storeOf state)) solvent)) redeems.depth
  exact ⟨sender, receiver, sends, fun paid ends =>
    let ⟨ended, ends, succeeds, reverts, _⟩ := h paid ends
    ⟨ended, ends, succeeds, reverts⟩⟩

/-- **I-7**, for every recipient. -/
theorem i7_redeemable_actual_holds : ∃ minGas, minGas ≤ AFFORDABLE_GAS ∧
    ∀ users state owner wad, SlotsApart users → SystemDeployed state → HasCodes state →
      Solvent users state → owner ∈ users → wad ≤ balanceOf state owner →
      ∀ msg sub, Redeems owner wad msg → Runnable minGas msg state →
        PaymentDecides wad msg state sub :=
  ⟨82278, affordable, fun _ _ _ _ _ deployed codes solvent mem covered _ sub redeems runnable =>
    payment_decides sub (account_of_deployed deployed) solvent mem covered redeems codes runnable⟩

/-! ## Accounts without code -/

theorem accountCode_empty {state : TransactionState} {account : Address}
    (plain : (state.getAccount account).codeHash = EMPTY_CODE_HASH) :
    state.getAccountCode account = .ok .empty := by
  unfold TransactionState.getAccountCode TransactionState.getCode
  rw [plain]
  exact ite_eq_left rfl

theorem delegateOf_empty (txEnv : TransactionEnvironment TARGET_FORK) (account : Address) :
    delegateOf txEnv account .empty = none := by
  unfold delegateOf
  split <;> rfl

theorem receives_plain {txEnv : TransactionEnvironment TARGET_FORK} {state : TransactionState}
    {account : Address} {receiver : Receiver}
    (plain : (state.getAccount account).codeHash = EMPTY_CODE_HASH) :
    Receives txEnv state account receiver ↔ receiver = ⟨account, .empty, false⟩ := by
  unfold Receives
  rw [accountCode_empty plain]
  constructor
  · rintro ⟨own, eq, h⟩
    obtain rfl := Except.ok.inj eq
    rw [delegateOf_empty] at h
    exact h
  · rintro rfl
    refine ⟨.empty, rfl, ?_⟩
    rw [delegateOf_empty]

/-- A message to an account without code succeeds as soon as its value has moved. -/
theorem ends_plain {msg : Msg} {before : TransactionState} (sub : Substate)
    (code : msg.code = .empty) (notPrecompile : precompileAddress TARGET_FORK msg = none)
    (funded : msg.value.toNat ≤ before.balanceOf msg.caller) (supply : before.supply < 2 ^ 256) :
    ∃ ended, Ends msg before sub ended ∧ ended.error = none := by
  obtain ⟨entry, entrySub, entered⟩ := entered_of_funded sub funded supply
  have start : (startFrame msg entry entrySub (GasMeter.start msg.gas msg.reservoir) : Frame).code.size
      ≤ (startFrame msg entry entrySub (GasMeter.start msg.gas msg.reservoir) : Frame).pc := by
    show msg.code.size ≤ 0
    rw [code]
    exact Nat.le_refl _
  have ran : runs msg entry entrySub = .ok (advance { (startFrame msg entry entrySub
      (GasMeter.start msg.gas msg.reservoir) : Frame) with running := false }) :=
    runFrame_of_reaches (.single (.next rfl (step_of_size_le start))) rfl _
  refine ⟨_, ends_of_run notPrecompile entered ran, ?_⟩
  rw [rollbackOnError_of_error_eq_none rfl]
  rfl

/-- **I-7**, without any condition on the recipient's code. -/
theorem i7_plain_account_redeems_holds : i7_plain_account_redeems := by
  refine ⟨82278, affordable, fun users state owner wad _ deployed solvent mem covered msg sub
    redeems ready runnable => ?_⟩
  obtain ⟨plain, notPrecompile⟩ := ready
  obtain rfl := redeems.sender
  refine redeem sub (account_of_deployed deployed) solvent mem covered redeems
    ⟨_, (receives_plain plain).mpr rfl⟩ ?_ runnable
  intro debited paymentSub receiver sets receives logs
  obtain rfl := (receives_plain plain).mp receives
  refine ends_plain paymentSub rfl ?_ ?_ ?_
  · have same : (payment msg wad PAYMENT_GAS ⟨msg.caller, .empty, false⟩).codeAddress.bind
        (payment msg wad PAYMENT_GAS ⟨msg.caller, .empty, false⟩).txEnv.precompiles =
        some msg.caller := by
      show (some msg.caller).bind msg.txEnv.precompiles = _
      rw [redeems.call.2.precompiles]
      rfl
    unfold precompileAddress
    rw [same]
    exact ite_eq_right (by rw [notPrecompile]; exact Bool.false_ne_true)
  · show wad.toNat ≤ etherHeld debited
    rw [etherHeld_same sets]
    exact Nat.le_trans (BitVec.le_def.mp covered)
      (Nat.le_trans (balance_le_total mem (storeOf state)) solvent)
  · rw [TransactionState.supply_eq_of_getAccountOptional sets.1.2.2.1]
    exact runnable.supply

end Weth9Verify.Proofs.Exec
