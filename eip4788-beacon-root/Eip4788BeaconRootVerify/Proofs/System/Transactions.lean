import Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.NoCalls
import Eip4788BeaconRootVerify.Proofs.System.Calls
import EthLib.Execution.Proofs.Transactions.Overflow

/-!
# Transactions that call the contract directly

`user_transaction_cannot_write` assumes `UserTransaction` of the transaction that it is about. Here
every direct call of the contract by an ordinary sender meets it. The one condition left is that no
stored word collides with the code of the contract under Keccak-256.

`p_lookup_transaction` then runs such a transaction from its first step to its last. It succeeds,
and the output of its message is the stored root.
-/

namespace Eip4788BeaconRootVerify.Proofs.System.Transactions

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Blocks (goodAt_incorporate goodAt_processTransaction_of_all)
open EthLib.Execution.Transactions
open Eip4788BeaconRootVerify.Evm
open Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.System
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Rules
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Get
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Message
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.NoCalls
open Eip4788BeaconRootVerify.Proofs.OneFrame

/-- What holds of each frame of a direct call by `caller`, when `read` is the storage of the contract:
it runs at the contract, and it has no output, or one stored word as its output. -/
def DirectFrame (caller : Address) (read : U256 → U256) (r : Evm TARGET_FORK Nat) : Prop :=
  r.message.caller = caller ∧ r.message.currentTarget = DEPLOYED_ADDRESS ∧
    (r.output = .empty ∨ ∃ slot, r.output = wordBytes (read slot))

/-- A direct call by an ordinary caller reaches no other frames. -/
theorem direct_call_frames {chainId : Nat} {message : Message TARGET_FORK}
    {state : TransactionState} {sub : Substate} {paid : Std.ExtTreeSet Address}
    (hcode : HoldsCode DEPLOYED_ADDRESS CODE state)
    (target : message.target = some DEPLOYED_ADDRESS)
    (current : message.currentTarget = DEPLOYED_ADDRESS)
    (hcaller : message.caller ≠ SYSTEM_ADDRESS) :
    CallAll (Meter := Nat) (DirectFrame message.caller (storageOf state DEPLOYED_ADDRESS))
      chainId message state sub [] paid := by
  intro first hfirst reached run
  obtain ⟨keeps, runs, -⟩ := prepareFirstFrame_keepsAt (address := DEPLOYED_ADDRESS) codeHyp
    (fun t h => by rw [target] at h; cases h; exact current.symm) (by simp) hfirst
  obtain ⟨-, -, htarget, hcurrent⟩ := substate_prepareFirstFrame hfirst
  rw [target] at htarget
  rw [current] at hcurrent
  have hcall : first.message.caller = message.caller := by
    obtain ⟨⟨_, _, _, hm⟩, -⟩ := prepareFirstFrame_fields hfirst
    rw [hm]
  have hrun : first.message.code = CODE := (runs hcode hcurrent).1
  unfold FirstFrame.start at run
  rw [htarget] at run
  obtain ⟨entry, entrySub, entered, hm, -, r, o⟩ :=
    reached_message (hrun ▸ contract_sends_nothing) run
  refine ⟨by rw [hm, hcall], by rw [hm, hcurrent], ?_⟩
  cases hr : reached.running with
  | true => exact .inl (o hr)
  | false =>
    have start : Start first.message first.meter entry entrySub
        (startFrame first.message entry entrySub first.meter) :=
      ⟨hrun, by rw [← hrun]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨-, -, h⟩ := stopped_meets (get_frame hcurrent (hcall ▸ hcaller)) start r hr
    rcases h with ⟨root, ha, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
    · refine .inr ⟨rootSlot (ringIndex (calldataHead first.message.calldata)), ?_⟩
      rw [h.2]
      have same : storageOf entry DEPLOYED_ADDRESS = storageOf state DEPLOYED_ADDRESS :=
        funext fun slot => congrFun ((keeps.trans (keepsAt_entered codeHyp entered)) hcode).2 _
      rw [answer_congr same] at ha
      simp only [answer] at ha
      split at ha
      · rw [Option.some.inj ha]
      · cases ha
    · exact .inl h.2
    · exact .inl h.2

section
variable {env : BlockEnvironment TARGET_FORK} {block : BlockState} {included : Included}
  {tx : Transaction} {out : TransactionOutput} {address : Address} {code : ByteArray}

/-- So does a transaction that calls the contract directly and sets no delegation. -/
theorem direct_transaction_frames (hcode : SystemDeployed (.ofBlock block))
    (target : tx.to = some DEPLOYED_ADDRESS) (noAuths : tx.authorizations = [])
    (hsender : included.sender ≠ SYSTEM_ADDRESS) :
    TransactionAll Nat
      (DirectFrame included.sender (storageOf (.ofBlock block) DEPLOYED_ADDRESS))
      env block included tx out := by
  rintro target' bought message output settled ⟨ht, hb, hm, -⟩
  have kept := keepsAt_buyGas (address := DEPLOYED_ADDRESS) codeHyp hb hcode
  have same : storageOf bought DEPLOYED_ADDRESS = storageOf (.ofBlock block) DEPLOYED_ADDRESS :=
    funext fun slot => congrFun kept.2 _
  simp only [messageTarget, target] at ht
  cases ht
  rw [transactionMessage_eq] at hm
  cases hm
  rw [noAuths, ← same]
  exact direct_call_frames kept.1 target rfl hsender

/-- Such a transaction deploys no code that collides with `code`, if no stored word does. -/
theorem direct_call_apart (hyp : CodeHyp code) (hcode : SystemDeployed (.ofBlock block))
    (target : tx.to = some DEPLOYED_ADDRESS) (noAuths : tx.authorizations = [])
    (hsender : included.sender ≠ SYSTEM_ADDRESS)
    (apart : ∀ slot, ¬Collides code (wordBytes (storageOf (.ofBlock block) DEPLOYED_ADDRESS slot))) :
    TransactionApart code env block included tx out := by
  refine ⟨fun _ => ⟨by simp [noAuths], fun run first hf r reached => ?_⟩, fun h => absurd h (by decide)⟩
  rcases (direct_transaction_frames hcode target noAuths hsender run first hf r reached).2.2 with
    h | ⟨slot, h⟩ <;> rw [h]
  · exact hyp.not_collides_empty
  · exact apart slot

/-- **Every direct call by an ordinary sender is a `UserTransaction`**, with any calldata, value and
gas, and whether it succeeds or not.

The transaction sets no delegation. `apart` says that no stored word has the Keccak-256 hash of
`CODE`: the output of the call is such a word. -/
theorem p_direct_call_is_user_transaction (hcode : SystemDeployed (.ofBlock block))
    (target : tx.to = some DEPLOYED_ADDRESS) (noAuths : tx.authorizations = [])
    (hsender : included.sender ≠ SYSTEM_ADDRESS)
    (apart : ∀ slot, ¬Collides CODE (wordBytes (storageOf (.ofBlock block) DEPLOYED_ADDRESS slot))) :
    UserTransaction env block included tx out where
  notSystem run first hf r reached _ :=
    (direct_transaction_frames hcode target noAuths hsender run first hf r reached).1 ▸ hsender
  noCollision := direct_call_apart codeHyp hcode target noAuths hsender apart

/-- A run with no frame at `address` keeps every invariant of the storage there. -/
theorem frames_away {Inv : (EthLib.Base.Bytes32 → U256) → Prop} :
    FramesKeepCodeOn address code TARGET_FORK Nat Inv
      (fun e => ¬Collides code e.output ∧ e.message.currentTarget ≠ address) := by
  intro _ _ _ _ _ _ _ _ _ hat _ _ _ _ all _ _
  exact absurd hat (all _ (.here _)).2

/-- Such a transaction keeps the code and the storage of every other contract. -/
theorem direct_call_keeps_others (hyp : CodeHyp code) (ne : address ≠ DEPLOYED_ADDRESS)
    (hcode : SystemDeployed (.ofBlock block)) (target : tx.to = some DEPLOYED_ADDRESS)
    (noAuths : tx.authorizations = []) (hsender : included.sender ≠ SYSTEM_ADDRESS)
    (apart : ∀ slot, ¬Collides code (wordBytes (storageOf (.ofBlock block) DEPLOYED_ADDRESS slot)))
    (h : processTransaction env block included tx = .ok out)
    (holds : HoldsCode address code (.ofBlock block)) :
    HoldsCode address code (.ofBlock out.block) ∧
      storageOf (.ofBlock out.block) address = storageOf (.ofBlock block) address := by
  have kept := goodAt_incorporate (goodAt_processTransaction_of_all (address := address)
    (Inv := fun s => s = (TransactionState.ofBlock block).getStorage address)
    (P := fun e => e.message.currentTarget ≠ address) (by decide) (by decide) hyp frames_away h
    (direct_call_apart hyp hcode target noAuths hsender apart)
    (fun run first hf r reached at_address => ne (at_address.symm.trans
      (direct_transaction_frames hcode target noAuths hsender run first hf r reached).2.1))
    ⟨holds, rfl⟩)
  exact ⟨kept.1, funext fun slot => congrFun kept.2 _⟩

end

/-! ## A lookup transaction, from its first step to its last -/

/-- A sender that holds the fee buys the gas. -/
theorem buyGas_runs {env : BlockEnvironment TARGET_FORK} {state : TransactionState}
    {sender : Address} {tx : Transaction}
    (funds : tx.gas.toNat * effectiveGasPrice (baseFeeOf env) tx +
      calculateTotalBlobGas tx * blobGasPriceOf env ≤ (state.getAccount sender).balance.toNat) :
    ∃ bought, buyGas env state sender tx = .ok bought := by
  cases hb : buyGas env state sender tx with
  | ok bought => exact ⟨bought, rfl⟩
  | error e =>
    exfalso
    unfold buyGas at hb
    rw [paidBaseFee_empty, paidBlobGasPrice_empty] at hb
    obtain ⟨mid, hmid⟩ := TransactionState.incrementNonce_isOk TARGET_FORK state sender
    simp only [hmid, bind, Except.bind] at hb
    have hf := TransactionState.modifyState_eq_error.mp hb
    rw [(TransactionState.getAccount_incrementNonce hmid).1] at hf
    dsimp only at hf
    split at hf
    · cases hf
    · omega

/-- A credit of ether succeeds when the supply leaves room for it. -/
theorem creditEther_runs {state : TransactionState} {address : Address} {amount : Nat}
    (fits : state.supply + amount < 2 ^ 256) :
    ∃ after, creditEther TARGET_FORK state address amount = .ok after := by
  cases h : creditEther TARGET_FORK state address amount with
  | ok after => exact ⟨after, rfl⟩
  | error e =>
    exfalso
    obtain rfl := error_creditEther h
    unfold creditEther at h
    split at h
    · rename_i hlt
      refine TransactionState.createEther_ne_balanceOverflow ?_ address h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      exact fits
    · omega

/-- The settlement succeeds when the supply leaves room for both of its credits. -/
theorem settleGas_runs {env : BlockEnvironment TARGET_FORK} {state : TransactionState}
    {sender : Address} {tx : Transaction} {gasLeft refund : Nat}
    (fits : state.supply +
      (settlement TARGET_FORK (baseFeeOf env) sender tx gasLeft refund).senderRefund +
      (settlement TARGET_FORK (baseFeeOf env) sender tx gasLeft refund).priorityFee < 2 ^ 256) :
    ∃ settled used, settleGas env state sender tx gasLeft refund = .ok (settled, used) := by
  obtain ⟨mid, hmid⟩ := creditEther_runs (state := state) (address := sender)
    (amount := (settlement TARGET_FORK (baseFeeOf env) sender tx gasLeft refund).senderRefund)
    (by omega)
  have hsupply := (supply_creditEther hmid).1
  obtain ⟨settled, hpaid⟩ := creditEther_runs (state := mid) (address := env.coinbase)
    (amount := (settlement TARGET_FORK (baseFeeOf env) sender tx gasLeft refund).priorityFee)
    (by omega)
  refine ⟨settled, _, settleGas_eq_ok_iff.mpr ⟨mid, hmid, ?_, rfl⟩⟩
  rw [payBeneficiary_of_paris (by decide)]
  exact hpaid

/-- The message of a transaction that asks the contract for the timestamp `t`, with no value. -/
def lookupMessage (env : BlockEnvironment TARGET_FORK) (included : Included) (tx : Transaction)
    (t : U256) : Message TARGET_FORK where
  blockEnv := env
  txEnv :=
    { origin := included.sender, gasPrice := included.gasPrice,
      blobVersionedHashes := fun _ => tx.blobHashes, precompiles := some,
      precompilesOverDelegations := false }
  caller := included.sender
  target := some DEPLOYED_ADDRESS
  currentTarget := DEPLOYED_ADDRESS
  gas := (allocateGas TARGET_FORK tx included.intrinsicGas).execution
  reservoir := (allocateGas TARGET_FORK tx included.intrinsicGas).reservoir
  value := 0
  calldata := wordBytes t
  codeAddress := some DEPLOYED_ADDRESS
  code := .empty
  depth := 0
  shouldTransferValue := true
  isStatic := false
  disablePrecompiles := false

/-- The message of a lookup transaction answers with the stored root. -/
theorem lookupMessage_runs {env : BlockEnvironment TARGET_FORK} {included : Included}
    {tx : Transaction} {t root : U256} {state : TransactionState} {sub : Substate}
    {paid : Std.ExtTreeSet Address} (hcode : HoldsCode DEPLOYED_ADDRESS CODE state)
    (stored : lookup (storageOf state DEPLOYED_ADDRESS) (wordBytes t) = some root)
    (hsender : included.sender ≠ SYSTEM_ADDRESS)
    (hgas : included.intrinsicGas + 4320 ≤ tx.gas.toNat) :
    ∃ output, processMessageCall (Meter := Nat) env.chainId.toNat (lookupMessage env included tx t)
        state sub [] paid = .ok output ∧ output.error = none ∧ output.output = wordBytes root := by
  have hacc : state.getCode (state.getAccount DEPLOYED_ADDRESS).codeHash = .ok CODE := by
    rw [hcode.1]; exact hcode.2
  have hfirst := prepareFirstFrame_of_value_eq_zero (Meter := Nat) (chainId := env.chainId.toNat)
    (message := lookupMessage env included tx t) (substate := sub) (paid := paid)
    rfl rfl hacc (fun _ => codeHyp.noDelegate)
  have hg : 4320 ≤ (lookupMessage env included tx t).gas := by
    show 4320 ≤ tx.gas.toNat - included.intrinsicGas
    omega
  generalize hF : FirstFrame.ofMeter (Meter := Nat) _ _ _ _ _ = first at hfirst
  have run : RunsContract first.message := by subst hF; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨ended, h, he, ho⟩ := read_runs (msg := first.message) (state := first.state)
    (sub := first.substate) (root := root) run (by subst hF; exact hsender)
    (by subst hF; exact hcode) (by subst hF; exact fun _ hv => absurd rfl hv)
    (by subst hF; exact hg)
    (by
      subst hF
      show answer _ (state.recordAccountRead _) (wordBytes t) = _
      rw [answer_eq_lookup (by rw [size_wordBytes]; decide)]
      exact stored)
  have h' : processMessage TARGET_FORK first.message first.state first.substate first.meter
      first.held = .ok ended := by subst hF; exact h
  have ht : (lookupMessage env included tx t).target = some DEPLOYED_ADDRESS := rfl
  simp only [processMessageCall_unfold, hfirst, ht, h', bind, Except.bind, pure, Except.pure]
  refine ⟨_, rfl, ?_⟩
  simp only [CallOutput.ofFrame, he, Option.isSome_none, Bool.false_eq_true, ite_false]
  exact ⟨trivial, ho⟩

/-- `tx` asks the contract for the timestamp `t`, and a block can include it.

`least`, `price` and `funds` are checks that EthLib's `checkInclusion` makes of every transaction. -/
structure LookupTransaction (env : BlockEnvironment TARGET_FORK) (block : BlockState)
    (included : Included) (tx : Transaction) (t : U256) : Prop where
  /-- It calls the contract. -/
  target : tx.to = some DEPLOYED_ADDRESS
  /-- Its calldata is the 32 bytes of `t`. -/
  data : tx.data = wordBytes t
  /-- It sends no value. -/
  value : tx.value = 0
  /-- It sets no delegation. -/
  noAuths : tx.authorizations = []
  /-- Its sender is an ordinary account. -/
  sender : included.sender ≠ SYSTEM_ADDRESS
  /-- Past its intrinsic gas, it has enough gas for any lookup. -/
  gas : included.intrinsicGas + 4320 ≤ tx.gas.toNat
  /-- Its gas limit covers the least gas of the transaction. -/
  least : minimumGas TARGET_FORK included.sender tx ≤ tx.gas.toNat
  /-- Its price covers the base fee. -/
  price : baseFeeOf env ≤ effectiveGasPrice (baseFeeOf env) tx
  /-- Its sender can pay for the gas. -/
  funds : tx.gas.toNat * effectiveGasPrice (baseFeeOf env) tx +
    calculateTotalBlobGas tx * blobGasPriceOf env ≤
      ((TransactionState.ofBlock block).getAccount included.sender).balance.toNat
  /-- All ether together fits a word, so no balance can overflow. -/
  room : (TransactionState.ofBlock block).supply < 2 ^ 256

/-- **A lookup transaction returns the root.** (F-2)

An ordinary account asks for a stored timestamp. The transaction runs to its end and succeeds, and
the output of its message is the 32 bytes of the stored root. -/
theorem p_lookup_transaction {env : BlockEnvironment TARGET_FORK} {block : BlockState}
    {included : Included} {tx : Transaction} {t root : U256}
    (hcode : SystemDeployed (.ofBlock block))
    (stored : lookup (storageOf (.ofBlock block) DEPLOYED_ADDRESS) (wordBytes t) = some root)
    (asks : LookupTransaction env block included tx t) :
    ∃ out, processTransaction env block included tx = .ok out ∧
      out.error = none ∧ out.messageOutput = wordBytes root := by
  obtain ⟨target, data, value, noAuths, hsender, hgas, least, price, funds, room⟩ := asks
  -- The sender buys the gas, which keeps the contract.
  obtain ⟨bought, hbought⟩ := buyGas_runs funds
  obtain ⟨hcode1, hst⟩ := keepsAt_buyGas (address := DEPLOYED_ADDRESS) codeHyp hbought hcode
  have hst : storageOf bought DEPLOYED_ADDRESS = storageOf (.ofBlock block) DEPLOYED_ADDRESS :=
    funext fun slot => congrFun hst _
  -- The message runs to its end.
  obtain ⟨output, hcall, he, ho⟩ := lookupMessage_runs (env := env) (included := included)
    (tx := tx) (sub := startSubstate TARGET_FORK env.coinbase included.sender DEPLOYED_ADDRESS tx)
    (paid := paidWrites included.sender DEPLOYED_ADDRESS tx) hcode1 (hst ▸ stored) hsender hgas
  -- The settlement gives back no more than the sender paid, so no balance overflows.
  have hbuy := (supply_buyGas hbought).1
  have hended := (supplyLe_processMessageCall hcall).1
  have conserve := settlement_conserves least price (output.gasLeft + output.reservoir)
    output.refund
  obtain ⟨settled, used, hsettle⟩ := settleGas_runs (env := env) (state := output.state)
    (sender := included.sender) (tx := tx) (gasLeft := output.gasLeft + output.reservoir)
    (refund := output.refund) (by dsimp only at conserve; omega)
  -- The deletions never fail.
  obtain ⟨final, hfinal⟩ : ∃ final, deleteAccounts TARGET_FORK settled output = .ok final := by
    cases h : deleteAccounts TARGET_FORK settled output with
    | ok final => exact ⟨final, rfl⟩
    | error e => exact absurd h (deleteAccounts_ne_error _ _ _)
  rw [processTransaction_of_lt_glamsterdam (by decide)]
  refine ⟨_, runTransaction_eq_ok_iff.mpr ⟨DEPLOYED_ADDRESS, bought, _, output, settled, used,
    final, ?_, hbought, transactionMessage_eq, ?_, hsettle, hfinal, rfl⟩, he, ho⟩
  · simp only [messageTarget, target]
  · simp only [target, value, data, noAuths, Option.isSome_some, ite_true]
    exact hcall

end Eip4788BeaconRootVerify.Proofs.System.Transactions
