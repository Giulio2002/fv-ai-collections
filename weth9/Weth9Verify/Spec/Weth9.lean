import Weth9Verify.Code.Weth9
import Weth9Verify.Evm.Contract

/-!
# Specification of WETH9 (`Weth9Verify.Spec.Weth9`)

Role: Wrapped Ether, the only contract in scope.
Address: `0xC02aaA39b223FE8D0A0e5C4F27eAD9083C756Cc2`.

This file was written from `docs/SPEC.md` and `docs/THREAT_MODEL.md` alone, blind to the bytecode.
It defines the interface, a pure model of the ledger, and the functional requirements F-1 to F-7.
The security invariants I-1 to I-7 are in `Weth9Verify.Spec.System`.

STRICT CLEAN-ROOM RULE: modules under `Spec/` never import anything under `Proofs/`, and the Prover
must not modify them once they are locked.

## How to read the requirements

Every requirement is about a run of EthLib's `processMessage`, the complete message call: the value
moves first, the code runs with all its nested calls, and a failure rolls the state back.

* `OnSuccess asks post`: a call that asks for this, and succeeds, meets `post`. Holds at any gas.
* `Rejects bad`: such a call never succeeds, at any gas, and with enough gas it reverts.
* `Succeeds good`: with enough gas, such a call succeeds.

"Enough gas" is an `∃ minGas` that is chosen before the call and the state. The intent fixes no gas
cost, so none appears here. The only limit is `minGas ≤ AFFORDABLE_GAS`: one transaction must be able
to supply it. Without a limit, `minGas = 2^256` would leave no call to speak of.

The model follows the order of effects of `docs/SPEC.md` one storage write at a time. So F-1 to F-7
hold for every storage content and need no assumption about collisions of Keccak-256.
-/

-- A misspelt name must be an error, not a new variable.
set_option autoImplicit false

namespace Weth9Verify.Spec.Weth9

open EthLib.Base (Address Hash32 U256 toAddressMasked)
open EthLib.Execution.Blocks (Log)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts (TX_MAX_GAS_LIMIT)
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Transactions (HasCodes)
open Weth9Verify.Evm
open Weth9Verify.Code.Weth9

/-! ## 1. Interface -/

/-- The address of WETH9. -/
abbrev WETH : Address := DEPLOYED_ADDRESS

/-- A message, at the fork under verification. -/
abbrev Msg := Message TARGET_FORK

/-- An execution frame. Before Glamsterdam, its gas meter is one number. -/
abbrev Frame := Evm TARGET_FORK Nat

/-- Slot 0 holds the string `name`. -/
def SLOT_NAME : U256 := 0#256

/-- Slot 1 holds the string `symbol`. -/
def SLOT_SYMBOL : U256 := 1#256

/-- Slot 2 holds `decimals`, a `uint8`. -/
def SLOT_DECIMALS : U256 := 2#256

/-- Slot 3 is the base slot of the mapping `balanceOf`. -/
def SLOT_BALANCE_OF : U256 := 3#256

/-- Slot 4 is the base slot of the mapping `allowance`, by owner and then by spender. -/
def SLOT_ALLOWANCE : U256 := 4#256

/-- `allowance(address,address)` -/
def SEL_ALLOWANCE : U256 := 0xdd62ed3e#256

/-- `approve(address,uint256)` -/
def SEL_APPROVE : U256 := 0x095ea7b3#256

/-- `balanceOf(address)` -/
def SEL_BALANCE_OF : U256 := 0x70a08231#256

/-- `decimals()` -/
def SEL_DECIMALS : U256 := 0x313ce567#256

/-- `deposit()` -/
def SEL_DEPOSIT : U256 := 0xd0e30db0#256

/-- `name()` -/
def SEL_NAME : U256 := 0x06fdde03#256

/-- `symbol()` -/
def SEL_SYMBOL : U256 := 0x95d89b41#256

/-- `totalSupply()` -/
def SEL_TOTAL_SUPPLY : U256 := 0x18160ddd#256

/-- `transfer(address,uint256)` -/
def SEL_TRANSFER : U256 := 0xa9059cbb#256

/-- `transferFrom(address,address,uint256)` -/
def SEL_TRANSFER_FROM : U256 := 0x23b872dd#256

/-- `withdraw(uint256)` -/
def SEL_WITHDRAW : U256 := 0x2e1a7d4d#256

/-- The selectors of the eleven functions in the ABI. -/
def SELECTORS : List U256 :=
  [SEL_ALLOWANCE, SEL_APPROVE, SEL_BALANCE_OF, SEL_DECIMALS, SEL_DEPOSIT, SEL_NAME, SEL_SYMBOL,
    SEL_TOTAL_SUPPLY, SEL_TRANSFER, SEL_TRANSFER_FROM, SEL_WITHDRAW]

/-- `Approval(address indexed,address indexed,uint256)` -/
def TOPIC_APPROVAL : U256 :=
  0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925#256

/-- `Deposit(address indexed,uint256)` -/
def TOPIC_DEPOSIT : U256 :=
  0xe1fffcc4923d04b559f4d29a8bfc6cda04eb5b0d3c460751c2402c5c5cc9109c#256

/-- `Transfer(address indexed,address indexed,uint256)` -/
def TOPIC_TRANSFER : U256 :=
  0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef#256

/-- `Withdrawal(address indexed,uint256)` -/
def TOPIC_WITHDRAWAL : U256 :=
  0x7fcf532c15f0a6db0bd6d0e038bea71d30d808c7d98cb3bf7268a95bf5081b65#256

/-- The allowance `2^256 - 1`, which is never used up. -/
def UNLIMITED : U256 := BitVec.allOnes 256

/-- The gas that the recipient of a withdrawal gets. -/
def PAYMENT_GAS : Nat := 2300

/-- The bytes of `name`. -/
def NAME : ByteArray := "Wrapped Ether".toUTF8

/-- The bytes of `symbol`. -/
def SYMBOL : ByteArray := "WETH".toUTF8

/-- The value of `decimals`. -/
def DECIMALS : U256 := 18#256

/-- The storage word of a string of at most 31 bytes: its bytes from the left, and twice its length
in the last byte. -/
def shortStringWord (text : ByteArray) : U256 :=
  loadWord text 0 32 ||| BitVec.ofNat 256 (2 * text.size)

/-- The returned ABI encoding of a string of 1 to 32 bytes: the offset 32, the length, and the bytes
padded with zeros to one word. -/
def abiShortString (text : ByteArray) : ByteArray :=
  wordBytes 32#256 ++ wordBytes (BitVec.ofNat 256 text.size) ++ wordBytes (loadWord text 0 32)

/-! ## 2. What a call asks for -/

/-- The requests that WETH9 distinguishes. -/
inductive Action where
  /-- `deposit()`, or the fallback, which behaves the same. -/
  | deposit
  /-- `withdraw(wad)` -/
  | withdraw (wad : U256)
  /-- `approve(guy, wad)` -/
  | approve (guy : Address) (wad : U256)
  /-- `transferFrom(src, dst, wad)` -/
  | transferFrom (src dst : Address) (wad : U256)
  /-- `transfer(dst, wad)` -/
  | transfer (dst : Address) (wad : U256)
  /-- `totalSupply()` -/
  | totalSupply
  /-- `balanceOf(owner)` -/
  | balanceOf (owner : Address)
  /-- `allowance(owner, spender)` -/
  | allowance (owner spender : Address)
  /-- `name()` -/
  | name
  /-- `symbol()` -/
  | symbol
  /-- `decimals()` -/
  | decimals
  deriving DecidableEq

/-- Argument `i` as a number. Missing calldata bytes read as zero. -/
def wordArg (calldata : ByteArray) (i : Nat) : U256 := calldataWord calldata i

/-- Argument `i` as an address. Its upper 12 bytes are ignored. -/
def addressArg (calldata : ByteArray) (i : Nat) : Address := toAddressMasked (wordArg calldata i)

/-- What the calldata asks for. Less than 4 bytes, or an unknown selector, is a deposit. -/
def decode (calldata : ByteArray) : Action :=
  if calldata.size < 4 then .deposit
  else if calldataSelector calldata = SEL_WITHDRAW then .withdraw (wordArg calldata 0)
  else if calldataSelector calldata = SEL_APPROVE then
    .approve (addressArg calldata 0) (wordArg calldata 1)
  else if calldataSelector calldata = SEL_TRANSFER_FROM then
    .transferFrom (addressArg calldata 0) (addressArg calldata 1) (wordArg calldata 2)
  else if calldataSelector calldata = SEL_TRANSFER then
    .transfer (addressArg calldata 0) (wordArg calldata 1)
  else if calldataSelector calldata = SEL_TOTAL_SUPPLY then .totalSupply
  else if calldataSelector calldata = SEL_BALANCE_OF then .balanceOf (addressArg calldata 0)
  else if calldataSelector calldata = SEL_ALLOWANCE then
    .allowance (addressArg calldata 0) (addressArg calldata 1)
  else if calldataSelector calldata = SEL_NAME then .name
  else if calldataSelector calldata = SEL_SYMBOL then .symbol
  else if calldataSelector calldata = SEL_DECIMALS then .decimals
  else .deposit

/-- The calldata selects `deposit()`. -/
def SelectsDeposit (calldata : ByteArray) : Prop :=
  4 ≤ calldata.size ∧ calldataSelector calldata = SEL_DEPOSIT

/-- The calldata selects no function: it is shorter than 4 bytes, or its selector is unknown. -/
def SelectsNothing (calldata : ByteArray) : Prop :=
  calldata.size < 4 ∨ calldataSelector calldata ∉ SELECTORS

/-- The two readings of a deposit agree: `decode` gives `deposit` for `deposit()` and for the
fallback, and for nothing else. -/
theorem decode_eq_deposit_iff (calldata : ByteArray) :
    decode calldata = .deposit ↔ SelectsDeposit calldata ∨ SelectsNothing calldata := by
  unfold decode SelectsDeposit SelectsNothing
  by_cases short : calldata.size < 4
  · simp [short]
  · generalize calldataSelector calldata = selector
    simp only [short, false_or, Nat.le_of_not_lt short, true_and, SELECTORS, List.mem_cons,
      List.not_mem_nil, or_false, not_or, ite_false]
    constructor
    · intro h
      by_cases isDeposit : selector = SEL_DEPOSIT
      · exact .inl isDeposit
      · refine .inr ?_
        repeat' split at h
        all_goals first
          | (cases h; done)
          | exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩
    · rintro (rfl | h)
      · repeat rw [ite_eq_right (by decide)]
      · simp [h]

/-! ## 3. The ledger -/

/-- The storage of WETH9, by slot. -/
abbrev Store := U256 → U256

/-- The storage of WETH9 in a state. -/
def storeOf (state : TransactionState) : Store := storageOf state WETH

/-- The slot of `balanceOf[owner]`. -/
def balanceSlot (owner : Address) : U256 := addrMappingSlot SLOT_BALANCE_OF owner

/-- The slot of `allowance[owner][spender]`. -/
def allowanceSlot (owner spender : Address) : U256 :=
  nestedMappingSlot SLOT_ALLOWANCE owner.toU256 spender.toU256

/-- `balanceOf[owner]`, in wei. -/
def balanceOf (state : TransactionState) (owner : Address) : U256 :=
  storeOf state (balanceSlot owner)

/-- `allowance[owner][spender]`, in wei. -/
def allowance (state : TransactionState) (owner spender : Address) : U256 :=
  storeOf state (allowanceSlot owner spender)

/-- `B`, the ether that WETH9 holds, in wei. -/
def etherHeld (state : TransactionState) : Nat := state.balanceOf WETH

/-- The storage after one write. -/
def Store.set (store : Store) (slot value : U256) : Store :=
  fun other => if other = slot then value else store other

/-- `balanceOf[owner] += wad`. The addition wraps, as in the EVM; I-6 proves that it never does. -/
def credit (owner : Address) (wad : U256) (store : Store) : Store :=
  store.set (balanceSlot owner) (store (balanceSlot owner) + wad)

/-- `balanceOf[owner] -= wad` -/
def debit (owner : Address) (wad : U256) (store : Store) : Store :=
  store.set (balanceSlot owner) (store (balanceSlot owner) - wad)

/-- `allowance[owner][spender] = wad` -/
def setAllowance (owner spender : Address) (wad : U256) (store : Store) : Store :=
  store.set (allowanceSlot owner spender) wad

/-- F-5, "reverts if": the balance of `src` is too low, or `caller` is another account with a finite
allowance that is too low. -/
def TransferBlocked (caller src : Address) (wad : U256) (store : Store) : Prop :=
  store (balanceSlot src) < wad ∨
    (src ≠ caller ∧ store (allowanceSlot src caller) ≠ UNLIMITED ∧
      store (allowanceSlot src caller) < wad)

/-- F-5, the first effect: `caller` uses up a finite allowance. The owner needs none, and an
unlimited one stays. -/
def spendAllowance (caller src : Address) (wad : U256) (store : Store) : Store :=
  if src ≠ caller ∧ store (allowanceSlot src caller) ≠ UNLIMITED then
    store.set (allowanceSlot src caller) (store (allowanceSlot src caller) - wad)
  else store

/-- F-5, all effects in order: the allowance, then the debit of `src`, then the credit of `dst`.
The credit reads the balance after the debit, so a transfer to oneself changes nothing. -/
def transferEffect (caller src dst : Address) (wad : U256) (store : Store) : Store :=
  credit dst wad (debit src wad (spendAllowance caller src wad store))

/-! ## 4. Events -/

/-- An event of WETH9 with indexed addresses and one amount. -/
def event (topic0 : U256) (indexed : List Address) (wad : U256) : Log :=
  { address := WETH
    topics := U256.toBeBytes topic0 :: indexed.map fun account => U256.toBeBytes account.toU256
    data := wordBytes wad }

/-- `Deposit(dst, wad)` -/
def depositEvent (dst : Address) (wad : U256) : Log := event TOPIC_DEPOSIT [dst] wad

/-- `Withdrawal(src, wad)` -/
def withdrawalEvent (src : Address) (wad : U256) : Log := event TOPIC_WITHDRAWAL [src] wad

/-- `Approval(src, guy, wad)` -/
def approvalEvent (src guy : Address) (wad : U256) : Log := event TOPIC_APPROVAL [src, guy] wad

/-- `Transfer(src, dst, wad)` -/
def transferEvent (src dst : Address) (wad : U256) : Log := event TOPIC_TRANSFER [src, dst] wad

/-! ## 5. Calls to WETH9 and how they end -/

/-- The account of WETH9 holds the pinned runtime code. -/
def Deployed (state : TransactionState) : Prop := HoldsCode WETH CODE state

/-- `msg` is an ordinary call to the account of WETH9, from any account, with any value, calldata and
gas. A STATICCALL is included: it has `isStatic` set. -/
structure TargetsWeth (msg : Msg) : Prop where
  /-- It has WETH9 as its target. -/
  target : msg.target = some WETH
  /-- It runs on the storage and the balance of WETH9. -/
  currentTarget : msg.currentTarget = WETH
  /-- It runs the code of WETH9's own account. -/
  codeAddress : msg.codeAddress = some WETH
  /-- It brings its value along, unlike a DELEGATECALL. -/
  movesValue : msg.shouldTransferValue = true
  /-- No simulation has moved a precompile. -/
  precompiles : msg.txEnv.precompiles = some
  /-- `CALLDATASIZE` does not wrap. -/
  calldata : msg.calldata.size < 2 ^ 256

/-- `msg` is an ordinary call to WETH9, and runs the pinned runtime code. -/
def CallsWeth (msg : Msg) : Prop := msg.code = CODE ∧ TargetsWeth msg

/-- The message `msg`, sent from the state `before` with the substate `sub`, ends in `ended`.

It succeeded if `ended.error = none`. The state `ended.state` is the one that its sender sees, so
after a failure it is already rolled back. -/
def Ends (msg : Msg) (before : TransactionState) (sub : Substate) (ended : Frame) : Prop :=
  ∃ within, processMessage (Meter := Nat) TARGET_FORK msg before sub = .ok ⟨ended, within⟩

/-- The most gas that a theorem may call enough: half of what one transaction may have.

`TX_MAX_GAS_LIMIT` caps the gas of a transaction (EIP-7825). The cap includes the intrinsic gas of at
least 21,000, so no message in a transaction ever has that much, and a theorem that asked for it
would cover no real call. The other half is left for the intrinsic gas and for the contracts that
lead to the call. -/
def AFFORDABLE_GAS : Nat := TX_MAX_GAS_LIMIT / 2

/-- The circumstances let the call run: it has at least `minGas` gas, its sender holds the value
that it sends, and all ether in the world is below `2^256` wei (A-2). -/
structure Runnable (minGas : Nat) (msg : Msg) (before : TransactionState) : Prop where
  /-- It has enough gas. -/
  enough : minGas ≤ msg.gas
  /-- `GAS` does not wrap. -/
  gas : msg.gas < 2 ^ 256
  /-- Its sender holds the value. -/
  funded : msg.value.toNat ≤ before.balanceOf msg.caller
  /-- A-2. -/
  supply : before.supply < 2 ^ 256

/-- A call that `asks` for this, and succeeds, meets `post`, whatever its gas. -/
def OnSuccess (asks : Msg → TransactionState → Prop)
    (post : Msg → TransactionState → Substate → Frame → Prop) : Prop :=
  ∀ msg before sub ended, CallsWeth msg → Deployed before → asks msg before →
    Ends msg before sub ended → ended.error = none → post msg before sub ended

/-- A `bad` call never succeeds, whatever its gas. With enough gas it reverts, and then the state is
as it was before. -/
def Rejects (bad : Msg → TransactionState → Prop) : Prop :=
  (∀ msg before sub ended, CallsWeth msg → Deployed before → bad msg before →
    Ends msg before sub ended → ended.error ≠ none) ∧
  ∃ minGas, minGas ≤ AFFORDABLE_GAS ∧
    ∀ msg before sub, CallsWeth msg → Deployed before → bad msg before →
      Runnable minGas msg before → ∃ ended, Ends msg before sub ended ∧ Reverts before ended

/-- With enough gas, a `good` call succeeds. -/
def Succeeds (good : Msg → TransactionState → Prop) : Prop :=
  ∃ minGas, minGas ≤ AFFORDABLE_GAS ∧
    ∀ msg before sub, CallsWeth msg → Deployed before → good msg before →
      Runnable minGas msg before → ∃ ended, Ends msg before sub ended ∧ ended.error = none

/-- `after` is `before` with the storage of WETH9 replaced by `store`. Nothing else differs: no
account, balance or code, no other storage, and no transient storage. -/
def SetsStorage (store : Store) (before after : TransactionState) : Prop :=
  WritesStorage WETH store before after ∧
    ∀ account key, after.getTransientStorage account key = before.getTransientStorage account key

/-- The complete outcome of a successful call that sends no ether on.

In `entry`, the value of the call has reached WETH9. From there only the storage of WETH9 changes,
as `effect` says. The call emits exactly `emitted`, and returns `output`. -/
def Commits (effect : Store → Store) (emitted : Log) (output : ByteArray)
    (msg : Msg) (before : TransactionState) (sub : Substate) (ended : Frame) : Prop :=
  ∃ entry entrySub, Entered TARGET_FORK msg before sub entry entrySub ∧
    SetsStorage (effect (storeOf before)) entry ended.state ∧
    ended.substate.logs = sub.logs.push emitted ∧
    ended.substate.accountsToDelete = sub.accountsToDelete ∧
    ended.output = output

/-! ## 6. Common rules -/

/-- **Common rule.** A failed call leaves storage and logs unchanged. The state is the one before
the call, and the logs of the sender are those that it had. -/
def common_failure_changes_nothing : Prop :=
  ∀ msg before sub ended, CallsWeth msg → Deployed before →
    Ends msg before sub ended → ended.error ≠ none →
    ended.state.ReadsAs before ∧
      ∀ sender : Frame,
        (incorporateChild TARGET_FORK sender ended).substate.logs = sender.substate.logs

/-- **Common rule.** Every function except `deposit` and the fallback rejects ether (T-8). -/
def common_rejects_value : Prop :=
  Rejects fun msg _ => decode msg.calldata ≠ .deposit ∧ msg.value ≠ 0

/-! ## 7. F-1 and F-2: deposits -/

/-- The effect of a deposit: `balanceOf[caller] += CALLVALUE`, the event `Deposit`, even for a value
of zero, and no returned data. -/
def Deposits (msg : Msg) : TransactionState → Substate → Frame → Prop :=
  Commits (credit msg.caller msg.value) (depositEvent msg.caller msg.value) .empty msg

/-- **F-1**, what `deposit()` does. -/
def f1_deposit_effect : Prop :=
  OnSuccess (fun msg _ => SelectsDeposit msg.calldata) Deposits

/-- **F-1**, `deposit()` is open to anyone, with any value. -/
def f1_deposit_succeeds : Prop :=
  Succeeds fun msg _ => SelectsDeposit msg.calldata ∧ msg.isStatic = false

/-- **F-2**, calldata that selects no function behaves as F-1. -/
def f2_fallback_effect : Prop :=
  OnSuccess (fun msg _ => SelectsNothing msg.calldata) Deposits

/-- **F-2**, the fallback never reverts for an unknown selector. -/
def f2_fallback_succeeds : Prop :=
  Succeeds fun msg _ => SelectsNothing msg.calldata ∧ msg.isStatic = false

/-! ## 8. F-3: withdrawals

The recipient is arbitrary code (A-1). Its run is EthLib's `processMessage` on the message below, so
it may accept, fail, or call WETH9 again.
-/

/-- The code that runs when ether is sent to an account. -/
structure Receiver where
  /-- The account whose code runs: the recipient, or the account that it delegates to (EIP-7702). -/
  account : Address
  /-- The code. -/
  code : ByteArray
  /-- Whether it is the code of a delegate. -/
  delegated : Bool

/-- In `state`, ether sent to `recipient` runs the code of `receiver`. -/
def Receives (txEnv : TransactionEnvironment TARGET_FORK) (state : TransactionState)
    (recipient : Address) (receiver : Receiver) : Prop :=
  ∃ own, state.getAccountCode recipient = .ok own ∧
    match delegateOf txEnv recipient own with
    | none => receiver = ⟨recipient, own, false⟩
    | some delegate =>
      ∃ code, state.getAccountCode delegate = .ok code ∧ receiver = ⟨delegate, code, true⟩

/-- The message with which a withdrawal pays the caller of `msg`: a CALL with value `wad` and empty
calldata. Every field is pinned. -/
def payment (msg : Msg) (wad : U256) (gas : Nat) (receiver : Receiver) : Msg :=
  { blockEnv := msg.blockEnv
    txEnv := msg.txEnv
    caller := WETH
    target := some msg.caller
    currentTarget := msg.caller
    gas := gas
    reservoir := 0
    value := wad
    calldata := .empty
    codeAddress := some receiver.account
    code := receiver.code
    depth := msg.depth + 1
    shouldTransferValue := true
    isStatic := false
    disablePrecompiles := receiver.delegated
    isCallCode := false }

/-- The recipient of `wad` wei gets this gas: 2,300. Only a payment of zero can get less, when the
outer gas is short, because a CALL without value passes on at most 63/64 of the gas left (EIP-150). -/
def IsPaymentGas (wad : U256) (gas : Nat) : Prop :=
  gas ≤ PAYMENT_GAS ∧ (wad ≠ 0 → gas = PAYMENT_GAS)

/-- **F-3**, what `withdraw(wad)` does when it succeeds, for an arbitrary recipient.

1. The balance of the caller covers `wad`, and it is reduced first. Nothing else has changed then.
2. From that state, a CALL pays `wad` wei to the caller, with empty calldata and 2,300 gas.
3. That payment succeeded, so a failed transfer is never ignored (T-4). The state that it leaves is
   the final state.
4. The event `Withdrawal` comes after all that the recipient logged. No data is returned. -/
def f3_withdraw_effect : Prop :=
  ∀ wad, OnSuccess (fun msg _ => decode msg.calldata = .withdraw wad) fun msg before sub ended =>
    msg.value = 0 ∧ wad ≤ balanceOf before msg.caller ∧
    ∃ debited paymentSub gas receiver paid,
      SetsStorage (debit msg.caller wad (storeOf before)) before debited ∧
      IsPaymentGas wad gas ∧
      Receives msg.txEnv before msg.caller receiver ∧ paymentSub.logs = #[] ∧
      Ends (payment msg wad gas receiver) debited paymentSub paid ∧
      paid.error = none ∧
      ended.state.ReadsAs paid.state ∧
      ended.substate.logs =
        (sub.logs ++ paid.substate.logs).push (withdrawalEvent msg.caller wad) ∧
      ended.output = .empty

/-- **F-3**, reverts if `balanceOf[caller] < wad`. -/
def f3_withdraw_rejects : Prop :=
  Rejects fun msg before =>
    ∃ wad, decode msg.calldata = .withdraw wad ∧ balanceOf before msg.caller < wad

/-- **F-3**, with enough gas and a covered `wad`, the payment alone decides the outcome.

If the EVM cannot make the CALL, because WETH9 holds too little ether or the call is too deep, the
withdrawal reverts. Otherwise it succeeds if the recipient accepts exactly 2,300 gas and `wad` wei,
and it reverts if the recipient fails. This includes `wad = 0`.

`HasCodes` says that EthLib's state knows the code of every account. -/
def f3_withdraw_follows_payment : Prop :=
  ∃ minGas, minGas ≤ AFFORDABLE_GAS ∧
    ∀ msg before sub wad, CallsWeth msg → Deployed before → HasCodes before →
      decode msg.calldata = .withdraw wad → msg.value = 0 → msg.isStatic = false →
      wad ≤ balanceOf before msg.caller → Runnable minGas msg before →
      (etherHeld before < wad.toNat ∨ STACK_DEPTH_LIMIT ≤ msg.depth →
        ∃ ended, Ends msg before sub ended ∧ Reverts before ended) ∧
      (wad.toNat ≤ etherHeld before → msg.depth < STACK_DEPTH_LIMIT →
        ∃ debited paymentSub receiver,
          SetsStorage (debit msg.caller wad (storeOf before)) before debited ∧
          Receives msg.txEnv before msg.caller receiver ∧ paymentSub.logs = #[] ∧
          ∀ paid, Ends (payment msg wad PAYMENT_GAS receiver) debited paymentSub paid →
            ∃ ended, Ends msg before sub ended ∧
              (paid.error = none → ended.error = none) ∧
              (paid.error ≠ none → Reverts before ended))

/-! ## 9. F-4: approvals -/

/-- **F-4**, what `approve(guy, wad)` does: it overwrites `allowance[caller][guy]`, emits `Approval`
and returns `true`. -/
def f4_approve_effect : Prop :=
  ∀ guy wad, OnSuccess (fun msg _ => decode msg.calldata = .approve guy wad) fun msg =>
    Commits (setAllowance msg.caller guy wad) (approvalEvent msg.caller guy wad) (wordBytes 1#256)
      msg

/-- **F-4**, `approve` has no condition of its own. -/
def f4_approve_succeeds : Prop :=
  Succeeds fun msg _ =>
    (∃ guy wad, decode msg.calldata = .approve guy wad) ∧ msg.value = 0 ∧ msg.isStatic = false

/-! ## 10. F-5 and F-6: transfers -/

/-- **F-5**, what `transferFrom(src, dst, wad)` does: the effects in order, the event `Transfer`, and
the result `true`.

When `src = dst`, the balance is unchanged (T-2). That conclusion needs the one storage slot that the
call may also write, the allowance, to differ from the slot of the balance. -/
def f5_transferFrom_effect : Prop :=
  ∀ src dst wad, OnSuccess (fun msg _ => decode msg.calldata = .transferFrom src dst wad)
    fun msg before sub ended =>
      Commits (transferEffect msg.caller src dst wad) (transferEvent src dst wad) (wordBytes 1#256)
        msg before sub ended ∧
      (src = dst → balanceSlot src ≠ allowanceSlot src msg.caller →
        balanceOf ended.state src = balanceOf before src)

/-- **F-5**, reverts if the balance, or a finite allowance of another account, is too low. -/
def f5_transferFrom_rejects : Prop :=
  Rejects fun msg before => ∃ src dst wad, decode msg.calldata = .transferFrom src dst wad ∧
    TransferBlocked msg.caller src wad (storeOf before)

/-- **F-5**, succeeds in every other case. -/
def f5_transferFrom_succeeds : Prop :=
  Succeeds fun msg before =>
    (∃ src dst wad, decode msg.calldata = .transferFrom src dst wad ∧
      ¬TransferBlocked msg.caller src wad (storeOf before)) ∧
    msg.value = 0 ∧ msg.isStatic = false

/-- **F-6**, what `transfer(dst, wad)` does: it moves `wad` from the caller to `dst`. No allowance is
written, and none appears in the conditions below, so none matters. -/
def f6_transfer_effect : Prop :=
  ∀ dst wad, OnSuccess (fun msg _ => decode msg.calldata = .transfer dst wad)
    fun msg before sub ended =>
      Commits (fun store => credit dst wad (debit msg.caller wad store))
        (transferEvent msg.caller dst wad) (wordBytes 1#256) msg before sub ended ∧
      (msg.caller = dst → balanceOf ended.state dst = balanceOf before dst)

/-- **F-6**, reverts if `balanceOf[caller] < wad`. -/
def f6_transfer_rejects : Prop :=
  Rejects fun msg before =>
    ∃ dst wad, decode msg.calldata = .transfer dst wad ∧ balanceOf before msg.caller < wad

/-- **F-6**, succeeds in every other case, whatever the allowances are. -/
def f6_transfer_succeeds : Prop :=
  Succeeds fun msg before =>
    (∃ dst wad, decode msg.calldata = .transfer dst wad ∧ wad ≤ balanceOf before msg.caller) ∧
    msg.value = 0 ∧ msg.isStatic = false

/-! ## 11. F-7: getters -/

/-- The word that a getter returns, for the getters that return one word.

`totalSupply` is the ether that WETH9 holds, not the sum of the balances (Q-1). `decimals` is a
`uint8`, the lowest byte of its slot. -/
def getterWord (before : TransactionState) : Action → Option U256
  | .totalSupply => some (before.getAccount WETH).balance
  | .balanceOf owner => some (balanceOf before owner)
  | .allowance owner spender => some (allowance before owner spender)
  | .decimals => some (storeOf before SLOT_DECIMALS &&& 0xff#256)
  | _ => none

/-- The string that a getter returns, if its slot holds that string. -/
def getterString (before : TransactionState) (action : Action) (text : ByteArray) : Prop :=
  (action = .name ∧ text = NAME ∧ storeOf before SLOT_NAME = shortStringWord NAME) ∨
    (action = .symbol ∧ text = SYMBOL ∧ storeOf before SLOT_SYMBOL = shortStringWord SYMBOL)

/-- **F-7**, `totalSupply`, `balanceOf`, `allowance` and `decimals` return their values. They write
no storage and no log. -/
def f7_words_effect : Prop :=
  ∀ word, OnSuccess (fun msg before => getterWord before (decode msg.calldata) = some word)
    fun _ before sub ended => ReturnsWord word ended ∧ ReadOnly before sub ended

/-- **F-7**, `name` returns "Wrapped Ether" and `symbol` returns "WETH". They write no storage and no
log.

`Weth9Verify.Spec.System.i1_solvency_reachable` proves that the slots hold these strings in every
reachable state. -/
def f7_strings_effect : Prop :=
  ∀ text, OnSuccess (fun msg before => getterString before (decode msg.calldata) text)
    fun _ before sub ended => ended.output = abiShortString text ∧ ReadOnly before sub ended

/-- **F-7**, every getter succeeds, also under STATICCALL. -/
def f7_getters_succeed : Prop :=
  Succeeds fun msg before =>
    ((∃ word, getterWord before (decode msg.calldata) = some word) ∨
      ∃ text, getterString before (decode msg.calldata) text) ∧ msg.value = 0

end Weth9Verify.Spec.Weth9
