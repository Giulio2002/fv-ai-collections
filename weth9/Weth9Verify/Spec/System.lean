import EthLib.Execution.Proofs.Transactions.StorageInvariant
import Weth9Verify.Spec.Weth9

/-!
# System specification (`Weth9Verify.Spec.System`)

The security invariants I-1 to I-7 of `docs/SPEC.md`, for WETH9 in a world of arbitrary accounts.
Written from `docs/SPEC.md` and `docs/THREAT_MODEL.md` alone, blind to the bytecode.

STRICT RULE: `Spec/` modules MUST NEVER import `Proofs/`.

## The sum of all balances

`S` is the sum of `balanceOf` over all addresses. Solidity stores an entry of a mapping at a
Keccak-256 hash of its key. There are more pairs of addresses than slots, so some allowances share a
slot, and among `2^160` balances collisions are to be expected too. A theorem that assumed that all
slots differ would be vacuous.

So each theorem names a finite list `users`, which contains every account that takes part, and
assumes only that the ledger entries of these accounts have different slots (`SlotsApart`). For given
accounts, that fails only if they exhibit a collision, or a preimage of the numbers 0, 1 or 2.
`i1_solvency_reachable` also proves that every other slot of the ledger is zero, so the sum over
`users` is `S`.

## Runs

A `Launch` is any message that anyone but WETH9 sends: a call to any account with any code, or a
contract creation. Its run includes all nested calls, at any depth, so an attacker contract that
calls WETH9 many times, or from inside a withdrawal, is one `Launch`.

* `run.Visits evm`: the run goes through the frame `evm`, in any contract and at any depth.
* `run.EntersWeth evm`: `evm` is the start of a call to WETH9 in the run, with its value received.
* `run.EndsIn ended`: the run ends in `ended`.

No theorem here bounds the gas from below, except the liveness theorems of I-7. There, the gas that
is enough is at most `AFFORDABLE_GAS`, which one transaction can supply.
-/

-- A misspelt name must be an error, not a new variable.
set_option autoImplicit false

namespace Weth9Verify.Spec.System

open EthLib.Base (Address U256 byteAtOrZero toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts (TX_BASE TX_MAX_GAS_LIMIT)
open EthLib.Execution.Evm.Logic (Reaches StepBy)
open EthLib.Execution.State (BlockState EMPTY_CODE_HASH TransactionState)
open EthLib.Execution.Transactions (BlockGas HasCodes Included Transaction TransactionAll
  TransactionApart TransactionOutput checkInclusion processTransaction)
open Weth9Verify.Evm
open Weth9Verify.Code.Weth9
open Weth9Verify.Spec.Weth9

/-! ## 1. Deployment -/

/-- Number of contracts enrolled in `weth9`. -/
def CONTRACT_COUNT : Nat := 1

/-- Every enrolled address holds its pinned `CODE`. WETH9 is the only one. -/
def SystemDeployed (state : TransactionState) : Prop :=
  HoldsCode DEPLOYED_ADDRESS CODE state

/-- The slots of `name`, `symbol` and `decimals`. -/
def METADATA_SLOTS : List U256 := [SLOT_NAME, SLOT_SYMBOL, SLOT_DECIMALS]

/-- The slots of `name`, `symbol` and `decimals` hold what `docs/SPEC.md` says. -/
structure MetadataIntact (state : TransactionState) : Prop where
  /-- `name` is "Wrapped Ether". -/
  name : storeOf state SLOT_NAME = shortStringWord NAME
  /-- `symbol` is "WETH". -/
  symbol : storeOf state SLOT_SYMBOL = shortStringWord SYMBOL
  /-- `decimals` is 18. -/
  decimals : storeOf state SLOT_DECIMALS = DECIMALS

/-- The state right after deployment: the code and the metadata are in place, and all other storage
is zero, so no balance and no allowance exists. The contract may already hold ether, which someone
sent to its address before. -/
def FreshlyDeployed (state : TransactionState) : Prop :=
  SystemDeployed state ∧ MetadataIntact state ∧
    ∀ slot, slot ∉ METADATA_SLOTS → storeOf state slot = 0

/-! ## 2. The ledger of a finite set of users -/

/-- An entry of the ledger. -/
inductive Entry where
  /-- `balanceOf[owner]` -/
  | balance (owner : Address)
  /-- `allowance[owner][spender]` -/
  | allowance (owner spender : Address)

/-- The storage slot of an entry. -/
def Entry.slot : Entry → U256
  | .balance owner => balanceSlot owner
  | .allowance owner spender => allowanceSlot owner spender

/-- The entry belongs to `users` alone. -/
def Entry.Within (users : List Address) : Entry → Prop
  | .balance owner => owner ∈ users
  | .allowance owner spender => owner ∈ users ∧ spender ∈ users

/-- `users` lists accounts without repetition, and Keccak-256 gives their ledger entries different
slots, away from the metadata. -/
structure SlotsApart (users : List Address) : Prop where
  /-- No account is listed twice. -/
  nodup : users.Nodup
  /-- Different entries have different slots. -/
  distinct : ∀ a b : Entry, a.Within users → b.Within users → a.slot = b.slot → a = b
  /-- No entry is in slot 0, 1 or 2. -/
  metadata : ∀ a : Entry, a.Within users → a.slot ∉ METADATA_SLOTS

/-- `S`, the sum of the balances of `users`, in wei. It is a natural number, so it never wraps. -/
def totalBalance (users : List Address) (state : TransactionState) : Nat :=
  (users.map fun owner => (balanceOf state owner).toNat).sum

/-- The invariant of I-1: `S ≤ B`. -/
def Solvent (users : List Address) (state : TransactionState) : Prop :=
  totalBalance users state ≤ etherHeld state

/-- Apart from the metadata and the entries of `users`, the storage of WETH9 is zero. So nobody else
has a balance, and `totalBalance users` is the sum over all addresses. -/
def CoversLedger (users : List Address) (state : TransactionState) : Prop :=
  ∀ slot, slot ∉ METADATA_SLOTS → (∀ entry : Entry, entry.Within users → entry.slot ≠ slot) →
    storeOf state slot = 0

/-! ## 3. Runs of arbitrary messages -/

/-- A message, with the state and the substate from which it starts.

A message with a target is a call. A message without one creates a contract. -/
structure Launch where
  /-- The message. -/
  msg : Msg
  /-- The state before it. -/
  before : TransactionState
  /-- What the transaction has accrued before it, such as logs and accessed addresses. -/
  sub : Substate

namespace Launch

/-- The start of the run, from which EthLib defines the frames that it reaches. -/
def start (run : Launch) : BurnStart TARGET_FORK Nat :=
  match run.msg.target with
  | some _ => .call run.msg run.before run.sub (GasMeter.start run.msg.gas run.msg.reservoir)
  | none => .create run.msg run.before run.sub (GasMeter.start run.msg.gas run.msg.reservoir)

/-- The run ends in `ended`, by EthLib's `processMessage` or `processCreateMessage`. After a failure,
`ended.state` is already rolled back. -/
def EndsIn (run : Launch) (ended : Frame) : Prop :=
  match run.msg.target with
  | some _ => Ends run.msg run.before run.sub ended
  | none => ∃ within, processCreateMessage (Meter := Nat) TARGET_FORK run.msg run.before run.sub =
      .ok ⟨ended, within⟩

/-- The run goes through the frame `evm`, in any contract and at any depth. -/
def Visits (run : Launch) (evm : Frame) : Prop := RunReaches TARGET_FORK Nat run.start evm

/-- In the run, a call to WETH9 starts with the frame `evm`. The value of the call has arrived, and
no instruction has run yet. -/
def EntersWeth (run : Launch) (evm : Frame) : Prop :=
  run.Visits evm ∧ evm.message.currentTarget = WETH ∧
    evm = startFrame evm.message evm.state evm.substate evm.gas

end Launch

/-- Anyone but WETH9 may send `msg`. If it runs at WETH9, it is an ordinary call. -/
structure FromOutside (msg : Msg) : Prop where
  /-- WETH9 does not send it. -/
  sender : msg.caller ≠ WETH
  /-- No simulation has moved a precompile. -/
  precompiles : msg.txEnv.precompiles = some
  /-- At WETH9, it runs the pinned code and brings its value. -/
  ordinary : msg.currentTarget = WETH → CallsWeth msg
  /-- A creation names no account whose code runs. -/
  creation : msg.target = none → msg.codeAddress = none

/-- The accounts, besides the caller, whose ledger entries an action may write. -/
def affected : Action → List Address
  | .approve guy _ => [guy]
  | .transferFrom src dst _ => [src, dst]
  | .transfer dst _ => [dst]
  | _ => []

/-- A call to WETH9 has its caller, and the accounts whose entries it may write, among `users`. -/
def Involves (users : List Address) (msg : Msg) : Prop :=
  msg.caller ∈ users ∧ ∀ account ∈ affected (decode msg.calldata), account ∈ users

/-- If `evm` is a frame of WETH9, its call involves only `users`. -/
def KnownUsers (users : List Address) (evm : Frame) : Prop :=
  evm.message.currentTarget = WETH → Involves users evm.message

/-- In the run, only `users` take part in calls to WETH9, and nobody finds a collision with its code. -/
structure RunWithin (users : List Address) (run : Launch) : Prop where
  /-- Every call to WETH9 in the run involves only `users`. -/
  users : ∀ evm, run.Visits evm → KnownUsers users evm
  /-- No frame of the run outputs another code with the hash of WETH9's code. -/
  code : NoCollision CODE run.start

/-- Any run that starts from a state where WETH9 is deployed and I-1 holds. Anyone but WETH9 sends its
message, and `users` contains every account that takes part.

`i1_solvency_reachable` proves that I-1 holds in every reachable state, so `Solvent` is no
restriction. -/
def Admissible (users : List Address) (run : Launch) : Prop :=
  SystemDeployed run.before ∧ Solvent users run.before ∧ FromOutside run.msg ∧ SlotsApart users ∧
    RunWithin users run

/-- The run from `start` ends in `ended`, and `calls` are the calls to WETH9 in it that succeed and that no failure
around them takes back, in the order in which they start. The rules are those of EthLib's `RunBurns`.

A call that fails, or that a failure around it rolls back, is not in the list. So no account can put a call
there that changes nothing because it failed. -/
inductive Effective : BurnStart TARGET_FORK Nat → Frame → List Frame → Prop
  | stopped (evm : Frame) (h : evm.running = false) : Effective (.frame evm) evm []
  | halt {evm : Frame} {error : EvmError} (running : evm.running = true)
      (h : step TARGET_FORK evm = .error error) (notAborts : error.aborts = false) :
      Effective (.frame evm) (exceptionalHalt evm error) []
  | next {evm after ended : Frame} {calls : List Frame} (running : evm.running = true)
      (h : step TARGET_FORK evm = .ok (.next after)) (tail : Effective (.frame after) ended calls) :
      Effective (.frame evm) ended calls
  | child {evm caller child after ended : Frame} {message : Msg} {resume : Frame → Except EvmError Frame}
      {inner rest : List Frame} (running : evm.running = true)
      (h : step TARGET_FORK evm = .ok (.child caller message resume))
      (run : Effective (BurnStart.child caller message) child inner) (resumed : resume child = .ok after)
      (tail : Effective (.frame after) ended rest) : Effective (.frame evm) ended (inner ++ rest)
  | failedResume {evm caller child : Frame} {message : Msg} {resume : Frame → Except EvmError Frame}
      {inner : List Frame} {error : EvmError} (running : evm.running = true)
      (h : step TARGET_FORK evm = .ok (.child caller message resume))
      (run : Effective (BurnStart.child caller message) child inner) (resumed : resume child = .error error)
      (notAborts : error.aborts = false) : Effective (.frame evm) (exceptionalHalt evm error) []
  | body {evm ended : Frame} {calls : List Frame} (selected : precompileAddress TARGET_FORK evm.message = none)
      (run : Effective (.frame evm) ended calls) : Effective (.body evm) ended calls
  | precompile {evm ended : Frame} {address : Nat}
      (selected : precompileAddress TARGET_FORK evm.message = some address)
      (ran : ∃ log, RunBurns TARGET_FORK Nat (.body evm) ended log) :
      Effective (.body evm) ended []
  | callFails {message : Msg} {state entry : TransactionState} {sub entrySub : Substate} {meter : Nat} {last : Frame}
      {calls : List Frame} (entered : Entered TARGET_FORK message state sub entry entrySub)
      (run : Effective (.body (startFrame message entry entrySub meter)) last calls)
      (block : last.state.blockState = state.blockState) (error : last.error ≠ none) :
      Effective (.call message state sub meter) (rollbackOnError state last) []
  | call {message : Msg} {state entry : TransactionState} {sub entrySub : Substate} {meter : Nat} {last : Frame}
      {calls : List Frame} (entered : Entered TARGET_FORK message state sub entry entrySub)
      (run : Effective (.body (startFrame message entry entrySub meter)) last calls)
      (block : last.state.blockState = state.blockState) (ok : last.error = none) :
      Effective (.call message state sub meter) (rollbackOnError state last)
        (if message.currentTarget = WETH ∧ precompileAddress TARGET_FORK message = none then
          startFrame message entry entrySub meter :: calls else calls)
  | createFails {message : Msg} {state prepared : TransactionState} {sub : Substate} {meter : Nat} {evm after : Frame}
      {calls : List Frame} (preparation : prepareCreation TARGET_FORK state message.currentTarget = .ok prepared)
      (run : Effective (.call message prepared sub meter) evm calls)
      (deposit : depositCode TARGET_FORK state evm = .ok after) (error : after.error ≠ none) :
      Effective (.create message state sub meter) after []
  | create {message : Msg} {state prepared : TransactionState} {sub : Substate} {meter : Nat} {evm after : Frame}
      {calls : List Frame} (preparation : prepareCreation TARGET_FORK state message.currentTarget = .ok prepared)
      (run : Effective (.call message prepared sub meter) evm calls)
      (deposit : depositCode TARGET_FORK state evm = .ok after) (ok : after.error = none) :
      Effective (.create message state sub meter) after calls

/-- The calls, one after the other, take the ledger from `before` to `after`. Each starts from the ledger that
the calls before it left, passes the checks of its function, and has exactly the effect of its function. -/
def Chain : List Frame → Store → Store → Prop
  | [], before, after => after = before
  | evm :: rest, before, after => storeOf evm.state = before ∧ ∃ next, Chain rest next after ∧
      match decode evm.message.calldata with
      | .deposit => next = credit evm.message.caller evm.message.value before
      | .withdraw wad => evm.message.value = 0 ∧ wad ≤ before (balanceSlot evm.message.caller) ∧
          next = debit evm.message.caller wad before
      | .approve guy wad => evm.message.value = 0 ∧ next = setAllowance evm.message.caller guy wad before
      | .transferFrom src dst wad => evm.message.value = 0 ∧
          ¬TransferBlocked evm.message.caller src wad before ∧
          next = transferEffect evm.message.caller src dst wad before
      | .transfer dst wad => evm.message.value = 0 ∧ wad ≤ before (balanceSlot evm.message.caller) ∧
          next = credit dst wad (debit evm.message.caller wad before)
      | _ => evm.message.value = 0 ∧ next = before

/-! ## 4. I-1: solvency -/

/-- The size in bytes of the enrolled runtime code, from `docs/SPEC.md`. -/
def RUNTIME_SIZE : Nat := 3124

/-- The Keccak-256 hash of the enrolled runtime code, from `docs/SPEC.md`. -/
def RUNTIME_HASH : U256 :=
  0xd0a06b12ac47863b5c7be4185c2deaad1c61557033f56c7d4ea74429cbb25e23#256

/-- **I-1**, the contract in question. The pinned code is the enrolled runtime code. -/
def i1_documented_runtime : Prop :=
  CODE.size = RUNTIME_SIZE ∧ keccak CODE = RUNTIME_HASH

/-- **I-1**, the base case. A fresh deployment exists, and in each one `S = 0`, so `S ≤ B`. -/
def i1_base_case : Prop :=
  (∃ state, FreshlyDeployed state) ∧
    ∀ users state, SlotsApart users → FreshlyDeployed state →
      totalBalance users state = 0 ∧ Solvent users state

/-- **I-1**, the step. No message, with whatever nested calls, ends the solvency of WETH9. -/
def i1_solvency_preserved : Prop :=
  ∀ users run ended, Admissible users run → run.EndsIn ended →
    SystemDeployed ended.state ∧ Solvent users ended.state

/-- **I-1**, during a run. WETH9 is solvent whenever any other code runs. In particular it is solvent
in every frame of the recipient while the CALL of `withdraw` executes, and in all that it calls.

When a call to WETH9 starts, its value has arrived but is not credited yet, so `S + CALLVALUE ≤ B`. -/
def i1_solvency_during_run : Prop :=
  ∀ users run evm, Admissible users run →
    (run.Visits evm → evm.message.currentTarget ≠ WETH → Solvent users evm.state) ∧
    (run.EntersWeth evm →
      totalBalance users evm.state + evm.message.value.toNat ≤ etherHeld evm.state)

/-- What the protocol does between messages: it moves on to the next transaction or block, and pays
withdrawals and rewards. It does not run or replace WETH9's code, write its storage, or lower its
balance. Rewards may raise the balance, which is one way to force ether in. -/
structure ProtocolStep (before after : TransactionState) : Prop where
  /-- The code stays. -/
  code : SystemDeployed after
  /-- The storage of WETH9 stays. -/
  storage : storeOf after = storeOf before
  /-- The balance of WETH9 does not fall. -/
  ether : etherHeld before ≤ etherHeld after

/-- The states that WETH9 can reach from its deployment, with only `users` taking part. -/
inductive Reachable (users : List Address) : TransactionState → Prop where
  /-- The deployment. -/
  | deployment {state : TransactionState} : FreshlyDeployed state → Reachable users state
  /-- Any message from outside, also in the middle of a transaction. -/
  | message {run : Launch} {ended : Frame} : Reachable users run.before → FromOutside run.msg →
      RunWithin users run → run.EndsIn ended → Reachable users ended.state
  /-- Any transaction that a block may include, with its fees, refunds and authorizations. -/
  | transaction {env : BlockEnvironment TARGET_FORK} {block : BlockState} {used : BlockGas}
      {tx : Transaction} {included : Included} {out : TransactionOutput} :
      Reachable users (.ofBlock block) →
      checkInclusion env.chainId env used (.ofBlock block) tx = .ok included →
      tx.data.size < 2 ^ 256 →
      processTransaction env block included tx = .ok out →
      TransactionApart CODE env block included tx out →
      TransactionAll Nat (KnownUsers users) env block included tx out →
      Reachable users out.state
  /-- What happens between transactions. -/
  | protocol {before after : TransactionState} : Reachable users before →
      ProtocolStep before after → Reachable users after

/-- **I-1**, in full: `S ≤ B` in every reachable state.

`CoversLedger` makes the sum over `users` the sum over all addresses. The metadata never changes,
which is what `name`, `symbol` and `decimals` rely on in F-7. -/
def i1_solvency_reachable : Prop :=
  ∀ users state, SlotsApart users → Reachable users state →
    SystemDeployed state ∧ Solvent users state ∧ CoversLedger users state ∧ MetadataIntact state

/-! ## 5. I-2: exact flow -/

/-- The frame is about to force ether on WETH9 without calling it: a SELFDESTRUCT that names WETH9 as
its beneficiary. Within a message, there is no other way. -/
def ForcesEther (evm : Frame) : Prop :=
  evm.running = true ∧ byteAtOrZero evm.code evm.pc = 0xff ∧
    ∃ beneficiary rest, evm.stack.val = beneficiary :: rest ∧ toAddressMasked beneficiary = WETH

/-- **I-2**, for any run, with all nested calls. `B - S` never falls, and it is constant if no ether
is forced in. So `S` and `B` change by the same amount.

It is stated with sums, because `B - S` would hide a negative value. -/
def i2_exact_flow : Prop :=
  ∀ users run ended, Admissible users run → run.EndsIn ended →
    etherHeld run.before + totalBalance users ended.state ≤
      etherHeld ended.state + totalBalance users run.before ∧
    ((∀ evm, run.Visits evm → ¬ForcesEther evm) →
      etherHeld run.before + totalBalance users ended.state =
        etherHeld ended.state + totalBalance users run.before)

/-- **I-2**, by function. A direct call that succeeds changes both `S` and `B` by

* `+CALLVALUE` for `deposit` and the fallback;
* `-wad` for `withdraw(wad)`, if no other call enters WETH9 and no ether is forced in meanwhile.
  `i2_exact_flow` covers the calls that do;
* zero for every other function. -/
def i2_flow_by_function : Prop :=
  ∀ users run ended, Admissible users run → CallsWeth run.msg →
    run.EndsIn ended → ended.error = none →
    (decode run.msg.calldata = .deposit →
      totalBalance users ended.state = totalBalance users run.before + run.msg.value.toNat ∧
        etherHeld ended.state = etherHeld run.before + run.msg.value.toNat) ∧
    (∀ wad, decode run.msg.calldata = .withdraw wad →
      (∀ evm, run.EntersWeth evm → evm.message = run.msg) →
      (∀ evm, run.Visits evm → ¬ForcesEther evm) →
      totalBalance users ended.state + wad.toNat = totalBalance users run.before ∧
        etherHeld ended.state + wad.toNat = etherHeld run.before) ∧
    (decode run.msg.calldata ≠ .deposit → (∀ wad, decode run.msg.calldata ≠ .withdraw wad) →
      totalBalance users ended.state = totalBalance users run.before ∧
        etherHeld ended.state = etherHeld run.before)

/-! ## 6. I-3 and I-4: who may change what -/

/-- The call to WETH9 that starts with `evm` may lower `balanceOf[owner]`:

* it is `withdraw` or `transfer`, and `owner` is the caller; or
* it is `transferFrom` with `owner` as the source, and the caller is `owner` or has a sufficient
  allowance. -/
def MayDebit (owner : Address) (evm : Frame) : Prop :=
  (evm.message.caller = owner ∧
    ((∃ wad, wad ≠ 0 ∧ decode evm.message.calldata = .withdraw wad) ∨
      ∃ dst wad, wad ≠ 0 ∧ decode evm.message.calldata = .transfer dst wad)) ∨
  ∃ dst wad, wad ≠ 0 ∧ decode evm.message.calldata = .transferFrom owner dst wad ∧
    (evm.message.caller = owner ∨ allowance evm.state owner evm.message.caller = UNLIMITED ∨
      wad ≤ allowance evm.state owner evm.message.caller)

/-- **I-3**. If a run lowers the balance of `owner`, then a call in it was entitled to do so, succeeded,
and was not rolled back. -/
def i3_no_unauthorised_debit : Prop :=
  ∀ users run ended owner, Admissible users run → run.EndsIn ended → owner ∈ users →
    ∃ calls, Effective run.start ended calls ∧
      (balanceOf ended.state owner < balanceOf run.before owner → ∃ evm ∈ calls, MayDebit owner evm)

/-- **I-3** and **I-4**, no storage collision (T-6). A run writes only the ledger entries of the
accounts that take part. In particular, it never writes `name`, `symbol` or `decimals`. -/
def i3_storage_confined : Prop :=
  ∀ users run ended, Admissible users run → run.EndsIn ended →
    ∀ slot, (∀ entry : Entry, entry.Within users → entry.slot ≠ slot) →
      storeOf ended.state slot = storeOf run.before slot

/-- The call is `approve(spender, _)` by `owner`. -/
def Approves (owner spender : Address) (evm : Frame) : Prop :=
  evm.message.caller = owner ∧ ∃ wad, decode evm.message.calldata = .approve spender wad

/-- The call is `transferFrom(owner, _, _)` by `spender`, who is another account. -/
def Spends (owner spender : Address) (evm : Frame) : Prop :=
  evm.message.caller = spender ∧ spender ≠ owner ∧
    ∃ dst wad, decode evm.message.calldata = .transferFrom owner dst wad

/-- **I-4**, for any run. As long as no `approve` by `owner` for `spender` takes effect:

* the allowance never rises;
* an unlimited allowance stays unlimited (T-5);
* the allowance does not change at all unless a `transferFrom` on `owner` by `spender` takes effect. -/
def i4_allowance_integrity : Prop :=
  ∀ users run ended owner spender, Admissible users run → run.EndsIn ended →
    owner ∈ users → spender ∈ users →
    ∃ calls, Effective run.start ended calls ∧
      ((∀ evm ∈ calls, ¬Approves owner spender evm) →
        allowance ended.state owner spender ≤ allowance run.before owner spender ∧
        (allowance run.before owner spender = UNLIMITED →
          allowance ended.state owner spender = UNLIMITED) ∧
        ((∀ evm ∈ calls, ¬Spends owner spender evm) →
          allowance ended.state owner spender = allowance run.before owner spender))

/-- `allowance[owner][spender]` after `caller` has asked for the action: the new value after an
`approve` by `owner` for `spender`, `wad` less after a `transferFrom` by `spender` with a finite
allowance, and otherwise the old value. -/
def allowanceAfter (before : TransactionState) (owner spender caller : Address) : Action → U256
  | .approve guy wad =>
    if caller = owner ∧ guy = spender then wad else allowance before owner spender
  | .transferFrom src _ wad =>
    if src = owner ∧ caller = spender ∧ spender ≠ owner ∧
        allowance before owner spender ≠ UNLIMITED then
      allowance before owner spender - wad
    else allowance before owner spender
  | _ => allowance before owner spender

/-- **I-4**, by function: the exact change of each allowance by a direct call that succeeds. A
withdrawal is left to `i4_allowance_integrity`, because its recipient may call WETH9. -/
def i4_allowance_by_function : Prop :=
  ∀ users run ended owner spender, Admissible users run → CallsWeth run.msg →
    run.EndsIn ended → ended.error = none → owner ∈ users → spender ∈ users →
    (∀ wad, decode run.msg.calldata ≠ .withdraw wad) →
    allowance ended.state owner spender =
      allowanceAfter run.before owner spender run.msg.caller (decode run.msg.calldata)

/-! ## 7. I-5: reentrancy

EthLib hands each message of a frame to a `MessageRunner`, which returns the frame that ends it. The
theorems below hold for every runner, not only for the EVM. A runner may return any state after any
number of nested calls, and nothing ties it to the gas of the message. So the theorems cannot rely on
the 2,300-gas limit.

They start from `entry`, the state in which the value of the call has arrived.
-/

/-- The frame `start` runs to `ended`, and `runChild` runs the messages that it sends. -/
def RunsWith {bound : Nat} (runChild : MessageRunner TARGET_FORK Nat bound) (start ended : Frame) :
    Prop :=
  ∃ within, runFrame (step TARGET_FORK) (step_decreases TARGET_FORK) bound runChild start within =
    .ok ended

/-- In that run, the frame `sender` sends the message `sent`, and its callee ends in `paid`. -/
def CallsOut {bound : Nat} (runChild : MessageRunner TARGET_FORK Nat bound) (start sender : Frame)
    (sent : Msg) (paid : Frame) : Prop :=
  ∃ evm resume fits within,
    Reaches (StepBy TARGET_FORK bound runChild) start evm ∧ evm.running = true ∧
    step TARGET_FORK evm = .ok (.child sender sent resume) ∧
    runChild sender sent fits = .ok ⟨paid, within⟩

/-- **I-5**, the balance is reduced before the payment.

Take any call to WETH9 and any runner. Whenever WETH9 sends a message, the call is a withdrawal, the
message is its payment, and the state is `entry` with only the balance of the caller reduced by `wad`.
So WETH9 sends at most one message per call: after an arbitrary callee has returned, the state would
no longer be that one. -/
def i5_debits_before_paying : Prop :=
  ∀ (bound : Nat) (runChild : MessageRunner TARGET_FORK Nat bound) (msg : Msg)
    (entry : TransactionState) (sub : Substate) (gas : Nat) (evm sender : Frame) (sent : Msg)
    (resume : Frame → Except EvmError Frame),
    CallsWeth msg →
    Reaches (StepBy TARGET_FORK bound runChild) (startFrame msg entry sub gas) evm →
    evm.running = true → step TARGET_FORK evm = .ok (.child sender sent resume) →
    ∃ wad paymentGas receiver,
      decode msg.calldata = .withdraw wad ∧ msg.value = 0 ∧ wad ≤ balanceOf entry msg.caller ∧
      IsPaymentGas wad paymentGas ∧ Receives msg.txEnv entry msg.caller receiver ∧
      sent = payment msg wad paymentGas receiver ∧
      SetsStorage (debit msg.caller wad (storeOf entry)) entry sender.state

/-- **I-5**, nothing is written after the payment.

A withdrawal that succeeds ends in the state that its callee left, whatever the callee did. So WETH9
never overwrites a balance with one that it computed before the payment. -/
def i5_writes_nothing_after_paying : Prop :=
  ∀ (bound : Nat) (runChild : MessageRunner TARGET_FORK Nat bound) (msg : Msg)
    (entry : TransactionState) (sub : Substate) (gas : Nat) (ended : Frame) (wad : U256),
    CallsWeth msg → decode msg.calldata = .withdraw wad →
    RunsWith runChild (startFrame msg entry sub gas) ended → ended.error = none →
    ∃ sender sent paid, CallsOut runChild (startFrame msg entry sub gas) sender sent paid ∧
      paid.error = none ∧ ended.state.ReadsAs paid.state

/-- All that `i5_solvent_with_any_callee` assumes of a callee that succeeds: if WETH9 is solvent once
the value of the message has left it, then it is solvent when the callee ends. -/
def KeepsSolvency (users : List Address) (sender : Frame) (sent : Msg) (paid : Frame) : Prop :=
  paid.error = none → totalBalance users sender.state + sent.value.toNat ≤ etherHeld sender.state →
    Solvent users paid.state

/-- **I-5**, no nested sequence can withdraw the same balance twice.

A call to WETH9 keeps it solvent if the callee does. The callee may do anything else, such as call
WETH9 again and change any balance. The premise `S + CALLVALUE ≤ B` is what `i1_solvency_during_run`
gives at the start of a call.

A withdrawal that paid before it reduced the balance would break this theorem: nothing would then be
assumed of its callee, and it would go on to reduce a balance that the callee has already spent. -/
def i5_solvent_with_any_callee : Prop :=
  ∀ (users : List Address) (bound : Nat) (runChild : MessageRunner TARGET_FORK Nat bound) (msg : Msg)
    (entry : TransactionState) (sub : Substate) (gas : Nat) (ended : Frame),
    SlotsApart users → CallsWeth msg → Involves users msg →
    totalBalance users entry + msg.value.toNat ≤ etherHeld entry →
    (∀ sender sent paid, CallsOut runChild (startFrame msg entry sub gas) sender sent paid →
      KeepsSolvency users sender sent paid) →
    RunsWith runChild (startFrame msg entry sub gas) ended → ended.error = none →
    Solvent users ended.state

/-! ## 8. I-6: no overflow -/

/-- The addition to a balance, by the call that starts with `evm`, does not wrap.

For a transfer, it is the addition after the allowance and the source have been reduced, and it only
happens if the transfer is not blocked. -/
def AddsWithoutWrap (evm : Frame) : Prop :=
  let caller := evm.message.caller
  let store := storeOf evm.state
  (decode evm.message.calldata = .deposit →
    (store (balanceSlot caller)).toNat + evm.message.value.toNat < 2 ^ 256) ∧
  (∀ src dst wad, decode evm.message.calldata = .transferFrom src dst wad →
    ¬TransferBlocked caller src wad store →
    (debit src wad (spendAllowance caller src wad store) (balanceSlot dst)).toNat + wad.toNat <
      2 ^ 256) ∧
  ∀ dst wad, decode evm.message.calldata = .transfer dst wad → wad ≤ store (balanceSlot caller) →
    (debit caller wad store (balanceSlot dst)).toNat + wad.toNat < 2 ^ 256

/-- **I-6**. No addition to a balance wraps, in any call to WETH9 at any depth of any run. It is a
consequence of I-1, not a hypothesis. -/
def i6_no_overflow : Prop :=
  ∀ users run evm, Admissible users run → run.EntersWeth evm → AddsWithoutWrap evm

/-! ## 9. I-7: redeemability -/

/-- `msg` is a call by `owner` to `withdraw(wad)`, in a context that can move ether. -/
structure Redeems (owner : Address) (wad : U256) (msg : Msg) : Prop where
  /-- It is a call to WETH9. -/
  call : CallsWeth msg
  /-- `owner` sends it. -/
  sender : msg.caller = owner
  /-- It asks to withdraw `wad`. -/
  action : decode msg.calldata = .withdraw wad
  /-- It sends no ether, as `withdraw` is not payable. -/
  value : msg.value = 0
  /-- It is not under a STATICCALL. -/
  notStatic : msg.isStatic = false
  /-- The EVM can still make a call from it. -/
  depth : msg.depth < STACK_DEPTH_LIMIT

/-- The caller of `msg` accepts a plain transfer of `wad` wei with 2,300 gas, when WETH9 pays it from
`before` with the balance already reduced. It accepts whichever accounts and slots are warm. -/
def AcceptsPayment (wad : U256) (before : TransactionState) (msg : Msg) : Prop :=
  ∀ debited paymentSub receiver, SetsStorage (debit msg.caller wad (storeOf before)) before debited →
    Receives msg.txEnv before msg.caller receiver → paymentSub.logs = #[] →
    ∃ paid, Ends (payment msg wad PAYMENT_GAS receiver) debited paymentSub paid ∧ paid.error = none

/-- With at least `minGas` gas, `owner` can withdraw `wad` in `state`, if the message is `ready`. -/
def CanRedeem (minGas : Nat) (owner : Address) (wad : U256) (state : TransactionState)
    (ready : Msg → Prop) : Prop :=
  ∀ msg sub, Redeems owner wad msg → ready msg → Runnable minGas msg state →
    ∃ ended, Ends msg state sub ended ∧ ended.error = none

/-- **I-7**. A holder whose account accepts a plain 2,300-gas transfer can withdraw any part of its
balance. The gas that this takes is one constant, so nobody can raise it by changing the state. -/
def i7_redeemable : Prop :=
  ∃ minGas, minGas ≤ AFFORDABLE_GAS ∧
    ∀ users state owner wad, SlotsApart users → SystemDeployed state → HasCodes state →
      Solvent users state → owner ∈ users → wad ≤ balanceOf state owner →
      CanRedeem minGas owner wad state (AcceptsPayment wad state)

/-- **I-7**, without any condition on the recipient's code: a holder with no code, which is not a
precompile, can always withdraw. -/
def i7_plain_account_redeems : Prop :=
  ∃ minGas, minGas ≤ AFFORDABLE_GAS ∧
    ∀ users state owner wad, SlotsApart users → SystemDeployed state →
      Solvent users state → owner ∈ users → wad ≤ balanceOf state owner →
      CanRedeem minGas owner wad state fun _ =>
        (state.getAccount owner).codeHash = EMPTY_CODE_HASH ∧
          Precompiles.isPrecompile TARGET_FORK owner.toU256.toNat = false

/-- **I-7**, no other account can prevent it (T-7). Whatever a run does, if no call that is entitled to
debit `owner` takes effect in it, then `owner` can still withdraw all that it could before. -/
def i7_no_lockout : Prop :=
  ∃ minGas, minGas ≤ AFFORDABLE_GAS ∧
    ∀ users run ended owner wad, Admissible users run → run.EndsIn ended →
      owner ∈ users → wad ≤ balanceOf run.before owner → HasCodes run.before →
      ∃ calls, Effective run.start ended calls ∧ ((∀ evm ∈ calls, ¬MayDebit owner evm) →
        CanRedeem minGas owner wad ended.state (AcceptsPayment wad ended.state))

/-! ## 10. The specifications are not vacuous -/

/-- `STOP`: a recipient that accepts every payment. -/
def ACCEPTING_RECIPIENT : ByteArray := ⟨#[0x00]⟩

/-- `PUSH0 PUSH0 REVERT`: a recipient that rejects every payment. -/
def REJECTING_RECIPIENT : ByteArray := ⟨#[0x5f, 0x5f, 0xfd]⟩

/-- There is a run in which an account with the code `recipient` withdraws at least 1 wei of its
balance, that meets the hypotheses of the theorems above all at once, and that ends in `outcome`.

Its gas is at least `AFFORDABLE_GAS`, so it is enough for every theorem on liveness. It is also at
most what a transaction leaves after its base cost of 21,000, so a real transaction can supply it. -/
def WithdrawalRun (recipient : ByteArray) (outcome : U256 → Launch → Frame → Prop) : Prop :=
  ∃ users run wad ended,
    Admissible users run ∧ CoversLedger users run.before ∧ MetadataIntact run.before ∧
    HasCodes run.before ∧ Runnable AFFORDABLE_GAS run.msg run.before ∧
    run.msg.gas ≤ TX_MAX_GAS_LIMIT - TX_BASE ∧
    Redeems run.msg.caller wad run.msg ∧ HoldsCode run.msg.caller recipient run.before ∧
    0 < wad ∧ wad ≤ balanceOf run.before run.msg.caller ∧
    run.EndsIn ended ∧ outcome wad run ended

/-- **A-1**, the witnesses. In some state an accepting recipient withdraws, and in some state the
withdrawal of a rejecting recipient reverts. The premise of I-7 tells the two apart. -/
def NonVacuousWitnesses : Prop :=
  WithdrawalRun ACCEPTING_RECIPIENT (fun wad run ended =>
    AcceptsPayment wad run.before run.msg ∧ ended.error = none) ∧
  WithdrawalRun REJECTING_RECIPIENT (fun wad run ended =>
    ¬AcceptsPayment wad run.before run.msg ∧ Reverts run.before ended)

end Weth9Verify.Spec.System
