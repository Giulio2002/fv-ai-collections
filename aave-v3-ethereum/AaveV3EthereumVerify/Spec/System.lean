import AaveV3EthereumVerify.Spec.AavePoolEth
import AaveV3EthereumVerify.Spec.AavePoolEthImpl

/-!
# Project-Wide System Specification (`AaveV3EthereumVerify.Spec.System`)

Ties all 2 contract(s) of `aave-v3-ethereum` together into one clean-room intent specification,
strictly from `docs/SPEC.md` and `docs/THREAT_MODEL.md`.

* `SystemDeployed` and `Live` describe the deployment.
* `pool_call`, `pool_call_complete`, `pool_refuses` and `pool_batch` say what a user of the Pool gets,
  through the proxy and in a batch.
* `code_never_changes`, `pool_writers` and `pool_code` are about whole runs: any call or creation, by
  anyone, with all that it calls, at any depth. The code of all other contracts is free.
* `flag_stays_set`, `flag_held_during_calls` and `flag_balanced` say the same way that no guarded
  function of the Pool is entered twice.
* `NonVacuousWitnesses` asks for concrete runs, with small contracts in place of the libraries, the
  provider, the ACL manager, a token and a new implementation. Each accepts once and refuses once, and
  one library enters the Pool again.

STRICT RULE: `Spec/` modules MUST NEVER import `Proofs/`.
-/

namespace AaveV3EthereumVerify.Spec.System

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec.AavePoolEth (HasImplementation AuthorisedUpgrade)
open AaveV3EthereumVerify.Spec.AavePoolEthImpl (OwnWrite)

/-! ## The deployment -/

/-- Number of contracts enrolled in `aave-v3-ethereum`. -/
def CONTRACT_COUNT : Nat := 2

/-- Project-wide bytecode deployment predicate: each enrolled on-chain address holds its pinned `CODE`. -/
def SystemDeployed (state : TransactionState) : Prop :=
  HoldsCode AaveV3EthereumVerify.Code.AavePoolEth.DEPLOYED_ADDRESS AaveV3EthereumVerify.Code.AavePoolEth.CODE state ∧
  HoldsCode AaveV3EthereumVerify.Code.AavePoolEthImpl.DEPLOYED_ADDRESS AaveV3EthereumVerify.Code.AavePoolEthImpl.CODE state

/-- The Pool as `docs/SPEC.md` describes it: both contracts are deployed, and the proxy points to the
enrolled implementation.

The revision of the two accounts, and whether an initialisation is in progress, are left open: they are facts
about the chain, and no statement below needs them. -/
structure Live (state : TransactionState) : Prop where
  deployed : SystemDeployed state
  implementation :
    (World.of state POOL).storage IMPLEMENTATION_SLOT = POOL_IMPLEMENTATION.toU256

/-! ## What a user of the Pool gets -/

/-- The implementation answered `message` for the proxy, and the proxy passed the answer on.

`c` is the call that the proxy sent, `entry` the state in which the proxy started, and `ended` the end of
the whole. -/
structure Handed (message : Msg) (entry : TransactionState) (substate : Substate) (ended : Frame)
    (c : OutCall) : Prop where
  /-- The proxy sends the same calldata to the pinned implementation. -/
  sent : c.Sends message .delegatecall POOL_IMPLEMENTATION message.calldata
  /-- So the pinned code runs. -/
  code : CallOf Code.AavePoolEthImpl.CODE c.message
  /-- It runs for the direct caller of the Pool. -/
  caller : c.message.caller = message.caller
  /-- It runs on the storage of the Pool. -/
  account : c.message.currentTarget = POOL
  /-- The proxy has changed nothing before. -/
  before : c.caller.state.ReadsAs entry
  /-- The whole succeeds exactly if the implementation does. -/
  success : ended.error = none ↔ c.ended.error = none
  /-- The answer is the same, byte by byte. -/
  output : ended.output = c.ended.output
  /-- The effect is the same. -/
  effect : ended.state.ReadsAs c.ended.state
  /-- The logs are the same. -/
  logs : ended.error = none → ended.substate.logs = substate.logs ++ c.ended.substate.logs

/-- F-2, I-2, I-5: a call to the Pool, by anyone but the admin, does what `poolScript` says.

The proxy sends one call, and that call runs the pinned implementation on the storage of the Pool, for
the direct caller of the Pool. The effect, the logs and the answer of the whole are those of that call.
Otherwise nothing has changed: the proxy ran out of gas, or the message is larger than any real one and
the whole reverted, as in `Behaves`. -/
def pool_call : Prop :=
  ∀ (request : Request) (message : Msg) (state entry : TransactionState)
    (substate entrySubstate : Substate) (ended : Frame),
    CallOf Code.AavePoolEth.CODE message → message.currentTarget = POOL →
    message.caller ≠ PROXY_ADMIN → message.depth < STACK_DEPTH_LIMIT →
    Entered F message state substate entry entrySubstate → Live entry →
    WellFormed request message (.of entry POOL) → Completed message state substate ended →
    StoppedEarly message state ended ∨ (¬RealSize message ∧ Reverted state ended) ∨
      ∃ (c : OutCall) (start : TransactionState) (calls : List OutCall),
        Runs message state substate entry [c] ended ∧ Handed message entry substate ended c ∧
        Runs c.message c.caller.state c.caller.substate.child start calls c.ended ∧
        Follows c.message c.caller.state c.caller.substate.child c.ended
          (poolScript request c.message (.of start POOL)) calls

/-- The same with enough gas: a call of the Pool gets to the end of what `poolScript` says, through the
proxy and the implementation, and stops early in neither.

"Enough" is one number for all requests, and no more than a transaction can hand to the contract that it
calls (`CALL_GAS`). The liveness of each contract by itself does not give this, since the implementation gets
only what the proxy leaves. The claim is for callees that leave the implementation the gas for its own
work. -/
def pool_call_complete : Prop :=
  ∃ minGas, minGas ≤ CALL_GAS ∧
    ∀ (request : Request) (message : Msg) (state entry : TransactionState)
      (substate entrySubstate : Substate),
      CallOf Code.AavePoolEth.CODE message → message.currentTarget = POOL →
      message.caller ≠ PROXY_ADMIN → message.depth + 1 < STACK_DEPTH_LIMIT →
      minGas ≤ message.gas → Ready message state →
      Entered F message state substate entry entrySubstate → Live entry →
      WellFormed request message (.of entry POOL) →
      request.Affordable message (.of entry POOL) →
      ∃ (c : OutCall) (start : TransactionState) (calls : List OutCall) (ended : Frame),
        Completed message state substate ended ∧ Runs message state substate entry [c] ended ∧
        Runs c.message c.caller.state c.caller.substate.child start calls c.ended ∧
        (ModestInAll calls →
          (ended.error = none ∨ ended.error = some .revert) ∧
          (c.ended.error = none ∨ c.ended.error = some .revert) ∧
          Handed message entry substate ended c ∧
          Follows c.message c.caller.state c.caller.substate.child c.ended
            (poolScript request c.message (.of start POOL)) calls)

/-- F-2, F-3, I-1, I-2, T-1: no other call of the Pool by anyone but the admin succeeds, and none changes
anything.

"Other" means with ether, or with calldata that is no call of the implementation. So a stranger gets
nowhere with `admin()`, `upgradeTo` or `initialize(address,bytes)`, well encoded or not, whether the
proxy itself refuses the call or the implementation does (Q-10). -/
def pool_refuses : Prop :=
  ∀ (message : Msg) (state entry : TransactionState) (substate entrySubstate : Substate)
    (ended : Frame),
    CallOf Code.AavePoolEth.CODE message → message.currentTarget = POOL →
    message.caller ≠ PROXY_ADMIN →
    Entered F message state substate entry entrySubstate → Live entry →
    (message.value ≠ 0 ∨ ¬Framed message.calldata) → Completed message state substate ended →
    ended.error ≠ none ∧ ended.state.ReadsAs state

/-- F-5, I-5, T-5: each element of a batch is a call of the Pool by the sender of the batch.

It runs the code of the proxy, as any call of the Pool does. So `pool_call` says what it does, and the
batch gives no rights that its sender does not have. -/
def pool_batch : Prop :=
  ∀ (message : Msg) (state : TransactionState) (substate : Substate) (calls : List OutCall)
    (evm : Frame),
    CallOf Code.AavePoolEthImpl.CODE message → message.currentTarget = POOL →
    HasSelector message.calldata MULTICALL → Visits message state substate calls evm →
    ∀ c ∈ calls, HoldsCode POOL Code.AavePoolEth.CODE c.caller.state →
      CallOf Code.AavePoolEth.CODE c.message ∧ c.message.currentTarget = POOL ∧
        c.message.caller = message.caller ∧ c.message.value = message.value

/-! ## Whole runs -/

/-- `start` is a call or a creation as the EVM sends it: by anyone, with any code, from any state.

So it may also be a DELEGATECALL that the implementation sends to a library, which runs the code of the
library on the storage of the Pool. A creation has no code address and no calldata, and the EVM starts
none at the address of a contract. -/
def AsSent (start : BurnStart F Nat) : Prop :=
  ∃ (message : Msg) (state : TransactionState) (substate : Substate),
    message.gas < 2 ^ 256 ∧ message.calldata.size < 2 ^ 255 ∧
    message.txEnv.precompiles = some ∧
    ((message.target = some message.currentTarget ∧
        start = .call message state substate (GasMeter.start message.gas message.reservoir)) ∨
      (message.target = none ∧ message.codeAddress = none ∧ message.calldata = .empty ∧
        message.currentTarget ≠ POOL ∧ message.currentTarget ≠ POOL_IMPLEMENTATION ∧
        start = .create message state substate (GasMeter.start message.gas message.reservoir)))

/-- The frame runs `code` on the storage of the Pool. -/
def OnPool (code : ByteArray) (evm : Frame) : Prop :=
  evm.message.currentTarget = POOL ∧ evm.message.target ≠ none ∧ evm.message.code = code

/-- The frame runs code on the storage of the Pool that is not enrolled. `pool_code` says where such
code can come from: from the libraries, or from an upgrade. -/
def Foreign (evm : Frame) : Prop :=
  evm.message.currentTarget = POOL ∧ ¬OnPool Code.AavePoolEth.CODE evm ∧
    ¬OnPool Code.AavePoolEthImpl.CODE evm

/-- T-1, for whole runs: no call and no creation, by anyone, changes the code of the two contracts, at
any moment.

No frame of the run may output a code that collides with a pinned one under Keccak-256, since a state
keeps each code under its hash. -/
def code_never_changes : Prop :=
  ∀ (start : BurnStart F Nat) (evm : Frame),
    AsSent start → SystemDeployed start.state →
    NoCollision Code.AavePoolEth.CODE start → NoCollision Code.AavePoolEthImpl.CODE start →
    RunReaches F Nat start evm → SystemDeployed evm.state

/-- I-1, I-3, I-6, I-8, T-1, T-6, T-9, for whole runs: who writes the storage of the Pool.

A step, in any frame at any depth, that changes a word of the storage or of the transient storage of
the Pool is one of these:
* the proxy stores a new implementation that has code, for its admin;
* the implementation does a write of `OwnWrite`: there, an entry of `_positionManager` changes only for
  the sender of the call, and the revision never falls (`revision_never_falls`);
* a step of code that is not enrolled. A-1 covers what that writes.

No rule of `OwnWrite` names the implementation slot. So without a collision of Keccak-256 or a library
that breaks A-1, only the admin changes it.

Two premises are about the moment of the step, and nobody can make them false on the live system. The
Pool has code: `code_never_changes`. EthLib deletes the storage of an account without code when some
frame touches it, and a contract has code. And the proxy has an implementation, as in F-3: only an
upgrade by the admin could take it away. -/
def pool_writers : Prop :=
  ∀ (start : BurnStart F Nat) (evm after : Frame),
    AsSent start → RunReaches F Nat start evm →
    evm.running = true → step F evm = .ok (.next after) → HasCode evm.state POOL →
    let w := World.of evm.state POOL
    let w' := World.of after.state POOL
    HasImplementation w →
    (w'.storage = w.storage ∧ w'.transient = w.transient) ∨
      (OnPool Code.AavePoolEth.CODE evm ∧
        ∃ u, AuthorisedUpgrade evm.message w u ∧ u.Is POOL after.state) ∨
      (OnPool Code.AavePoolEthImpl.CODE evm ∧
        ∃ u, OwnWrite evm.message w u ∧ u.Is POOL after.state) ∨
      Foreign evm

/-- I-2, I-9, T-12, for whole runs: which code gets to run on the storage of the Pool.

Whenever a frame, at any depth, sends a message that runs there, the message runs the code of the proxy
or of the implementation, or
* the sending frame itself runs code that is not enrolled;
* the implementation calls one of its five libraries;
* the proxy calls the new implementation of an `upgradeToAndCall` of its admin;
* the proxy has another implementation, after an upgrade.

So code that is not enrolled runs there only if the run starts with it, as the run of a library call does,
or if it comes from a library or an upgrade. A stranger cannot bring in code of its own. The run starts
from the live system. No frame of it may output a code that collides with a pinned one under Keccak-256.
-/
def pool_code : Prop :=
  ∀ (start : BurnStart F Nat) (evm caller : Frame) (message : Msg)
    (resume : Frame → Except EvmError Frame),
    AsSent start → Live start.state →
    NoCollision Code.AavePoolEth.CODE start → NoCollision Code.AavePoolEthImpl.CODE start →
    RunReaches F Nat start evm →
    evm.running = true → step F evm = .ok (.child caller message resume) →
    message.currentTarget = POOL →
    (message.target ≠ none ∧
        (message.code = Code.AavePoolEth.CODE ∨ message.code = Code.AavePoolEthImpl.CODE)) ∨
      Foreign evm ∨
      (OnPool Code.AavePoolEthImpl.CODE evm ∧ ∃ dest ∈ LIBRARIES, ∃ input,
        OutCall.Sends ⟨caller, message, evm⟩ evm.message .delegatecall dest input) ∨
      (OnPool Code.AavePoolEth.CODE evm ∧ evm.message.caller = PROXY_ADMIN ∧
        HasSelector evm.message.calldata 0x4f1ef286) ∨
      (OnPool Code.AavePoolEth.CODE evm ∧
        (World.of evm.state POOL).implementation ≠ POOL_IMPLEMENTATION)

/-! ### The reentrancy flag -/

/-- The word of the flag `G` of the Pool. -/
def flagOf (state : TransactionState) : U256 := (World.of state POOL).transient GUARD_SLOT

/-- A-1 for the flag, in one run: code that is not enrolled does not write `G`.

By `pool_code` a stranger cannot bring in such code, and so cannot make this false. -/
def LibrariesKeepFlag (start : BurnStart F Nat) : Prop :=
  ∀ (evm after : Frame), RunReaches F Nat start evm →
    evm.running = true → step F evm = .ok (.next after) → Foreign evm →
    flagOf after.state = flagOf evm.state

/-- The interpreter of EthLib ends the run from `start` as `ended`. -/
def EndsAs (start : BurnStart F Nat) (ended : Frame) : Prop :=
  match start with
  | .call message state substate _ =>
    ∃ within, processMessage F message state substate = .ok ⟨ended, within⟩
  | .create message state substate _ =>
    ∃ within, processCreateMessage F message state substate = .ok ⟨ended, within⟩
  | _ => False

/-- The frame is a guarded function, a flash loan or a rescue of the Pool, and it has succeeded. -/
def GuardPassed (evm : Frame) : Prop :=
  OnPool Code.AavePoolEthImpl.CODE evm ∧
    SelectorIn evm.message.calldata (GUARDED ++ CHECKED_ONLY) ∧
    evm.running = false ∧ evm.error = none

/-- I-7, A-4, T-8, for whole runs: a run that starts with `G` set keeps it set in every frame at any
depth, and no guarded function, flash loan or rescue of the Pool succeeds in it.

The run may start with any message: a `permit` of a hostile token, a call by a token, or the
DELEGATECALL of a library on the storage of the Pool. -/
def flag_stays_set : Prop :=
  ∀ (start : BurnStart F Nat) (evm : Frame),
    AsSent start → LibrariesKeepFlag start → flagOf start.state = 1 →
    RunReaches F Nat start evm →
    flagOf evm.state = 1 ∧ ¬GuardPassed evm

/-- I-7, A-1, A-4, T-8, for whole runs: no guarded function of the Pool is ever entered twice.

`evm` is a guarded function, anywhere in the run, at the moment when it sends a call: to the provider, to
a token for `permit`, or to a library. In every frame that this call leads to, at any depth, `G` is set,
and no guarded function, flash loan or rescue of the Pool succeeds. -/
def flag_held_during_calls : Prop :=
  ∀ (start : BurnStart F Nat) (evm caller inner : Frame) (message : Msg)
    (resume : Frame → Except EvmError Frame),
    AsSent start → LibrariesKeepFlag start →
    RunReaches F Nat start evm → OnPool Code.AavePoolEthImpl.CODE evm →
    SelectorIn evm.message.calldata GUARDED →
    evm.running = true → step F evm = .ok (.child caller message resume) →
    RunReaches F Nat (.child caller message) inner →
    flagOf inner.state = 1 ∧ ¬GuardPassed inner

/-- I-7, for whole runs: every call and every creation, by anyone, leaves `G` as it found it, whether it
succeeds or not. So `G` is clear between top-level calls, and no failure can leave it set.

At the start, `G` is the word of a `bool`, as it always is in a transaction. -/
def flag_balanced : Prop :=
  ∀ (start : BurnStart F Nat) (ended : Frame),
    AsSent start → LibrariesKeepFlag start → (flagOf start.state).toNat ≤ 1 →
    EndsAs start ended → flagOf ended.state = flagOf start.state

/-! ## Witnesses -/

/-- Code that returns `word`: PUSH32 word, PUSH0, MSTORE, PUSH1 32, PUSH0, RETURN. -/
def accepting (word : U256) : ByteArray :=
  ⟨#[0x7f]⟩ ++ wordBytes word ++ ⟨#[0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]⟩

/-- Code that reverts with `word`: PUSH32 word, PUSH0, MSTORE, PUSH1 32, PUSH0, REVERT. -/
def refusing (word : U256) : ByteArray :=
  ⟨#[0x7f]⟩ ++ wordBytes word ++ ⟨#[0x5f, 0x52, 0x60, 0x20, 0x5f, 0xfd]⟩

/-- `setUserEMode(1)` -/
def SET_EMODE : ByteArray := encodeCall 0x28530a47 (words [1])

/-- Code that calls `setUserEMode(1)` on its own account, and reverts unless that call succeeds.

It is PUSH32, PUSH0, MSTORE and PUSH32, PUSH1 32, MSTORE for the calldata; PUSH0, PUSH0, PUSH1 36, PUSH0,
PUSH0, ADDRESS, GAS, CALL for the call; PUSH1 0x56, JUMPI, PUSH0, PUSH0, REVERT for a failure; and at 0x56
JUMPDEST, PUSH0, PUSH0, RETURN. -/
def entering : ByteArray :=
  ⟨#[0x7f]⟩ ++ wordBytes (loadWord SET_EMODE 0 32) ++ ⟨#[0x5f, 0x52]⟩ ++
    ⟨#[0x7f]⟩ ++ wordBytes (loadWord SET_EMODE 32 32) ++ ⟨#[0x60, 0x20, 0x52]⟩ ++
    ⟨#[0x5f, 0x5f, 0x60, 0x24, 0x5f, 0x5f, 0x30, 0x5a, 0xf1]⟩ ++
    ⟨#[0x60, 0x56, 0x57, 0x5f, 0x5f, 0xfd]⟩ ++ ⟨#[0x5b, 0x5f, 0x5f, 0xf3]⟩

def USER : Address := .ofNat 0x1111111111111111111111111111111111111111
def ASSET : Address := .ofNat 0x2222222222222222222222222222222222222222
def ORACLE : Address := .ofNat 0x3333333333333333333333333333333333333333
def ACL_MANAGER : Address := .ofNat 0x4444444444444444444444444444444444444444
def NEW_IMPLEMENTATION : Address := .ofNat 0x5555555555555555555555555555555555555555

/-- There is a live system, on which each address of `stubs` holds the code next to it, and where a
transaction of `user` calls the Pool with `data` and no ether, and `outcome` is true of the state
before and of the end.

The call meets the premises of the statements above all at once, with gas that one transaction can hand to
the Pool. -/
def Shows (stubs : List (Address × ByteArray)) (user : Address) (data : ByteArray)
    (outcome : TransactionState → Frame → Prop) : Prop :=
  ∃ (message : Msg) (state : TransactionState) (substate : Substate) (ended : Frame),
    CallOf Code.AavePoolEth.CODE message ∧ Ready message state ∧ Live state ∧
    (∀ stub ∈ stubs, state.getAccountCode stub.1 = .ok stub.2) ∧
    message.currentTarget = POOL ∧ message.codeAddress = some POOL ∧ message.caller = user ∧
    message.value = 0 ∧ message.shouldTransferValue = true ∧ message.isStatic = false ∧
    message.depth = 0 ∧ message.gas = CALL_GAS ∧ message.calldata = data ∧
    Completed message state substate ended ∧ outcome state ended

/-- The call succeeds with `output`, and `post` is true of the Pool after it. -/
def Succeeds (output : ByteArray) (post : World → Prop) (_ : TransactionState) (ended : Frame) :
    Prop :=
  ended.error = none ∧ ended.output = output ∧ post (.of ended.state POOL)

/-- The call reverts with `output`, and changes nothing. -/
def Refuses (output : ByteArray) (state : TransactionState) (ended : Frame) : Prop :=
  Reverted state ended ∧ ended.output = output

/-- `withdraw(ASSET, 5, USER)` -/
def WITHDRAW : ByteArray := encodeCall 0x69328dec (words [ASSET.toU256, 5, USER.toU256])

/-- F-8, A-1: a library that accepts, and one that refuses with a reason. -/
def library_witness : Prop :=
  Shows [(PROVIDER, accepting ORACLE.toU256), (SUPPLY_LOGIC, accepting 5)] USER WITHDRAW
    (Succeeds (wordBytes 5) fun _ => True) ∧
  Shows [(PROVIDER, accepting ORACLE.toU256), (SUPPLY_LOGIC, refusing 7)] USER WITHDRAW
    (Refuses (wordBytes 7))

/-- `flashLoanSimple(USER, ASSET, 5, "", 0)` -/
def FLASH_LOAN : ByteArray :=
  encodeCall 0x42b0b77c [.word USER.toU256, .word ASSET.toU256, .word 5, .bytes .empty, .word 0]

/-- `borrow(ASSET, 5, 2, 0, USER)` -/
def BORROW : ByteArray := encodeCall 0xa415bcad (words [ASSET.toU256, 5, 2, 0, USER.toU256])

/-- I-7, Q-2, T-8: a library that enters the Pool again. That works in `flashLoanSimple`, which does not
set `G`. In `borrow` it fails, and only because `G` is set: all other code is the same. -/
def reentrancy_witness : Prop :=
  let stubs := [(PROVIDER, accepting ORACLE.toU256), (FLASH_LOAN_LOGIC, entering),
    (BORROW_LOGIC, entering), (SUPPLY_LOGIC, accepting 0)]
  Shows stubs USER FLASH_LOAN (Succeeds .empty fun _ => True) ∧
    Shows stubs USER BORROW (Refuses .empty)

/-- `updateFlashloanPremium(9)` -/
def UPDATE_PREMIUM : ByteArray := encodeCall 0x9c1d5f00 (words [9])

/-- F-20, F-22, A-2: a provider that names the caller as the configurator, and one that does not. -/
def provider_witness : Prop :=
  Shows [(PROVIDER, accepting USER.toU256)] USER UPDATE_PREMIUM
    (Succeeds .empty fun w => w.premium = 9) ∧
  Shows [(PROVIDER, accepting ORACLE.toU256)] USER UPDATE_PREMIUM
    (Refuses CALLER_NOT_POOL_CONFIGURATOR)

/-- `rescueTokens(ASSET, USER, 5)` -/
def RESCUE : ByteArray := encodeCall 0xcea9d26f (words [ASSET.toU256, USER.toU256, 5])

/-- F-19, A-2: an ACL manager that says yes, and one that says no. -/
def acl_manager_witness : Prop :=
  Shows [(PROVIDER, accepting ACL_MANAGER.toU256), (ACL_MANAGER, accepting 1),
      (POOL_LOGIC, accepting 0)] USER RESCUE
    (Succeeds .empty fun _ => True) ∧
  Shows [(PROVIDER, accepting ACL_MANAGER.toU256), (ACL_MANAGER, accepting 0),
      (POOL_LOGIC, accepting 0)] USER RESCUE
    (Refuses CALLER_NOT_POOL_ADMIN)

/-- `supplyWithPermit(ASSET, 5, USER, 0, 0, 27, 1, 1)` -/
def SUPPLY_WITH_PERMIT : ByteArray :=
  encodeCall 0x02c205f0 (words [ASSET.toU256, 5, USER.toU256, 0, 0, 27, 1, 1])

/-- F-7, I-10, A-4: a token whose `permit` works, and one whose `permit` fails. Both calls succeed. -/
def permit_witness : Prop :=
  Shows [(ASSET, accepting 1), (SUPPLY_LOGIC, accepting 0)] USER SUPPLY_WITH_PERMIT
    (Succeeds .empty fun _ => True) ∧
  Shows [(ASSET, refusing 7), (SUPPLY_LOGIC, accepting 0)] USER SUPPLY_WITH_PERMIT
    (Succeeds .empty fun _ => True)

/-- `upgradeToAndCall(NEW_IMPLEMENTATION, "")` -/
def UPGRADE : ByteArray :=
  encodeCall 0x4f1ef286 [.word NEW_IMPLEMENTATION.toU256, .bytes .empty]

/-- F-1, I-1: a new implementation that accepts the first call, and one that refuses it. -/
def upgrade_witness : Prop :=
  Shows [(NEW_IMPLEMENTATION, accepting 0)] PROXY_ADMIN UPGRADE
    (Succeeds .empty fun w => w.implementation = NEW_IMPLEMENTATION) ∧
  Shows [(NEW_IMPLEMENTATION, refusing 7)] PROXY_ADMIN UPGRADE (Refuses .empty)

/-- `multicall([approvePositionManager(ASSET, true), initialize(PROVIDER)])`, or without the second. -/
def batch (more : List Abi) : ByteArray :=
  encodeCall 0xac9650d8
    [.list (.bytes (encodeCall 0xb8caa7c5 (words [ASSET.toU256, 1])) :: more)]

/-- F-4, F-5, F-6: a batch that works for its sender, and one that a failure undoes. -/
def batch_witness : Prop :=
  Shows [] USER (batch [])
    (Succeeds (encodeArgs [.list [.bytes .empty]]) fun w => w.Manages USER ASSET) ∧
  Shows [] USER (batch [.bytes (encodeCall 0xc4d66de8 (words [PROVIDER.toU256]))])
    (Refuses ALREADY_INITIALIZED)

/-- The statements of this specification are about real runs.

For each kind of code that is not enrolled, there is a run through the proxy and the implementation in
which that code accepts, and one in which it refuses. A library may also enter the Pool again. -/
def NonVacuousWitnesses : Prop :=
  library_witness ∧ reentrancy_witness ∧ provider_witness ∧ acl_manager_witness ∧ permit_witness ∧
    upgrade_witness ∧ batch_witness

end AaveV3EthereumVerify.Spec.System
