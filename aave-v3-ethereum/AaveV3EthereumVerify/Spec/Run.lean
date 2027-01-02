import AaveV3EthereumVerify.Evm.Contract
import EthLib.Execution.Proofs.Evm.Call.NoAccount
import EthLib.Execution.Proofs.Evm.Call.Overflow
import EthLib.Execution.Proofs.Evm.Call.StateAborts
import EthLib.Execution.Proofs.Evm.Logic.Callee

/-!
# Runs, outgoing calls and reference scripts (`AaveV3EthereumVerify.Spec.Run`)

The shared vocabulary of the specification. It says nothing about Aave.

* `Completed` is EthLib's own interpreter: a call, with every nested call run for real.
* `Runs` is the same run, with the list of the calls that the code itself sent.
* `Script` is a reference model: what the code should do next, and what it should answer.
* `Follows` says that a run did what a script says, or stopped early for lack of gas. `Behaves` also
  allows a revert to a message that is too large to be real.
* `Obeys` (safety, any gas) and `Finishes` (liveness, a capped minimum of gas) state that a
  pinned bytecode implements a script.

The callees are never modelled: a script receives whatever the real callee replied.
-/

namespace AaveV3EthereumVerify.Spec

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.GasCosts (TX_BASE TX_MAX_GAS_LIMIT)
open EthLib.Execution.State (EMPTY_CODE_HASH TransactionState)
open EthLib.Execution.Transactions (HasCodes)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Evm

/-- The fork of every statement. -/
abbrev F : Fork := TARGET_FORK

/-- A message call, at the fork of the project. -/
abbrev Msg := Message F

/-- A frame, at the fork of the project, with one counter of gas. -/
abbrev Frame := Evm F Nat

/-! ## Runs -/

/-- The call `message`, sent from `state`, ends as `ended`.

This is the interpreter of EthLib, and it runs every nested call for real. A call that fails has
its state rolled back in `ended`. -/
def Completed (message : Msg) (state : TransactionState) (substate : Substate)
    (ended : Frame) : Prop :=
  ∃ within, processMessage F message state substate = .ok ⟨ended, within⟩

/-- A call that a frame sent. -/
structure OutCall where
  /-- The calling frame when it sends the call. Its state is the state that the callee sees. -/
  caller : Frame
  /-- The message that it sends. -/
  message : Msg
  /-- The frame that ended that message, rolled back if it failed. Its output is the reply. -/
  ended : Frame

/-- `Path runChild a calls b`: by its own steps the frame `a` goes on to `b`, and on the way it
sends exactly `calls`, in this order. Each call is run by `runChild`. -/
inductive Path {bound : Nat} (runChild : MessageRunner F Nat bound) :
    Frame → List OutCall → Frame → Prop
  /-- No step. -/
  | here (evm : Frame) : Path runChild evm [] evm
  /-- A step that sends nothing: an ordinary instruction, or an exceptional halt. -/
  | own {evm after last : Frame} {calls : List OutCall} (first : Step F evm after)
      (tail : Path runChild after calls last) : Path runChild evm calls last
  /-- A step that sends a call or a creation, after which the frame goes on. -/
  | call {evm caller after last : Frame} {message : Msg}
      {resume : Frame → Except EvmError Frame}
      {child : { child : Frame // GasMeter.gasHeld child.gas ≤ message.gas }}
      {calls : List OutCall} (running : evm.running = true)
      (sent : step F evm = .ok (.child caller message resume)) (lt : message.gas < bound)
      (ran : runChild caller message lt = .ok child) (resumed : resume child.1 = .ok after)
      (tail : Path runChild after calls last) :
      Path runChild evm (⟨caller, message, child.1⟩ :: calls) last
  /-- A step that sends a call, after which the frame halts exceptionally. -/
  | callHalt {evm caller : Frame} {message : Msg} {resume : Frame → Except EvmError Frame}
      {child : { child : Frame // GasMeter.gasHeld child.gas ≤ message.gas }} {e : EvmError}
      (running : evm.running = true)
      (sent : step F evm = .ok (.child caller message resume)) (lt : message.gas < bound)
      (ran : runChild caller message lt = .ok child) (failed : resume child.1 = .error e)
      (halts : e.aborts = false) :
      Path runChild evm [⟨caller, message, child.1⟩] (exceptionalHalt evm e)

/-- In the run of `message` from `state`, the frame of `message` itself is at `evm`, after it sent
`calls`. Nested calls are run for real, but their own frames are not visited. -/
def Visits (message : Msg) (state : TransactionState) (substate : Substate)
    (calls : List OutCall) (evm : Frame) : Prop :=
  ∃ entry entrySubstate, Entered F message state substate entry entrySubstate ∧
    Path (processRunner F message.gas)
      (startFrame message entry entrySubstate (GasMeter.start message.gas message.reservoir))
      calls evm

/-- The run of `message` from `state`: its code starts in the state `entry`, after any value moved,
sends exactly `calls` in this order, and the message ends as `ended`. -/
def Runs (message : Msg) (state : TransactionState) (substate : Substate)
    (entry : TransactionState) (calls : List OutCall) (ended : Frame) : Prop :=
  ∃ entrySubstate stopped, Entered F message state substate entry entrySubstate ∧
    Path (processRunner F message.gas)
      (startFrame message entry entrySubstate (GasMeter.start message.gas message.reservoir))
      calls stopped ∧
    stopped.running = false ∧ ended = rollbackOnError state stopped

/-- Every run of the loop of the interpreter is a path to a stopped frame. -/
theorem path_of_runFrame {bound : Nat} {runChild : MessageRunner F Nat bound} {evm after : Frame}
    {within : GasMeter.gasHeld evm.gas ≤ bound}
    (h : runFrame (step F) (step_decreases F) bound runChild evm within = .ok after) :
    after.running = false ∧ ∃ calls, Path runChild evm calls after := by
  revert h
  refine runFrame_induct (motive := fun evm _ r => r = .ok after →
    after.running = false ∧ ∃ calls, Path runChild evm calls after)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ evm within
  · intro _ _ _ _ _ _ h; cases h
  · intro evm _ running e failed halts h
    cases h
    exact ⟨rfl, [], .own (.halt running failed (by simpa using halts)) (.here _)⟩
  · intro evm _ running next stepped _ ih h
    obtain ⟨stopped, calls, tail⟩ := ih h
    exact ⟨stopped, calls, .own (.next running stepped) tail⟩
  · intro _ _ _ _ _ _ _ _ _ _ h; cases h
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; cases h
  · intro evm within running caller message resume sent lower child used ran e failed halts h
    cases h
    exact ⟨rfl, _, .callHalt running sent (Nat.lt_of_lt_of_le lower.1 within) ran failed
      (by simpa using halts)⟩
  · intro evm within running caller message resume sent lower child used ran next resumed _ ih h
    obtain ⟨stopped, calls, tail⟩ := ih h
    exact ⟨stopped, _, .call running sent (Nat.lt_of_lt_of_le lower.1 within) ran resumed tail⟩
  · intro evm _ stopped h
    cases h
    exact ⟨by simpa using stopped, [], .here _⟩

/-- `Runs` is not an extra assumption: every completed call of code has such a run. -/
theorem runs_of_completed {message : Msg} {state : TransactionState} {substate : Substate}
    {ended : Frame} (noPrecompile : precompileAddress F message = none)
    (h : Completed message state substate ended) :
    ∃ entry calls, Runs message state substate entry calls ended := by
  obtain ⟨within, h⟩ := h
  -- The start of the frame, in one name for both ways to enter it.
  have finish : ∀ entry entrySubstate, Entered F message state substate entry entrySubstate →
      ∀ held, (processMessage (Meter := Nat) F message state substate).map Subtype.val =
        (runFrame (step F) (step_decreases F) message.gas (processRunner F message.gas)
          (startFrame message entry entrySubstate
            (GasMeter.start message.gas message.reservoir)) held).map (rollbackOnError state) →
      ∃ entry calls, Runs message state substate entry calls ended := by
    intro entry entrySubstate entered held key
    rw [h] at key
    cases hr : runFrame (step F) (step_decreases F) message.gas (processRunner F message.gas)
        (startFrame message entry entrySubstate
          (GasMeter.start message.gas message.reservoir)) held with
    | error e => rw [hr] at key; cases key
    | ok stopped =>
      rw [hr] at key
      obtain ⟨halted, calls, path⟩ := path_of_runFrame hr
      exact ⟨entry, calls, entrySubstate, stopped, entered, path, halted, Except.ok.inj key⟩
  by_cases transfers : message.shouldTransferValue = true ∧ message.value ≠ 0
  · obtain ⟨moved, hmoved⟩ := moveEther_of_processMessage_eq_ok transfers h
    exact finish _ _ (.inr ⟨transfers, hmoved, rfl⟩) (Nat.le_refl _)
      (processMessage_map_val_value transfers hmoved noPrecompile rfl)
  · exact finish _ _ (.inl ⟨transfers, rfl, rfl⟩) (Nat.le_refl _)
      (processMessage_map_val transfers noPrecompile rfl)

/-! ## The messages that the statements cover -/

/-- `message` is a call that runs `code`, as the EVM builds it.

The caller, the value, the depth, the calldata, the static flag and the account that the code runs
on are all free. A creation is no such call: it has no target, and EthLib runs it apart. -/
structure CallOf (code : ByteArray) (message : Msg) : Prop where
  /-- The message runs `code`. -/
  code : message.code = code
  /-- It is a call, by CALL, STATICCALL, DELEGATECALL, CALLCODE or a transaction. -/
  target : message.target = some message.currentTarget
  /-- The address of the code is no precompile. -/
  noPrecompile : precompileAddress F message = none
  /-- Nor is the account that the code runs on: a call to a precompile never runs other code. -/
  account : Precompiles.isPrecompile F message.currentTarget.toU256.toNat = false
  /-- Precompiles are where the protocol puts them. Only `eth_simulateV1` moves them. -/
  precompiles : message.txEnv.precompiles = some
  /-- Gas is a word. -/
  gas : message.gas < 2 ^ 256
  /-- The size of the calldata is a positive signed word. -/
  calldata : message.calldata.size < 2 ^ 255

/-- `message` has a size that a real call can have.

A transaction carries at most `2 ^ 24` gas, and so less than `2 ^ 22` bytes of calldata. The bounds here
are much higher. With less than `2 ^ 64` gas, no memory of the whole run grows to `2 ^ 42` bytes. So all
that a contract holds, sends or returns stays far below `2 ^ 64` bytes, where Solidity gives up. -/
structure RealSize (message : Msg) : Prop where
  gas : message.gas < 2 ^ 64
  calldata : message.calldata.size < 2 ^ 48

/-- What must hold, besides gas, for a call to have an outcome and room to work.

EthLib aborts a run on a state that misses the code of an account, or that overflows a balance or a
word of the block. No real state does, so only statements that promise an outcome ask for this. -/
structure Ready (message : Msg) (state : TransactionState) : Prop where
  /-- The state holds the code of every account. -/
  codes : HasCodes state
  /-- All the ether together fits a word. -/
  supply : SupplyRoom F state.supply
  /-- The numbers of the block fit a word. -/
  words : WordsFit message.blockEnv message.txEnv
  /-- The account that the code runs on exists: it has code or a nonce. -/
  account : Hosts F message state
  /-- One more level of calls is allowed. -/
  depth : message.depth < STACK_DEPTH_LIMIT
  /-- The calldata is at most 64 KiB. -/
  calldata : message.calldata.size ≤ 2 ^ 16

/-- The most gas that a liveness statement may call "enough".

No call in a transaction ever has `TX_MAX_GAS_LIMIT` gas: before any code runs, the transaction pays for
itself and for its calldata. A statement that asks for so much says nothing about any real call.

This number is one that a transaction can hand to the contract that it calls, also with the largest calldata
of `Ready`. What is left over is for an access list, and for a few contracts between the transaction and the
Pool. -/
def CALL_GAS : Nat := 15000000

/-- A transaction with the highest gas limit can hand over `CALL_GAS`, even after it has paid for itself and
for 64 KiB of calldata without a zero byte. -/
theorem callGas_fits : TX_BASE + txDataNonZeroCost F * 2 ^ 16 + CALL_GAS ≤ TX_MAX_GAS_LIMIT := by
  decide

/-! ## What the code of one account reads and writes -/

/-- The word at `slot` of the transient storage of `account`. -/
def transientOf (state : TransactionState) (account : Address) (slot : U256) : U256 :=
  state.getTransientStorage account (EthLib.Base.U256.toBeBytes slot)

/-- The account has code: its size, as the word that EXTCODESIZE pushes, is not zero. -/
def HasCode (state : TransactionState) (account : Address) : Prop :=
  match state.getAccountCode account with
  | .ok code => BitVec.ofNat 256 code.size ≠ 0
  | .error _ => False

instance (state : TransactionState) (account : Address) : Decidable (HasCode state account) := by
  unfold HasCode
  split <;> infer_instance

/-- The account has the hash of some code: the word that EXTCODEHASH pushes is not zero, and not the hash
of the empty code.

On a real state this says the same as `HasCode`. But EthLib also has states that keep no code, or a code
with another hash, under the hash of an account. -/
def HasCodeHash (state : TransactionState) (account : Address) : Prop :=
  codeHashWord (state.getAccount account) ≠ 0 ∧
    codeHashWord (state.getAccount account) ≠ U256.fromBeBytes EMPTY_CODE_HASH

instance (state : TransactionState) (account : Address) : Decidable (HasCodeHash state account) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A state as the code of one account sees it: the storage and the transient storage of that
account as functions of the slot, and `base` for everything else. -/
structure World where
  /-- Every other account, every balance, nonce and code. -/
  base : TransactionState
  /-- The storage of the account. -/
  storage : U256 → U256
  /-- The transient storage of the account. -/
  transient : U256 → U256

namespace World

/-- `state`, as the code of `account` sees it. -/
def of (state : TransactionState) (account : Address) : World :=
  ⟨state, storageOf state account, transientOf state account⟩

/-- The world after `SSTORE slot value`. -/
def store (w : World) (slot value : U256) : World :=
  { w with storage := fun s => if s = slot then value else w.storage s }

/-- The world after `TSTORE slot value`. -/
def tstore (w : World) (slot value : U256) : World :=
  { w with transient := fun s => if s = slot then value else w.transient s }

/-- `state` is the world `w`: every account, balance, nonce, code, storage word and transient word
is the one that `w` says. Only the records of past reads are left out. -/
structure Is (w : World) (account : Address) (state : TransactionState) : Prop where
  storage : ∀ slot, storageOf state account slot = w.storage slot
  transient : ∀ slot, transientOf state account slot = w.transient slot
  otherStorage : ∀ other key, other ≠ account →
    state.getStorage other key = w.base.getStorage other key
  otherTransient : ∀ other key, other ≠ account →
    state.getTransientStorage other key = w.base.getTransientStorage other key
  accounts : ∀ other, state.getAccountOptional other = w.base.getAccountOptional other
  codes : ∀ hash, state.getCode hash = w.base.getCode hash

/-- A state is the world that it gives. -/
theorem of_is (state : TransactionState) (account : Address) : (of state account).Is account state :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

end World

/-! ## The messages that the code sends -/

/-- `c` is a call of kind `kind` to `dest` with the calldata `input`, sent by the frame of `frame`.

Every field of the message is fixed as the EVM fixes it.
* DELEGATECALL keeps the sender, the value and the account of the calling frame, and moves nothing.
* CALL and STATICCALL come from the calling account, and here always with the value 0.
* The code is that of `dest` in the state at the moment of the call, or of its EIP-7702 delegate.
* The callee gets all the gas that the EVM allows, which is all but one part in 64. So no caller can
  meet the scripts below by starving its callees, whose failure it would then just pass on. -/
structure OutCall.Sends (c : OutCall) (frame : Msg) (kind : CallKind) (dest : Address)
    (input : ByteArray) : Prop where
  sender : c.message.caller = if kind = .delegatecall then frame.caller else frame.currentTarget
  currentTarget : c.message.currentTarget =
    if kind = .delegatecall then frame.currentTarget else dest
  target : c.message.target = some c.message.currentTarget
  value : c.message.value = if kind = .delegatecall then frame.value else 0
  shouldTransferValue : c.message.shouldTransferValue = (kind != .delegatecall)
  calldata : c.message.calldata = input
  isStatic : c.message.isStatic = (kind == .staticcall || frame.isStatic)
  isCallCode : c.message.isCallCode = false
  depth : c.message.depth = frame.depth + 1
  blockEnv : c.message.blockEnv = frame.blockEnv
  txEnv : c.message.txEnv = frame.txEnv
  gas : c.caller.gas = (c.caller.gas + c.message.gas) / 64
  callee : ∃ own, c.caller.state.getAccountCode dest = .ok own ∧
    match delegateOf frame.txEnv dest own with
    | none => c.message.codeAddress = some dest ∧ c.message.code = own ∧
        c.message.disablePrecompiles = false
    | some delegate => c.message.codeAddress = some delegate ∧
        c.caller.state.getAccountCode delegate = .ok c.message.code ∧
        c.message.disablePrecompiles = true

/-- EthLib's own message for a call meets `OutCall.Sends`, so the description is not empty. -/
theorem OutCall.sends_callMessage {kind : CallKind} (family : kind ≠ .callcode)
    {call : CallOperands} {callee : Callee} {gas reservoir : Nat} {caller ended : Frame}
    (value : call.value = 0) (share : caller.gas = (caller.gas + gas) / 64) {own : ByteArray}
    (code : caller.state.getAccountCode call.address = .ok own)
    (resolved : match delegateOf caller.message.txEnv call.address own with
      | none => callee.codeAddress = call.address ∧ callee.code = own ∧ callee.delegated = false
      | some delegate => callee.codeAddress = delegate ∧
          caller.state.getAccountCode delegate = .ok callee.code ∧ callee.delegated = true) :
    OutCall.Sends ⟨caller, callMessage kind call callee gas reservoir caller, ended⟩
      caller.message kind call.address
      (memoryReadBytes caller.memory call.inputStart.toNat call.inputSize.toNat) := by
  refine ⟨rfl, ?_, rfl, by simp [callMessage, value], rfl, rfl, rfl, ?_, rfl, rfl, rfl, share,
    own, code, ?_⟩
  · cases kind <;> first | rfl | exact absurd rfl family
  · cases kind <;> first | rfl | exact absurd rfl family
  · revert resolved
    cases delegateOf caller.message.txEnv call.address own with
    | none => rintro ⟨h1, h2, h3⟩; exact ⟨by simp [callMessage, h1], h2, h3⟩
    | some delegate => rintro ⟨h1, h2, h3⟩; exact ⟨by simp [callMessage, h1], h2, h3⟩

/-- The gas that EthLib grants to a call without value meets `OutCall.Sends`, when the call asks for
all the gas that is left, as `GAS` gives it. `left` is what remains once the call itself is paid. -/
theorem OutCall.gas_of_messageCallGas {asked gasLeft memoryCost extraGas : Nat}
    (paid : extraGas + memoryCost ≤ gasLeft) (all : gasLeft - memoryCost - extraGas ≤ asked) :
    let grant := (messageCallGas F 0 asked gasLeft memoryCost extraGas).subCall
    let left := gasLeft - memoryCost - extraGas - grant
    left = (left + grant) / 64 := by
  have fork : F ≥ .tangerineWhistle := by decide
  simp only [messageCallGas, messageCallGasUsing, maxMessageCallGas, fork, paid, and_self, ite_true]
  omega

/-! ## Reference scripts -/

/-- What the calling code sees when a call is over. -/
structure Reply where
  /-- The call succeeded. -/
  ok : Bool
  /-- The state that it left. After a failure this is the state before the call. -/
  world : World
  /-- The logs that it added, which a failure drops. -/
  logs : Array Log
  /-- The return data, or the revert data. -/
  output : ByteArray

/-- The reply of a call that was really run, as the code of `account` sees it. -/
def OutCall.reply (c : OutCall) (account : Address) : Reply where
  ok := c.ended.error.isNone
  world := .of c.ended.state account
  logs := if c.ended.error.isNone then c.ended.substate.logs else #[]
  output := c.ended.output

/-- The reply to a call that the EVM refuses to start, at the limit of the call depth. -/
def Reply.refused (w : World) : Reply := ⟨false, w, #[], .empty⟩

/-- What the calling code does about a callee without code. -/
inductive CodeRule where
  /-- It must give up: a call to an address without code never counts as done. -/
  | required
  /-- It may give up before the call, or send the call and judge the empty reply. -/
  | mayCheck
  /-- It sends the call all the same. -/
  | ignored
  deriving DecidableEq

/-- A reference model of the behaviour of some code, from one point on. -/
inductive Script where
  /-- Succeed in exactly the world `w`, with `logs` added in this order, and `output`. -/
  | finish (w : World) (logs : Array Log) (output : ByteArray)
  /-- Succeed in some world that meets `post`, with `logs` added in this order, and `output`. -/
  | finishIn (post : World → Prop) (logs : Array Log) (output : ByteArray)
  /-- Revert, with exactly `data`, or with data that the documents leave open. -/
  | revert (data : Option ByteArray)
  /-- In the world `w`, call `dest` with `input` and value 0, and go on from the reply. -/
  | call (kind : CallKind) (dest : Address) (input : ByteArray) (rule : CodeRule) (w : World)
      (next : Reply → Script)
  /-- Do one or the other. The documents leave this open, and both are safe. -/
  | either (one other : Script)

/-- The message stopped early: it ran out of gas, or it tried to write in a static call.

Its state is then the state before the message. -/
structure StoppedEarly (message : Msg) (start : TransactionState) (ended : Frame) : Prop where
  why : ended.error = some .outOfGas ∨
    (ended.error = some .writeInStaticContext ∧ message.isStatic = true)
  undone : ended.state.ReadsAs start

/-- The message reverted, and its state is the state before the message. -/
structure Reverted (start : TransactionState) (ended : Frame) : Prop where
  error : ended.error = some .revert
  undone : ended.state.ReadsAs start

/-- `Follows message start before ended script calls`: a run of `message` that sent `calls` and
ended as `ended` did what `script` says, unless it stopped early.

`start` and `before` are the state and the substate that the message was sent with. Between two
calls the state is fixed exactly, at the moment of each call and at the end. -/
inductive Follows (message : Msg) (start : TransactionState) (before : Substate) (ended : Frame) :
    Script → List OutCall → Prop
  /-- The end of the script. -/
  | finish {w : World} {logs : Array Log} {output : ByteArray} (succeeded : ended.error = none)
      (returned : ended.output = output) (left : w.Is message.currentTarget ended.state)
      (logged : ended.substate.logs = before.logs ++ logs) :
      Follows message start before ended (.finish w logs output) []
  /-- The end of the script, in a world that is not fixed word by word. -/
  | finishIn {post : World → Prop} {logs : Array Log} {output : ByteArray} {w : World}
      (succeeded : ended.error = none) (returned : ended.output = output) (meets : post w)
      (left : w.Is message.currentTarget ended.state)
      (logged : ended.substate.logs = before.logs ++ logs) :
      Follows message start before ended (.finishIn post logs output) []
  /-- A revert that the script asks for. -/
  | revert {data : Option ByteArray} (reverted : Reverted start ended)
      (reason : ∀ d, data = some d → ended.output = d) :
      Follows message start before ended (.revert data) []
  /-- A call that the script asks for, and then the rest of the script, from its real reply.

  Where code is required, the code of `dest` is not empty, whatever its size. `HasCode` would ask too much
  here: a code of `2 ^ 256` bytes, which no chain can hold, has the size 0 for it, but runs and answers. -/
  | call {kind : CallKind} {dest : Address} {input : ByteArray} {rule : CodeRule} {w : World}
      {next : Reply → Script} {c : OutCall} {rest : List OutCall}
      (sent : c.Sends message kind dest input) (now : w.Is message.currentTarget c.caller.state)
      (coded : rule = .required → c.caller.state.getAccountCode dest ≠ .ok .empty)
      (tail : Follows message start before ended (next (c.reply message.currentTarget)) rest) :
      Follows message start before ended (.call kind dest input rule w next) (c :: rest)
  /-- At the limit of the call depth no message is sent, and the call counts as failed. -/
  | refused {kind : CallKind} {dest : Address} {input : ByteArray} {rule : CodeRule} {w : World}
      {next : Reply → Script} {rest : List OutCall} (deep : STACK_DEPTH_LIMIT ≤ message.depth)
      (tail : Follows message start before ended (next (.refused w)) rest) :
      Follows message start before ended (.call kind dest input rule w next) rest
  /-- The callee has no code, and the code gives up before the call. -/
  | noCode {kind : CallKind} {dest : Address} {input : ByteArray} {rule : CodeRule} {w : World}
      {next : Reply → Script} (checks : rule ≠ .ignored) (empty : ¬HasCode w.base dest)
      (reverted : Reverted start ended) :
      Follows message start before ended (.call kind dest input rule w next) []
  /-- The callee has no code, and the code gives up after the call, which did nothing: it reverts, or it
  stops early, as it may at any other point. It never succeeds. -/
  | noCodeReply {kind : CallKind} {dest : Address} {input : ByteArray} {rule : CodeRule} {w : World}
      {next : Reply → Script} {c : OutCall} (checks : rule ≠ .ignored)
      (empty : ¬HasCode w.base dest) (sent : c.Sends message kind dest input)
      (now : w.Is message.currentTarget c.caller.state)
      (gaveUp : StoppedEarly message start ended ∨ Reverted start ended) :
      Follows message start before ended (.call kind dest input rule w next) [c]
  /-- The first of two ways that the documents leave open. -/
  | one {one other : Script} {calls : List OutCall}
      (h : Follows message start before ended one calls) :
      Follows message start before ended (.either one other) calls
  /-- The second of them. -/
  | other {one other : Script} {calls : List OutCall}
      (h : Follows message start before ended other calls) :
      Follows message start before ended (.either one other) calls
  /-- At any point the run may stop early. -/
  | early {script : Script} (stopped : StoppedEarly message start ended) :
      Follows message start before ended script []

/-- The run did what `script` says. Only if its message is larger than a real one, it may also have
reverted, at any point and with any data.

The documents do not say that Solidity gives up when some data needs `2 ^ 64` bytes of memory. This is
where that is allowed. Such a run changes nothing, and one that succeeds must follow the script. -/
def Behaves (message : Msg) (start : TransactionState) (before : Substate) (ended : Frame)
    (script : Script) (calls : List OutCall) : Prop :=
  Follows message start before ended script calls ∨ (¬RealSize message ∧ Reverted start ended)

/-! ## Implementing a script -/

/-- Safety: whatever the gas, the sender and the callees, `code` does what the script says.

`α` lists the requests, `covers` says which calls make a request, and `script` is the intended
behaviour on the state in which the code starts. A run that stops early has no effect. -/
def Obeys {α : Type} (code : ByteArray) (covers : α → Msg → World → Prop)
    (script : α → Msg → World → Script) : Prop :=
  ∀ (request : α) (message : Msg) (state entry : TransactionState)
    (substate entrySubstate : Substate) (ended : Frame),
    CallOf code message → Entered F message state substate entry entrySubstate →
    covers request message (.of entry message.currentTarget) →
    Completed message state substate ended →
    ∃ calls, Runs message state substate entry calls ended ∧
      Behaves message state substate ended
        (script request message (.of entry message.currentTarget)) calls

/-- The callees leave the caller what it needs: all but the last use at most `2 ^ 22` gas together,
and each reply has at most 64 KiB.

The last callee may use all the gas that it gets, since the EVM keeps back one part in 64. -/
structure Modest (calls : List OutCall) : Prop where
  gas : (calls.dropLast.map fun c => c.message.gas - c.ended.gas).sum ≤ 2 ^ 22
  replies : ∀ c ∈ calls, c.ended.output.size ≤ 2 ^ 16

/-- All the callees together use at most `2 ^ 22` gas and return at most 64 KiB.

This is for code that still has much to do after its last call. -/
structure ModestInAll (calls : List OutCall) : Prop where
  gas : (calls.map fun c => c.message.gas - c.ended.gas).sum ≤ 2 ^ 22
  replies : (calls.map fun c => c.ended.output.size).sum ≤ 2 ^ 16

/-- Liveness: with enough gas `code` does all that the script says, and does not stop early.

"Enough" is one number for all such calls, and no more than a transaction can hand to the contract that it
calls (`CALL_GAS`). The run always has an outcome. That it follows the script to its end is only claimed for
callees that leave `code` the gas for it, as `modest` says. -/
def FinishesIf {α : Type} (modest : List OutCall → Prop) (code : ByteArray)
    (covers : α → Msg → World → Prop) (script : α → Msg → World → Script) : Prop :=
  ∃ minGas, minGas ≤ CALL_GAS ∧
    ∀ (request : α) (message : Msg) (state entry : TransactionState)
      (substate entrySubstate : Substate),
      CallOf code message → minGas ≤ message.gas → Ready message state →
      Entered F message state substate entry entrySubstate →
      covers request message (.of entry message.currentTarget) →
      ∃ calls ended, Completed message state substate ended ∧
        Runs message state substate entry calls ended ∧
        (modest calls → (ended.error = none ∨ ended.error = some .revert) ∧
          Follows message state substate ended
            (script request message (.of entry message.currentTarget)) calls)

/-- Liveness for code whose last callee may use all the gas that it gets. -/
def Finishes {α : Type} (code : ByteArray) (covers : α → Msg → World → Prop)
    (script : α → Msg → World → Script) : Prop :=
  FinishesIf Modest code covers script

/-- `code` never succeeds on the calls that `covers` admits, sends nothing on them, and changes
nothing, whatever the gas and the size of the calldata. -/
def Rejects (code : ByteArray) (covers : Msg → World → Prop) : Prop :=
  ∀ (message : Msg) (state entry : TransactionState) (substate entrySubstate : Substate)
    (ended : Frame),
    CallOf code message → Entered F message state substate entry entrySubstate →
    covers message (.of entry message.currentTarget) → Completed message state substate ended →
    Runs message state substate entry [] ended ∧
      (StoppedEarly message state ended ∨ Reverted state ended)

/-- With enough gas, `code` really reverts on the calls that `covers` admits, and so gives back the
gas that is left. -/
def RevertsWithGas (code : ByteArray) (covers : Msg → World → Prop) : Prop :=
  Finishes (α := Unit) code (fun _ => covers) fun _ _ _ => .revert none

/-- `code` never succeeds on the calls that `covers` admits, and changes nothing, whatever the gas.

Unlike `Rejects`, this allows that `code` sends calls before it fails. They are undone too. -/
def Fails (code : ByteArray) (covers : Msg → World → Prop) : Prop :=
  ∀ (message : Msg) (state entry : TransactionState) (substate entrySubstate : Substate)
    (ended : Frame),
    CallOf code message → Entered F message state substate entry entrySubstate →
    covers message (.of entry message.currentTarget) → Completed message state substate ended →
    ended.error ≠ none ∧ ended.state.ReadsAs state

end AaveV3EthereumVerify.Spec
