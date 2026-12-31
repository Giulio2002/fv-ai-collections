import Weth9Verify.Proofs.Exec.Writes

/-!
# `CALL`, as WETH9 uses it (`Weth9Verify.Proofs.Exec.Call`)

WETH9 has one `CALL`. It passes no input, takes no output, and passes the gas of Solidity's
`transfer`: 2,300 if the value is zero, and else 0 plus the stipend of 2,300.

`callStep_payment` gives the three ways in which it can go: it fails, it sends no message and pushes
0, or it sends exactly one message, whose every field is known.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (Address U256 toAddressMasked)
open EthLib.Execution.Blocks (Log)
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.Evm.Logic
open Weth9Verify.Evm
open Weth9Verify.Code.Weth9
open Weth9Verify.Spec.Weth9

/-- The message of a payment of `value` wei from WETH9 to `dst`, in the context of `msg`. -/
def paymentTo (msg : Msg) (dst : Address) (value : U256) (gas : Nat) (receiver : Receiver) : Msg :=
  { payment msg value gas receiver with
    target := some dst
    currentTarget := dst
    isStatic := msg.isStatic }

/-- Outside a static context, a payment to the caller is the payment of the specification. -/
theorem paymentTo_caller {msg : Msg} (dynamic : msg.isStatic = false) (value : U256) (gas : Nat)
    (receiver : Receiver) :
    paymentTo msg msg.caller value gas receiver = payment msg value gas receiver := by
  unfold paymentTo
  rw [dynamic]
  rfl

/-- `next` is `evm` with other gas, the stack `stack`, and other records of what was read. -/
structure Like (evm : Frame) (pc : Nat) (stack : List U256) (next : Frame) : Prop where
  pc : next.pc = pc
  stack : next.stack.val = stack
  memory : next.memory = evm.memory
  code : next.code = evm.code
  dests : next.validJumpDestinations = evm.validJumpDestinations
  running : next.running = evm.running
  message : next.message = evm.message
  output : next.output = evm.output
  error : next.error = evm.error
  state : SetsStorage (storeOf evm.state) evm.state next.state
  sub : Adds false [] evm.substate next.substate

theorem popCallOperands_call {evm : Frame} {g d v i z o y : U256} {rest : List U256}
    (st : evm.stack.val = g :: d :: v :: i :: z :: o :: y :: rest) :
    ∃ bounded, popCallOperands .call evm =
      .ok (⟨g, toAddressMasked d, v, i, z, o, y⟩, { evm with stack := ⟨rest, bounded⟩ }) := by
  rcases evm with ⟨pc, ⟨items, bounded⟩, memory, code, dests, gas, running, message, output,
    returnData, state, substate, error⟩
  simp only at st
  subst st
  exact ⟨_, rfl⟩

theorem callBaseCost_fusaka (access : AccessKind) : callBaseCost TARGET_FORK access ≤ 2600 := by
  cases access <;> decide

theorem accountAccessCost_fusaka (access : AccessKind) :
    accountAccessCost TARGET_FORK access ≤ 2600 := by
  cases access <;> decide

/-- The code that runs at an address, with EIP-7702. EthLib's state may lack it. -/
theorem accessDelegation_cases (evm : Frame) (address : Address) (known : Nat) :
    (∃ e, accessDelegation evm address known = .error (.state e) ∧
      ¬∃ receiver, Receives evm.message.txEnv evm.state address receiver) ∨
    ∃ callee state substate, accessDelegation evm address known =
        .ok (callee, { evm with state, substate }) ∧
      state.ReadsAs evm.state ∧ Adds false [] evm.substate substate ∧ callee.accessCost ≤ 2600 ∧
      Receives evm.message.txEnv evm.state address
        ⟨callee.codeAddress, callee.code, callee.delegated⟩ := by
  unfold accessDelegation bindDelegation
  cases own : evm.state.getAccountCode address with
  | error e =>
    refine .inl ⟨e, by simp only [Except.mapError, bind, Except.bind], ?_⟩
    rintro ⟨receiver, code, found, -⟩
    rw [own] at found
    cases found
  | ok code =>
    simp only [Except.mapError, bind, Except.bind]
    cases delegate : delegateOf evm.message.txEnv address code with
    | none =>
      refine .inr ⟨_, evm.state, evm.substate, rfl, .refl _, .refl _ _, Nat.zero_le _, code, own, ?_⟩
      rw [delegate]
    | some delegate' =>
      obtain ⟨access, addresses, acc⟩ := accessAddress_eq evm delegate'
      have pass : ∀ (frame : Frame) (n : Nat), checkGas frame n = .ok () := by
        intro frame n
        unfold checkGas
        rw [ite_eq_right (fun h => absurd h.1 (by decide))]
        rfl
      simp only [acc, pass]
      have same : (evm.state.recordAccountRead delegate').getAccountCode delegate' =
        evm.state.getAccountCode delegate' := rfl
      simp only [recordAccountRead, same]
      cases theirs : evm.state.getAccountCode delegate' with
      | error e =>
        refine .inl ⟨e, rfl, ?_⟩
        rintro ⟨receiver, code', found, runs⟩
        rw [own] at found
        cases found
        rw [delegate] at runs
        obtain ⟨code', found, -⟩ := runs
        rw [theirs] at found
        cases found
      | ok code' =>
        refine .inr ⟨_, _, _, rfl, (TransactionState.ReadsAs.refl _).recordAccountRead _,
          ⟨by simp, by simp, rfl, rfl, fun _ => rfl⟩, accountAccessCost_fusaka _, code, own, ?_⟩
        rw [delegate]
        exact ⟨code', theirs, rfl⟩

/-- The gas that Solidity's `transfer` asks for. -/
def askedGas (value : U256) : U256 := BinOp.mul.run (UnOp.iszero.run value) (BitVec.ofNat 256 2300)

theorem askedGas_eq (value : U256) :
    (askedGas value).toNat + (if value = 0 then 0 else CALL_STIPEND) = 2300 := by
  unfold askedGas
  by_cases zero : value = 0
  · subst zero
    decide +kernel
  · have : UnOp.iszero.run value = 0 := by
      simp only [UnOp.run, isZero, zero, ite_false]
    rw [this, ite_eq_right zero]
    have : BinOp.mul.run 0 (BitVec.ofNat 256 2300) = (0 : U256) := by decide +kernel
    rw [this]
    rfl

theorem callNewAccountCost_fusaka (state : TransactionState) (address : Address) (value : U256) :
    callNewAccountCost TARGET_FORK state address value ≤ 25000 := by
  unfold callNewAccountCost
  rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  split <;> decide

theorem callValueCost_fusaka (value : U256) :
    callValueCost TARGET_FORK value = if value = 0 then 0 else 9000 := by
  unfold callValueCost
  split
  · rfl
  · rw [ite_eq_right (by decide)]
    rfl

/-- The price of a payment, apart from the gas that it passes on. -/
theorem callExtraGas_le (state : TransactionState) (call : CallOperands) (access : AccessKind)
    (callee : Callee) (h : callee.accessCost ≤ 2600) :
    callExtraGas TARGET_FORK .call state call access callee ≤ 39200 ∧
      (call.value ≠ 0 → 9000 ≤ callExtraGas TARGET_FORK .call state call access callee) := by
  have base := callBaseCost_fusaka access
  have fresh := callNewAccountCost_fusaka state call.address call.value
  have value := callValueCost_fusaka call.value
  have new : callNewAccountExecutionGas TARGET_FORK .call state call =
      callNewAccountCost TARGET_FORK state call.address call.value := rfl
  unfold callExtraGas
  rw [new, value]
  constructor
  · split <;> omega
  · intro hv
    rw [ite_eq_right hv]
    omega

/-- A payment pays its price and the gas that it passes on, or it runs out of gas. -/
theorem payCall_cases (call : CallOperands) (extra : Nat) (evm : Frame)
    (asked : call.gas = askedGas call.value) (small : extra ≤ 39200)
    (large : call.value ≠ 0 → 9000 ≤ extra) :
    (payCall .call call 0 extra 0 evm = .error .outOfGas ∧ evm.gas < 50000) ∨
    ∃ sent left, payCall .call call 0 extra 0 evm = .ok (sent, { evm with gas := left }) ∧
      IsPaymentGas call.value sent ∧ (50000 ≤ evm.gas → sent = PAYMENT_GAS) ∧
      left + sent ≤ evm.gas ∧ evm.gas ≤ left + 41500 := by
  rw [payCall_eq, ite_eq_right (fun h => absurd h.1 (by decide))]
  have total := askedGas_eq call.value
  rw [← asked] at total
  have stipend : CALL_STIPEND = 2300 := rfl
  have payment : PAYMENT_GAS = 2300 := rfl
  by_cases enough : extra + 0 ≤ evm.gas
  · have price := messageCallGas_of_le (fork := TARGET_FORK) (by decide) (value := call.value)
      (gas := call.gas.toNat) (gasLeft := evm.gas) (memoryCost := 0) (extraGas := extra)
      (stipend := CALL_STIPEND) enough
    have cap := maxMessageCallGas_le (evm.gas - 0 - extra)
    refine .inr ⟨min call.gas.toNat (maxMessageCallGas (evm.gas - 0 - extra)) +
      (if call.value = 0 then 0 else CALL_STIPEND),
      evm.gas - (min call.gas.toNat (maxMessageCallGas (evm.gas - 0 - extra)) + extra + 0),
      ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · show (chargeGas evm _ >>= _) = _
      simp only [GasMeter.gasLeft, price]
      rw [chargeGas_eq_ok_iff.mpr ⟨by omega, rfl⟩]
      rfl
    · omega
    · intro hv
      rw [ite_eq_right hv] at total ⊢
      omega
    · intro rich
      have : call.gas.toNat ≤ maxMessageCallGas (evm.gas - 0 - extra) := by
        unfold maxMessageCallGas
        omega
      omega
    · by_cases hv : call.value = 0
      · rw [ite_eq_left hv]; omega
      · have := large hv
        rw [ite_eq_right hv]; omega
    · omega
  · refine .inl ⟨?_, by omega⟩
    have price : messageCallGas TARGET_FORK call.value call.gas.toNat evm.gas 0 extra =
        { cost := call.gas.toNat + extra,
          subCall := call.gas.toNat + if call.value = 0 then 0 else CALL_STIPEND } := by
      unfold messageCallGas messageCallGasUsing
      simp only [enough, and_false, ite_false]
    show (chargeGas evm _ >>= _) = _
    simp only [GasMeter.gasLeft, price]
    rw [chargeGas_eq_error_iff.mpr ⟨by omega, rfl⟩]
    rfl

theorem Like.trans {evm mid next : Frame} {pc pc' : Nat} {stack stack' : List U256}
    (h : Like evm pc stack mid) (h' : Like mid pc' stack' next) : Like evm pc' stack' next where
  pc := h'.pc
  stack := h'.stack
  memory := h'.memory.trans h.memory
  code := h'.code.trans h.code
  dests := h'.dests.trans h.dests
  running := h'.running.trans h.running
  message := h'.message.trans h.message
  output := h'.output.trans h.output
  error := h'.error.trans h.error
  state := by
    have := h'.state
    rw [SetsStorage.store h.state] at this
    exact SetsStorage.trans h.state this
  sub := h.sub.trans h'.sub

theorem memoryExtend_zero (memory : ByteArray) : memoryExtend memory 0 = memory := by
  rw [memoryExtend_eq]
  exact ByteArray.append_empty

/-- `after` is the frame `sender` once its message has ended in `child`: it is past the `CALL`, with
the success flag on the stack, in the state that the callee left. -/
structure Resumed (sender child after : Frame) : Prop where
  pc : after.pc = sender.pc + 1
  stack : after.stack.val = (if child.error.isNone then 1 else 0) :: sender.stack.val
  memory : after.memory = sender.memory
  code : after.code = sender.code
  dests : after.validJumpDestinations = sender.validJumpDestinations
  running : after.running = sender.running
  message : after.message = sender.message
  output : after.output = sender.output
  error : after.error = sender.error
  state : after.state = child.state
  sub : after.substate = (incorporateChild TARGET_FORK sender child).substate
  gas : after.gas = sender.gas + child.gas

theorem resumeCall_eq (sender child : Frame) (o y : U256) (hy : y = 0)
    (room : sender.stack.val.length < STACK_LIMIT) :
    ∃ after, resumeCall TARGET_FORK sender 0 o y child = .ok after ∧
      Resumed sender child after := by
  subst hy
  have none' : child.output.extract 0 (min (0 : U256).toNat child.output.size) = .empty := by
    simp
  have write : ∀ memory : ByteArray, memoryWrite memory o.toNat .empty = memory := by
    intro memory
    rw [memoryWrite_eq]
    exact ite_eq_left rfl
  unfold resumeCall pushWord Stack.push
  simp only [incorporateChild_eq, refillStateGas, GasMeter.refill, ite_self]
  rw [dite_eq_right (Nat.ne_of_lt room)]
  simp only [bind, Except.bind, pure, Except.pure, none', write]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (congrArg Evm.substate (incorporateChild_eq sender child)).symm, rfl⟩

theorem skipCall_eq (evm : Frame) (gas : Nat) (room : evm.stack.val.length < STACK_LIMIT) :
    ∃ after, skipCall evm gas 0 = .ok after ∧ after.gas = evm.gas + gas ∧
      Like evm (evm.pc + 1) (0 :: evm.stack.val) after := by
  unfold skipCall pushWord Stack.push
  rw [dite_eq_right (Nat.ne_of_lt room)]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, setsStorage_refl _, .refl _ _⟩

/-- Once a payment is paid for, it fails in a static frame, or it is skipped, or it is sent. -/
theorem finishCall_cases (call : CallOperands) (callee : Callee) (sent : Nat) (evm : Frame)
    (input : call.inputSize = 0) (output : call.outputSize = 0)
    (room : evm.stack.val.length < STACK_LIMIT) (who : evm.message.currentTarget = WETH) :
    (evm.message.isStatic = true ∧ call.value ≠ 0 ∧
      finishCall .call call callee sent 0 0 evm = .error .writeInStaticContext) ∨
    (¬(evm.message.isStatic = true ∧ call.value ≠ 0) ∧
      (etherHeld evm.state < call.value.toNat ∨ STACK_DEPTH_LIMIT ≤ evm.message.depth) ∧
      ∃ after, finishCall .call call callee sent 0 0 evm = .ok (.next after) ∧
        after.gas = evm.gas + sent ∧ Like evm (evm.pc + 1) (0 :: evm.stack.val) after) ∨
    (¬(evm.message.isStatic = true ∧ call.value ≠ 0) ∧
      call.value.toNat ≤ etherHeld evm.state ∧ evm.message.depth < STACK_DEPTH_LIMIT ∧
      ∃ sender resume, finishCall .call call callee sent 0 0 evm =
          .ok (.child sender (paymentTo evm.message call.address call.value sent
            ⟨callee.codeAddress, callee.code, callee.delegated⟩) resume) ∧
        sender.gas = evm.gas ∧ Like evm evm.pc evm.stack.val sender ∧
        ∀ child, ∃ after, resume child = .ok after ∧ Resumed sender child after) := by
  unfold finishCall finishCallUsing
  by_cases static : evm.message.isStatic = true ∧ call.value ≠ 0
  · refine .inl ⟨static.1, static.2, ?_⟩
    rw [ite_eq_left ⟨rfl, static⟩]
  · rw [ite_eq_right (fun h => static h.2)]
    refine .inr ?_
    have like : Like evm evm.pc evm.stack.val (callerFrame evm 0) :=
      ⟨rfl, rfl, memoryExtend_zero _, rfl, rfl, rfl, rfl, rfl, rfl,
        setsStorage_of_readsAs ((TransactionState.ReadsAs.refl _).recordAccountRead _), .refl _ _⟩
    have held : ((callerFrame evm 0).state.getAccount
        (callerFrame evm 0).message.currentTarget).balance.toNat = etherHeld evm.state := by
      rw [like.message, who, SetsStorage.account like.state]
      rfl
    have room' : (callerFrame evm 0).stack.val.length < STACK_LIMIT := by
      rw [like.stack]; exact room
    by_cases poor : ((callerFrame evm 0).state.getAccount
        (callerFrame evm 0).message.currentTarget).balance < call.value
    · refine .inl ⟨static, .inl ?_, ?_⟩
      · rw [← held]
        exact BitVec.lt_def.mp poor
      · simp only [poor, ite_true]
        obtain ⟨after, eq, gas, like'⟩ := skipCall_eq (callerFrame evm 0) sent room'
        refine ⟨after, ?_, gas, like.trans like'⟩
        show StepResult.next <$> skipCall (callerFrame evm 0) sent 0 = _
        rw [eq]
        rfl
    · simp only [poor, ite_false]
      unfold genericCall
      by_cases deep : (callerFrame evm 0).message.depth + 1 > STACK_DEPTH_LIMIT
      · refine .inl ⟨static, .inr ?_, ?_⟩
        · rw [like.message] at deep
          omega
        · rw [ite_eq_left deep]
          obtain ⟨after, eq, gas, like'⟩ := skipCall_eq (callerFrame evm 0) sent room'
          refine ⟨after, ?_, gas, like.trans like'⟩
          show StepResult.next <$> skipCall (callerFrame evm 0) sent 0 = _
          rw [eq]
          rfl
      · refine .inr ⟨static, ?_, ?_, callerFrame evm 0, _, ?_, rfl, like, fun child =>
          resumeCall_eq _ child call.outputStart call.outputSize output room'⟩
        · rw [← held]
          exact BitVec.le_def.mp (BitVec.not_lt.mp poor)
        · rw [like.message] at deep
          omega
        · rw [ite_eq_right deep]
          congr 2
          unfold callMessage paymentTo payment
          simp only [who, input, like.message]
          have : memoryReadBytes (callerFrame evm 0).memory call.inputStart.toNat
              (0 : U256).toNat = .empty := by
            unfold memoryReadBytes
            exact ite_eq_left rfl
          rw [this]
          rfl

/-- The step of a payment. It fails, for one of three reasons. Or it is skipped and pushes 0. Or it
sends one message, and goes on whatever its callee did. -/
theorem callStep_payment {evm : Frame} {d v i o : U256} {rest : List U256}
    (st : evm.stack.val = askedGas v :: d :: v :: i :: 0 :: o :: 0 :: rest)
    (who : evm.message.currentTarget = WETH) :
    (StepFails (callStep .call evm) ∧ (evm.gas < 50000 ∨
      (evm.message.isStatic = true ∧ v ≠ 0) ∨
      ¬∃ receiver, Receives evm.message.txEnv evm.state (toAddressMasked d) receiver)) ∨
    (¬(evm.message.isStatic = true ∧ v ≠ 0) ∧
      (etherHeld evm.state < v.toNat ∨ STACK_DEPTH_LIMIT ≤ evm.message.depth) ∧
      ∃ after, callStep .call evm = .ok (.next after) ∧
        after.gas ≤ evm.gas ∧ evm.gas ≤ after.gas + 50000 ∧
        Like evm (evm.pc + 1) (0 :: rest) after) ∨
    (¬(evm.message.isStatic = true ∧ v ≠ 0) ∧
      v.toNat ≤ etherHeld evm.state ∧ evm.message.depth < STACK_DEPTH_LIMIT ∧
      ∃ sender receiver gas resume, callStep .call evm =
          .ok (.child sender (paymentTo evm.message (toAddressMasked d) v gas receiver) resume) ∧
        Receives evm.message.txEnv evm.state (toAddressMasked d) receiver ∧
        IsPaymentGas v gas ∧ (50000 ≤ evm.gas → gas = PAYMENT_GAS) ∧
        sender.gas + gas ≤ evm.gas ∧ evm.gas ≤ sender.gas + 50000 ∧
        Like evm evm.pc rest sender ∧
        ∀ child, ∃ after, resume child = .ok after ∧ Resumed sender child after) := by
  obtain ⟨bounded, pops⟩ := popCallOperands_call st
  have room : rest.length < STACK_LIMIT := by
    have := evm.stack.property
    rw [st] at this
    simp only [List.length_cons] at this
    omega
  rw [callStep_eq]
  simp only [pops, bind, Except.bind]
  rw [ite_eq_right (fun h => absurd h.1 (by decide))]
  obtain ⟨access, addresses, acc⟩ := accessAddress_eq { evm with stack := ⟨rest, bounded⟩ }
    (toAddressMasked d)
  have growth : extendMemory evm.memory.size [(i, 0), (o, 0)] = ⟨0, 0⟩ := by simp [extendMemory]
  have pass : ∀ (frame : Frame) (n : Nat), checkGas frame n = .ok () := by
    intro frame n
    unfold checkGas
    rw [ite_eq_right (fun h => absurd h.1 (by decide))]
    rfl
  have noState : ∀ (state : TransactionState) (call : CallOperands),
      callNewAccountStateGas TARGET_FORK .call state call = 0 := by
    intro state call
    unfold callNewAccountStateGas
    exact ite_eq_right (fun h => absurd h.1 (by decide))
  simp only [acc, growth, pass, noState]
  -- The frame once it has read the callee.
  generalize hread : recordAccountRead _ (toAddressMasked d) = read
  have like : Like evm evm.pc rest read := by
    subst hread
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      setsStorage_of_readsAs ((TransactionState.ReadsAs.refl _).recordAccountRead _),
      ⟨by simp [recordAccountRead], by simp [recordAccountRead], rfl, rfl, fun _ => rfl⟩⟩
  have gasRead : read.gas = evm.gas := by subst hread; rfl
  have receives : ∀ receiver, Receives read.message.txEnv read.state (toAddressMasked d) receiver ↔
      Receives evm.message.txEnv evm.state (toAddressMasked d) receiver := by
    subst hread
    exact fun _ => Iff.rfl
  rcases accessDelegation_cases read (toAddressMasked d) _ with
    ⟨e, fails, missing⟩ | ⟨callee, state, substate, ok, reads, adds, price, receiver⟩
  · refine .inl ⟨.inl ⟨.state e, ?_⟩, .inr (.inr fun ⟨receiver, h⟩ =>
      missing ⟨receiver, (receives _).mpr h⟩)⟩
    rw [fails]
    rfl
  · rw [ok]
    simp only
    generalize hmid : ({ read with state := state, substate := substate } : Frame) = mid
    have like' : Like evm evm.pc rest mid := by
      refine like.trans ?_
      subst hmid
      exact ⟨like.pc, like.stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl, setsStorage_of_readsAs reads,
        adds⟩
    have gasMid : mid.gas = evm.gas := by subst hmid; exact gasRead
    obtain ⟨small, large⟩ := callExtraGas_le state
      ⟨askedGas v, toAddressMasked d, v, i, 0, o, 0⟩ access callee price
    rcases payCall_cases ⟨askedGas v, toAddressMasked d, v, i, 0, o, 0⟩ _ mid rfl small large with
      ⟨out, short⟩ | ⟨sent, left, paid, payment, full, spent, bound⟩
    · refine .inl ⟨.inr ⟨exceptionalHalt mid .outOfGas, ?_, rfl, by simp [exceptionalHalt], rfl⟩,
        .inl (by omega)⟩
      rw [out]
      rfl
    · rw [paid]
      simp only
      generalize hpaid : ({ mid with gas := left } : Frame) = after
      have like'' : Like evm evm.pc rest after := by
        subst hpaid
        exact ⟨like'.pc, like'.stack, like'.memory, like'.code, like'.dests, like'.running,
          like'.message, like'.output, like'.error, like'.state, like'.sub⟩
      have gasAfter : after.gas = left := by subst hpaid; rfl
      have heldSame : etherHeld after.state = etherHeld evm.state := by
        unfold etherHeld TransactionState.balanceOf
        rw [SetsStorage.account like''.state]
      rcases finishCall_cases ⟨askedGas v, toAddressMasked d, v, i, 0, o, 0⟩ callee sent after
          rfl rfl (by rw [like''.stack]; exact room) (by rw [like''.message]; exact who) with
        ⟨static, value, fails⟩ | ⟨dynamic, why, next, eq, gas, skip⟩ |
        ⟨dynamic, rich, shallow, sender, resume, eq, gas, same, resumes⟩
      · refine .inl ⟨.inr ⟨exceptionalHalt mid .writeInStaticContext, ?_, rfl,
          by simp [exceptionalHalt], rfl⟩, .inr (.inl ⟨by rw [← like''.message]; exact static,
            value⟩)⟩
        rw [fails]
        rfl
      · refine .inr (.inl ⟨by rw [← like''.message]; exact dynamic, ?_, next, ?_, by omega,
          by omega, ?_⟩)
        · rw [← heldSame, ← like''.message]
          exact why
        · rw [eq]
          rfl
        · have := like''.trans skip
          rw [like''.pc, like''.stack] at this
          exact this
      · refine .inr (.inr ⟨by rw [← like''.message]; exact dynamic, ?_, ?_, sender, _, sent, resume,
          ?_, (receives _).mp receiver, payment, fun h => full (by omega), by omega, by omega, ?_,
          resumes⟩)
        · rw [← heldSame]
          exact rich
        · rw [← like''.message]
          exact shallow
        · rw [eq, like''.message]
          rfl
        · have := like''.trans same
          rw [like''.pc, like''.stack] at this
          exact this

end Weth9Verify.Proofs.Exec
