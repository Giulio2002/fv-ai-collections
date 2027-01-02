import AaveV3EthereumVerify.Proofs.Sym.Data
import AaveV3EthereumVerify.Proofs.Sym.StateOps
import EthLib.Execution.Proofs.Evm.Logic.Call
import EthLib.Execution.Proofs.Evm.Logic.Route
import EthLib.Execution.Proofs.Evm.Call.LoggedMoves

/-!
# Symbolic calls (`AaveV3EthereumVerify.Proofs.Sym.Call`)

CALL, STATICCALL and DELEGATECALL without value, with all the gas that is left.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Spec

variable {p : Par} {M : Msg} {bound : Nat} {Q : Goal} {log0 : Array Log} {s s' : SFrame}
  {e e₀ e₁ : Env} {c : Cfg} {evm after : Frame} {L : Limits} {F : Facts}

/-! ## What the step of a call does -/

/-- The operands of a call without value. -/
structure CallArgs where
  gas : U256
  dest : U256
  inStart : U256
  inSize : U256
  outStart : U256
  outSize : U256

/-- The words that the call pops. -/
def CallArgs.words (a : CallArgs) (kind : CallKind) : List U256 :=
  a.gas :: a.dest :: ((if kind.sendsValue then [0] else []) ++ [a.inStart, a.inSize, a.outStart, a.outSize])

def CallArgs.ranges (a : CallArgs) : List (U256 × U256) :=
  [(a.inStart, a.inSize), (a.outStart, a.outSize)]

def CallArgs.operands (a : CallArgs) : CallOperands :=
  ⟨a.gas, toAddressMasked a.dest, 0, a.inStart, a.inSize, a.outStart, a.outSize⟩

theorem CallArgs.rest_le {a : CallArgs} {kind : CallKind} {rest : List U256}
    (h : evm.stack.val = a.words kind ++ rest) : rest.length + 1 ≤ STACK_LIMIT := by
  have := evm.stack.property
  rw [h, List.length_append] at this
  have : 1 ≤ (a.words kind).length := by simp [CallArgs.words]
  omega

theorem popCallOperands_eq {a : CallArgs} {kind : CallKind} {rest : List U256}
    (h : evm.stack.val = a.words kind ++ rest) : popCallOperands kind evm =
      .ok (a.operands, { evm with stack := ⟨rest, Nat.le_of_succ_le (CallArgs.rest_le h)⟩ }) := by
  have full : evm.stack = ⟨a.words kind ++ rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  unfold popCallOperands popCallValue popWord
  cases hv : kind.sendsValue <;>
    simp only [full, CallArgs.words, hv, List.cons_append, List.nil_append, Stack.pop, bind, Except.bind,
      pure, Except.pure, ite_true, ite_false, Bool.false_eq_true] <;> rfl

/-- What a call finds at the address: the code that runs, and whose code it is. -/
def Resolved (M : Msg) (state : TransactionState) (dest : Address) (callee : Callee) : Prop :=
  ∃ own, state.getAccountCode dest = .ok own ∧
    match delegateOf M.txEnv dest own with
    | none => callee.codeAddress = dest ∧ callee.code = own ∧ callee.delegated = false
    | some delegate => callee.codeAddress = delegate ∧
        state.getAccountCode delegate = .ok callee.code ∧ callee.delegated = true

theorem accessDelegation_cases (evm : Frame) (dest : Address) (known : Nat) :
    (∃ x, accessDelegation evm dest known = .error (.state x)) ∨
    ∃ callee sub state', accessDelegation evm dest known =
        .ok (callee, { evm with substate := sub, state := state' }) ∧
      sub.logs = evm.substate.logs ∧ state'.ReadsAs evm.state ∧ callee.accessCost ≤ 2600 ∧
      Resolved evm.message evm.state dest callee := by
  unfold accessDelegation bindDelegation
  cases found : evm.state.getAccountCode dest with
  | error x => exact .inl ⟨x, rfl⟩
  | ok own =>
    simp only [Except.mapError, bind, Except.bind, pure, Except.pure]
    cases hd : delegateOf evm.message.txEnv dest own with
    | none =>
      exact .inr ⟨_, evm.substate, evm.state, rfl, rfl, .refl _, Nat.zero_le _, own, found, by rw [hd]; exact ⟨rfl, rfl, rfl⟩⟩
    | some delegate =>
      simp only [accessAddress_eq]
      have free : checkGas (fork := Spec.F) (Meter := Nat)
          { evm with substate := withAddress evm.substate delegate } (known + accountAccessCost Spec.F
            (AccessKind.of delegate evm.substate.accessedAddresses)) = .ok () := by
        unfold checkGas
        rw [ite_eq_right (by intro h; exact absurd h.1 (by decide))]
        rfl
      simp only [free]
      cases found' : (recordAccountRead (fork := Spec.F) (Meter := Nat)
          { evm with substate := withAddress evm.substate delegate } delegate).state.getAccountCode delegate with
      | error x => exact .inl ⟨x, rfl⟩
      | ok code =>
        refine .inr ⟨_, withAddress evm.substate delegate, evm.state.recordAccountRead delegate, rfl, rfl,
          .recordAccountRead (.refl _) _, ?_, own, found, ?_⟩
        · show accountAccessCost Spec.F _ ≤ 2600
          cases AccessKind.of delegate evm.substate.accessedAddresses <;> decide
        · rw [hd]
          exact ⟨rfl, found', rfl⟩

/-- The frame that sends a call, while the call runs. -/
def callerOf (evm : Frame) (a : CallArgs) (stack' : Stack) (sub : Substate) (state' : TransactionState)
    (gas : Nat) : Frame :=
  { evm with
    stack := stack', substate := sub, state := state'
    memory := grow evm.memory a.ranges, gas, returnData := .empty }

/-- The payment of a call that asks for all the gas, at our fork. -/
theorem payCall_cases {kind : CallKind} {call : CallOperands} (value : call.value = 0)
    {memoryCost extra : Nat} (asked : evm.gas ≤ call.gas.toNat) :
    let left := evm.gas - (extra + memoryCost)
    payCall kind call memoryCost extra 0 evm = if evm.gas < extra + memoryCost then .error .outOfGas else
      .ok (left - left / 64, { evm with gas := left / 64 }) := by
  intro left
  have fork : Spec.F ≥ .tangerineWhistle := by decide
  have fork' : ¬(Spec.F ≥ .glamsterdam ∧ kind = .call) := fun h => absurd h.1 (by decide)
  rw [payCall_eq, ite_eq_right fork']
  simp only [messageCallGas, messageCallGasUsing, maxMessageCallGas, fork, value, ite_true, true_and,
    GasMeter.gasLeft, chargeGas, GasMeter.charge, bind, Except.bind, pure, Except.pure, Nat.add_zero]
  by_cases less : evm.gas < extra + memoryCost
  · rw [ite_eq_left less, ite_eq_right (by omega : ¬extra + memoryCost ≤ evm.gas), ite_eq_left (by omega)]
  · rw [ite_eq_right less, ite_eq_left (by omega : extra + memoryCost ≤ evm.gas)]
    have : min call.gas.toNat (evm.gas - memoryCost - extra - (evm.gas - memoryCost - extra) / 64) =
        left - left / 64 := by omega
    rw [this, ite_eq_right (by omega)]
    have : evm.gas - (left - left / 64 + extra + memoryCost) = left / 64 := by omega
    rw [this]

theorem callExtraGas_le {kind : CallKind} {state : TransactionState} {call : CallOperands}
    (value : call.value = 0) (access : AccessKind) {callee : Callee} (h : callee.accessCost ≤ 2600) :
    callExtraGas Spec.F kind state call access callee ≤ 5200 := by
  have h1 : callBaseCost Spec.F access ≤ 2600 := by cases access <;> decide
  have h2 : callNewAccountExecutionGas Spec.F kind state call = 0 := by
    have f1 : ¬Spec.F ≥ .glamsterdam := by decide
    have f2 : Spec.F ≥ .spuriousDragon := by decide
    unfold callNewAccountExecutionGas callNewAccountCost
    simp only [value, f1, f2, true_or, ite_true, ite_self]
  have h3 : callValueCost Spec.F call.value = 0 := by rw [value]; rfl
  unfold callExtraGas
  omega

/-- A paid call without value sends its message, unless it is at the limit of the depth. -/
theorem finishCall_eq {kind : CallKind} {call : CallOperands} (value : call.value = 0) (callee : Callee)
    (gas expandBy : Nat) (evm : Frame) : finishCall kind call callee gas 0 expandBy evm =
      if STACK_DEPTH_LIMIT ≤ evm.message.depth then
        .next <$> skipCall (callerFrame evm expandBy) gas 0
      else .ok (.child (callerFrame evm expandBy)
        (callMessage kind call callee gas 0 (callerFrame evm expandBy))
        (resumeCall Spec.F (callerFrame evm expandBy) 0 call.outputStart call.outputSize)) := by
  unfold finishCall finishCallUsing genericCall
  rw [ite_eq_right (fun h => h.2.2 value), value]
  have : ∀ x : U256, ¬x < 0 := fun x h => Nat.not_lt_zero _ (BitVec.lt_def.mp h)
  simp only [this, ite_false]
  by_cases deep : STACK_DEPTH_LIMIT ≤ evm.message.depth
  · rw [ite_eq_left deep]
    exact ite_eq_left (Nat.lt_succ_of_le deep)
  · rw [ite_eq_right deep]
    exact ite_eq_right fun h => deep (Nat.le_of_lt_succ h)

theorem skipCall_eq {evm : Frame} (room : evm.stack.val.length < STACK_LIMIT) (gas : Nat) :
    skipCall evm gas 0 = .ok { evm with
      gas := evm.gas + gas, returnData := .empty, stack := ⟨0 :: evm.stack.val, room⟩, pc := evm.pc + 1 } := by
  have h := pushWord_eq (evm := { evm with gas := evm.gas + gas, returnData := .empty }) room 0
  show (pushWord { evm with gas := evm.gas + gas, returnData := .empty } 0 >>= fun evm =>
    pure (advance evm)) = _
  rw [h]
  rfl

theorem getAccountCode_of_readsAs {state state' : TransactionState} (h : state'.ReadsAs state)
    (a : Address) : state'.getAccountCode a = state.getAccountCode a := by
  unfold TransactionState.getAccountCode TransactionState.getAccount
  rw [(h.1 a List.not_mem_nil).1, h.2]

theorem Resolved.of_readsAs {state state' : TransactionState} (h : state'.ReadsAs state) {dest : Address}
    {callee : Callee} (r : Resolved M state dest callee) : Resolved M state' dest callee := by
  obtain ⟨own, h1, h2⟩ := r
  refine ⟨own, (getAccountCode_of_readsAs h dest).trans h1, ?_⟩
  revert h2
  cases delegateOf M.txEnv dest own with
  | none => exact id
  | some delegate => exact fun h2 => ⟨h2.1, (getAccountCode_of_readsAs h _).trans h2.2.1, h2.2.2⟩

/-- What the step of a call does. The call asks for all the gas, and sends no value.

It aborts with the whole run, or it is out of gas, or it is at the limit of the depth, or it sends the call. -/
theorem callStep_cases {a : CallArgs} {kind : CallKind} {rest : List U256}
    (h : evm.stack.val = a.words kind ++ rest) (asked : evm.gas ≤ a.gas.toNat) :
    (∃ x, callStep kind evm = .error (.state x)) ∨
    ∃ extra ≤ 5200,
      let price := extra + growCost evm.memory a.ranges
      let left := evm.gas - price
      (evm.gas < price ∧ ∃ halted : Frame, callStep kind evm = .ok (.next halted) ∧
        halted.running = false ∧ halted.error = some .outOfGas ∧ halted.state.ReadsAs evm.state) ∨
      (price ≤ evm.gas ∧ ∃ stack' sub state', stack'.val = rest ∧ sub.logs = evm.substate.logs ∧
        state'.ReadsAs evm.state ∧
        ((STACK_DEPTH_LIMIT ≤ evm.message.depth ∧ callStep kind evm = .ok (.next
            { callerOf evm a ⟨0 :: rest, CallArgs.rest_le h⟩ sub state' left with pc := evm.pc + 1 })) ∨
          (evm.message.depth < STACK_DEPTH_LIMIT ∧
            ∃ callee, Resolved evm.message state' (toAddressMasked a.dest) callee ∧
            let caller := callerOf evm a stack' sub state' (left / 64)
            callStep kind evm = .ok (.child caller
              (callMessage kind a.operands callee (left - left / 64) 0 caller)
              (resumeCall Spec.F caller 0 a.outStart a.outSize))))) := by
  have f1 : ¬Spec.F ≥ .glamsterdam := by decide
  have free : ∀ (evm : Frame) known, checkGas (fork := Spec.F) (Meter := Nat) evm known = .ok () := by
    intro evm known
    unfold checkGas
    rw [ite_eq_right (fun h => f1 h.1)]
    rfl
  let read : Frame := recordAccountRead (fork := Spec.F) (Meter := Nat) { evm with
    stack := ⟨rest, Nat.le_of_succ_le (CallArgs.rest_le h)⟩
    substate := withAddress evm.substate a.operands.address } a.operands.address
  let growth := extendMemory evm.memory.size a.ranges
  let access := AccessKind.of a.operands.address evm.substate.accessedAddresses
  let known := callBaseCost Spec.F access + callValueCost Spec.F a.operands.value + growth.cost
  have hread : read.state.ReadsAs evm.state := .recordAccountRead (.refl _) _
  have hstep : callStep kind evm = keepReads read .next (do
      let (callee, evm) ← accessDelegation read a.operands.address known
      keepReads evm .next do
        let (subCall, evm) ← payCall kind a.operands growth.cost
          (callExtraGas Spec.F kind evm.state a.operands access callee) 0 evm
        finishCall kind a.operands callee subCall 0 growth.expandBy evm) := by
    have hz : ∀ state, callNewAccountStateGas Spec.F kind state a.operands = 0 := by
      intro state
      unfold callNewAccountStateGas
      rw [ite_eq_right (fun h => f1 h.1)]
    rw [callStep_eq, popCallOperands_eq h]
    simp only [bind, Except.bind, f1, false_and, ite_false, accessAddress_eq, free, hz]
    rfl
  rcases accessDelegation_cases read a.operands.address known
    with ⟨x, hx⟩ | ⟨callee, sub, state', hx, hl, hs, hcost, resolved⟩
  · exact .inl ⟨x, by rw [hstep, hx]; rfl⟩
  · right
    refine ⟨callExtraGas Spec.F kind state' a.operands access callee, callExtraGas_le rfl access hcost, ?_⟩
    generalize hextra : callExtraGas Spec.F kind state' a.operands access callee = extra
    let here : Frame := { read with substate := sub, state := state' }
    have hs' : state'.ReadsAs evm.state := hs.trans hread
    have hrun : callStep kind evm = keepReads read .next (keepReads here .next
        (payCall kind a.operands growth.cost extra 0 here >>= fun r =>
          finishCall kind a.operands callee r.1 0 growth.expandBy r.2)) := by
      rw [hstep, hx, ← hextra]
      rfl
    rw [payCall_cases (evm := here) (call := a.operands) rfl asked] at hrun
    intro price left
    replace hrun : callStep kind evm = keepReads read .next (keepReads here .next
        ((if evm.gas < price then .error .outOfGas else
          .ok (left - left / 64, { here with gas := left / 64 })) >>= fun r =>
            finishCall kind a.operands callee r.1 0 growth.expandBy r.2)) := hrun
    by_cases less : evm.gas < price
    · rw [ite_eq_left less] at hrun
      exact .inl ⟨less, _, hrun, rfl, rfl, hs'⟩
    · right
      refine ⟨Nat.le_of_not_lt less, ⟨rest, Nat.le_of_succ_le (CallArgs.rest_le h)⟩, sub,
        state'.recordAccountRead evm.message.currentTarget, rfl, hl, .recordAccountRead hs' _, ?_⟩
      rw [ite_eq_right less] at hrun
      simp only [bind, Except.bind] at hrun
      rw [finishCall_eq (call := a.operands) rfl] at hrun
      by_cases deep : STACK_DEPTH_LIMIT ≤ evm.message.depth
      · left
        refine ⟨deep, ?_⟩
        have deep' : STACK_DEPTH_LIMIT ≤ ({ here with gas := left / 64 } : Frame).message.depth := deep
        rw [ite_eq_left deep', skipCall_eq (CallArgs.rest_le h)] at hrun
        refine hrun.trans (congrArg (fun f => Except.ok (StepResult.next f)) ?_)
        have : left / 64 + (left - left / 64) = left := by omega
        show ({ callerOf evm a ⟨0 :: rest, CallArgs.rest_le h⟩ sub
          (state'.recordAccountRead evm.message.currentTarget) (left / 64 + (left - left / 64)) with
            pc := evm.pc + 1 } : Frame) = _
        rw [this]
      · right
        have deep' : ¬STACK_DEPTH_LIMIT ≤ ({ here with gas := left / 64 } : Frame).message.depth := deep
        rw [ite_eq_right deep'] at hrun
        exact ⟨Nat.lt_of_not_le deep, callee, resolved.of_readsAs (.recordAccountRead hs _), hrun⟩

/-! ## The gas after a call -/

/-- The frame that goes on after a call, or after a call that the depth limit refused. -/
theorem Fix.called {price size' : Nat} {paid : SFrame} {c' : Cfg} (h : Fix p M log0 s c evm)
    (bill : Bill p s paid evm.memory.size size' price) (enough : price ≤ evm.gas)
    (same : Same evm after) (size : after.memory.size = size') (before : s'.before = s.before + paid.since)
    (since : s'.since = 0) (top : s'.top = paid.top) (pc : after.pc = s'.pc)
    (world : c'.w.Is M.currentTarget after.state) (logs : after.substate.logs = log0 ++ c'.logs)
    (gas : (STACK_DEPTH_LIMIT ≤ M.depth ∧ c'.done = c.done ∧ after.gas = evm.gas - price) ∨
      (M.depth < STACK_DEPTH_LIMIT ∧ ∃ oc : OutCall, c'.done = c.done ++ [oc] ∧
        (evm.gas - price) / 64 ≤ after.gas ∧
        after.gas + (oc.message.gas - oc.ended.gas) = evm.gas - price)) :
    Fix p M log0 s' c' after := by
  have h1 := h.spent
  have h3 := bill.booked
  have h4 := bill.paid
  have h5 := h.fits
  refine ⟨same.running.trans h.running, same.error.trans h.error, same.output.trans h.output,
    same.message.trans h.message, same.code.trans h.code, same.jumps.trans h.jumps, pc, world, logs,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [size]
    rcases gas with ⟨-, -, gas⟩ | ⟨-, oc, -, -, gas⟩ <;> omega
  · rw [size, before, since]
    rcases gas with ⟨-, calls, gas⟩ | ⟨-, oc, calls, -, gas⟩
    · rw [calls]; omega
    · rw [calls, uses_append]; omega
  · rw [size, before, since]
    rcases gas with ⟨deep, calls, gas⟩ | ⟨-, oc, calls, least, gas⟩
    · intro hne
      rw [calls] at hne
      exact absurd (h.depth hne) (Nat.not_lt_of_le deep)
    · intro _
      rw [calls, List.dropLast_concat]
      omega
  · rw [size, top]; exact bill.top
  · rcases gas with ⟨-, calls, -⟩ | ⟨shallow, -⟩
    · rw [calls]; exact h.depth
    · exact fun _ => shallow

/-! ## The variables after a call -/

theorem Agree.of_call {x : U256} {y : ByteArray} (h : Agree L M s' ((e₀.setW s.nw x).setB s.nb y) e)
    (nw : s'.nw = s.nw + 1) (nb : s'.nb = s.nb + 1) :
    Agree L M s e₀ e ∧ e.w s.nw = x ∧ e.b s.nb = y := by
  refine ⟨h.weaken (by omega) (by omega) (fun i hi => ite_eq_right (by omega))
    (fun k hk => ite_eq_right (by omega)), ?_, ?_⟩
  · exact (h.w s.nw (by omega)).trans (ite_eq_left rfl)
  · exact (h.b s.nb (by omega)).trans (ite_eq_left rfl)

/-- The start of the reply that a call writes to memory. -/
theorem reply_is {m : Mem} {memory out : ByteArray} {o n : W} {k : Nat} (hm : Mem.Is M e m memory)
    (hk : e.b k = out)
    (fit : (n.eval M e).toNat = 0 ∨ (o.eval M e).toNat + (n.eval M e).toNat ≤ memory.size) :
    Mem.Is M e (bif n.same (.lit 0) then m else (o, .out k n) :: m)
      (memoryWrite memory (o.eval M e).toNat (out.extract 0 (min (n.eval M e).toNat out.size))) := by
  subst hk
  have size : ((e.b k).extract 0 (min (n.eval M e).toNat (e.b k).size)).size =
      min (n.eval M e).toNat (e.b k).size := by rw [ByteArray.size_extract]; omega
  cases hn : n.same (.lit 0) with
  | true =>
    have : (n.eval M e).toNat = 0 := by rw [W.eq_of_same hn]; rfl
    rw [this] at size ⊢
    rw [Nat.zero_min] at size ⊢
    simp only [memoryWrite, size, ite_true, Bool.cond_true]
    exact hm
  | false =>
    refine hm.write (c := .out k n) size (fun j hj => ?_) ?_
    · have hj : j < min (n.eval M e).toNat (e.b k).size := hj
      rw [EthLib.Base.byteAtOrZero_extract, ite_eq_left (by omega), Nat.zero_add]
      rfl
    · show min (n.eval M e).toNat (e.b k).size = 0 ∨
        (o.eval M e).toNat + min (n.eval M e).toNat (e.b k).size ≤ memory.size
      omega

/-! ## The symbolic call -/

/-- The word is one that `GAS` pushed, so it is at least the gas that is left. -/
def SFrame.isGas (s : SFrame) : W → Bool
  | .var i => s.gasVars.contains i
  | _ => false

theorem Sat.asked (sat : Sat p M log0 s e₀ c evm) {g : W} (h : s.isGas g = true) :
    evm.gas ≤ (g.eval M e₀).toNat := by
  cases g with
  | var i => exact (sat.val e₀ (.refl sat.hold)).gasVars i (List.contains_iff_mem.mp h)
  | _ => cases h

/-- What the limits say about the reply number `k`. -/
def Limits.known (L : Limits) (k : Nat) : Facts :=
  match L.callee with
  | none => []
  | some n => [(.bin .gt (.rsize k) (.lit (min n (P - 1))), false)]

theorem Limits.known_hold (hL : L.Hold M e) {k : Nat} (short : ∀ n ∈ L.callee, (e.b k).size ≤ n) :
    (L.known k).Hold M e := by
  unfold Limits.known
  split
  · exact fun _ h => nomatch h
  · rename_i n hn
    intro f hf
    rw [List.mem_singleton.mp hf]
    have less := short n hn
    have small := Nat.lt_of_le_of_lt (hL.reply k) hL.small
    rw [← W.true_iff]
    refine ⟨fun h => absurd h ?_, fun h => nomatch h⟩
    show ¬(BitVec.ofNat 256 (min n (P - 1))).toNat < (BitVec.ofNat 256 (e.b k).size).toNat
    unfold P at *
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt small]
    omega

/-- A call with all the gas, to `dest`, with these bytes from `[a, a + n)` and the output range `[o, o + m)`. -/
def SFrame.send (p : Par) (s : SFrame) (kind : CallKind) (dest a n o m : W) (st : List W)
    (input : List Piece) : Tree :=
  s.pay p 5200 [(a, n), (o, m)] fun s' =>
    .call kind dest input s.nw s.nb (.cut { s' with
      pc := s.pc + 1, stack := .var s.nw :: st
      mem := bif m.same (.lit 0) then s.mem else (o, .out s.nb m) :: s.mem
      nw := s.nw + 1, nb := s.nb + 1, ret := some s.nb, facts := p.L.known s.nb ++ s.facts
      before := s.before + s'.since, since := 0 })

theorem bytesOf_concat (q : Piece) : ∀ ps : List Piece, bytesOf M e (ps ++ [q]) = bytesOf M e ps ++ q.bytes M e
  | [] => by
    show q.bytes M e ++ ByteArray.empty = ByteArray.empty ++ q.bytes M e
    rw [ByteArray.append_empty, ByteArray.empty_append]
  | p :: ps => by
    show p.bytes M e ++ bytesOf M e (ps ++ [q]) = (p.bytes M e ++ bytesOf M e ps) ++ _
    rw [bytesOf_concat q ps, ByteArray.append_assoc]

/-- The word speaks only of variables below `nw` and return data below `nb`. -/
def W.old (nw nb : Nat) : W → Bool
  | .lit _ => true
  | .var i => Nat.blt i nw
  | .env _ => true
  | .un _ a => a.old nw nb
  | .bin _ a b => a.old nw nb && b.old nw nb
  | .cdload a => a.old nw nb
  | .rsize k => Nat.blt k nb
  | .rload k a => Nat.blt k nb && a.old nw nb
  | .hash1 a => a.old nw nb
  | .hash2 a b => a.old nw nb && b.old nw nb

theorem W.old_eval (h : Agree L M s e₀ e) {w : W} : w.old s.nw s.nb = true → w.eval M e = w.eval M e₀ := by
  induction w with
  | lit | env => exact fun _ => rfl
  | var i => exact fun hi => h.w i (Nat.le_of_ble_eq_true hi)
  | un f a ih => exact fun ha => congrArg f.fn (ih ha)
  | bin f a b iha ihb =>
    intro hab
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
    show f.fn _ _ = f.fn _ _
    rw [iha ha, ihb hb]
  | cdload a ih => exact fun ha => congrArg (fun x : U256 => loadWord M.calldata x.toNat 32) (ih ha)
  | rsize k => exact fun hk => congrArg (fun x : ByteArray => BitVec.ofNat 256 x.size) (h.b k (Nat.le_of_ble_eq_true hk))
  | rload k a ih =>
    intro hka
    obtain ⟨hk, ha⟩ := Bool.and_eq_true_iff.mp hka
    show loadWord (e.b k) (a.eval M e).toNat 32 = loadWord (e₀.b k) (a.eval M e₀).toNat 32
    rw [h.b k (Nat.le_of_ble_eq_true hk), ih ha]
  | hash1 a ih => exact fun ha => congrArg (fun x => keccak (wordBytes x)) (ih ha)
  | hash2 a b iha ihb =>
    intro hab
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
    show keccak (wordBytes _ ++ wordBytes _) = keccak (wordBytes _ ++ wordBytes _)
    rw [iha ha, ihb hb]

/-- What the executor knows of the input `[a, a + n)`, and the range that is left. -/
def SFrame.input (p : Par) (s : SFrame) (a n : W) : List Piece × (W × W) :=
  let r := Mem.known p.L s.facts s.mem sliceFuel a n
  bif r.2.1.old s.nw s.nb && r.2.2.old s.nw s.nb then r else ([], (a, n))

theorem SFrame.input_spec (p : Par) (s : SFrame) {a n : W} {memory : ByteArray}
    (is : Mem.Is M e s.mem memory) (hL : p.L.Hold M e) (hF : s.facts.Hold M e) (hS : memory.size < 2 ^ 255)
    (hp : (n.eval M e).toNat = 0 ∨ (a.eval M e).toNat + (n.eval M e).toNat ≤ memory.size) :
    let r := s.input p a n
    (r.2.2.eval M e).toNat ≤ (n.eval M e).toNat ∧
      memoryReadBytes memory (a.eval M e).toNat (n.eval M e).toNat =
        bytesOf M e r.1 ++ bufferBytes memory (r.2.1.eval M e).toNat (r.2.2.eval M e).toNat := by
  unfold SFrame.input
  simp only
  cases Bool.and (W.old s.nw s.nb (Mem.known p.L s.facts s.mem sliceFuel a n).2.1)
      (W.old s.nw s.nb (Mem.known p.L s.facts s.mem sliceFuel a n).2.2) with
  | true =>
    have := Mem.Is.readKnown is.bytes is.within hL hF hS (fuel := sliceFuel) hp
    exact ⟨this.1, this.2.2⟩
  | false =>
    refine ⟨Nat.le_refl _, ?_⟩
    show _ = ByteArray.empty ++ bufferBytes memory (a.eval M e).toNat (n.eval M e).toNat
    rw [ByteArray.empty_append]
    rcases Nat.eq_zero_or_pos (n.eval M e).toNat with h0 | h0
    · rw [h0]
      exact (ByteArray.size_eq_zero_iff.mp (size_bufferBytes _ _ 0)).symm
    · have hp := hp.resolve_left (by omega)
      refine EthLib.Base.eq_of_byteAtOrZero ?_ fun i => ?_
      · rw [size_memoryReadBytes hp, size_bufferBytes]
      · rw [byteAtOrZero_memoryReadBytes hp, byteAtOrZero_bufferBytes]

/-- The range that is left does not depend on the variables that are not known. -/
theorem SFrame.input_fixed {p : Par} {s : SFrame} {a n : W} (h : Agree p.L M s e₀ e)
    (ha : a.eval M e = a.eval M e₀) (hn : n.eval M e = n.eval M e₀) :
    (s.input p a n).2.1.eval M e = (s.input p a n).2.1.eval M e₀ ∧
      (s.input p a n).2.2.eval M e = (s.input p a n).2.2.eval M e₀ := by
  unfold SFrame.input
  simp only
  cases hc : Bool.and (W.old s.nw s.nb (Mem.known p.L s.facts s.mem sliceFuel a n).2.1)
      (W.old s.nw s.nb (Mem.known p.L s.facts s.mem sliceFuel a n).2.2) with
  | true =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
    exact ⟨W.old_eval h h1, W.old_eval h h2⟩
  | false => exact ⟨ha, hn⟩

/-- A call with all the gas. Where the executor cannot tell its input any more, the rest gets a number like return
data. -/
def SFrame.call (p : Par) (s : SFrame) (kind : CallKind) (g dest a n o m : W) (st : List W) : Tree :=
  bif s.isGas g then
    match Mem.slice p.L s.facts s.mem sliceFuel a n with
    | some input => s.send p kind dest a n o m st input
    | none => bif p.loose && Nat.ble (2 ^ 138) p.L.reply then
        SFrame.send p { s with nb := s.nb + 1 } kind dest a n o m st
          ((s.input p a n).1 ++ [.src (.ret s.nb) (.lit 0) (s.input p a n).2.2])
      else .stuck s.pc
  else .stuck s.pc

/-- The bytes that a call reads are these pieces. -/
def Reads (p : Par) (M : Msg) (s : SFrame) (e₀ : Env) (a n o m : W) (input : List Piece) : Prop :=
  ∀ e, Agree p.L M s e₀ e → ∀ memory, Grown p M s e₀ [(a.eval M e₀, n.eval M e₀), (o.eval M e₀, m.eval M e₀)]
    memory → memoryReadBytes memory (a.eval M e₀).toNat (n.eval M e₀).toNat = bytesOf M e input

/-- The frame after a call, whose flag and reply are new variables. -/
def SFrame.called (p : Par) (s : SFrame) (a n o m : W) (st : List W) : SFrame := { s with
  pc := s.pc + 1, stack := .var s.nw :: st
  mem := bif m.same (.lit 0) then s.mem else (o, .out s.nb m) :: s.mem
  nw := s.nw + 1, nb := s.nb + 1, ret := some s.nb, facts := p.L.known s.nb ++ s.facts
  before := s.before + (s.since + 5200), since := 0
  top := topAfter p.L s.facts [(a, n), (o, m)] s.top }

/-- A call with all the gas. The frame goes on after a real call, which gets all but one part in 64 of what is left, or
after one that the limit of the depth refused. -/
theorem covers_ask (fits : p.Fits M) {kind : CallKind} (family : kind ≠ .callcode) {op : Op}
    (at_ : At p s op) (h1 : instruction (Meter := Nat) Spec.F op = none)
    (h2 : messageInstruction (Meter := Nat) Spec.F op = some (callStep kind)) {g dest a n o m : W}
    {st : List W} (hs : s.stack =
      (g :: dest :: ((if kind.sendsValue then [.lit 0] else []) ++ [a, n, o, m])) ++ st)
    (hg : s.isGas g = true) {input : List Piece} (capA : s.before ≤ p.A)
    (capB : s.since + 5200 + memoryGasCost (topAfter p.L s.facts [(a, n), (o, m)] s.top) ≤ p.B)
    (sat : Sat p M log0 s e₀ c evm) (read : Reads p M s e₀ a n o m input) (sent : Q.At M c)
    (refused : STACK_DEPTH_LIMIT ≤ M.depth → ∀ e₁ evm',
      (∀ e, Agree p.L M (s.called p a n o m st) e₁ e → Agree p.L M s e₀ e ∧ e.w s.nw = 0 ∧ e.b s.nb = .empty) →
      Sat p M log0 (s.called p a n o m st) e₁ c evm' → Covers p M bound Q c.done evm')
    (answered : ∀ (oc : OutCall) e₁ evm', (∀ e, Agree p.L M s e₀ e →
        oc.Sends M kind (toAddressMasked (dest.eval M e)) (bytesOf M e input)) →
      c.w.Is M.currentTarget oc.caller.state → RealCall p.L oc → M.depth < STACK_DEPTH_LIMIT →
      M.gas ≤ p.slack + p.A + p.B + uses c.done + (oc.caller.gas + oc.message.gas) →
      (∀ e, Agree p.L M (s.called p a n o m st) e₁ e → Agree p.L M s e₀ e ∧
        e.w s.nw = (if oc.ended.error.isNone then 1 else 0) ∧ e.b s.nb = oc.ended.output) →
      Sat p M log0 (s.called p a n o m st) e₁ (c.called kind oc M.currentTarget) evm' →
      Covers p M bound Q (c.done ++ [oc]) evm') :
    Covers p M bound Q c.done evm := by
  obtain ⟨stk, w⟩ := sat.pop hs
  let args : CallArgs := ⟨g.eval M e₀, dest.eval M e₀, a.eval M e₀, n.eval M e₀, o.eval M e₀, m.eval M e₀⟩
  let paid : SFrame := { s with
    since := s.since + 5200, top := topAfter p.L s.facts [(a, n), (o, m)] s.top }
  let s' : SFrame := s.called p a n o m st
  have hwords : evm.stack.val = args.words kind ++ st.map (W.eval M e₀) := by
    rw [stk]
    cases kind <;> rfl
  have hstep : step Spec.F evm = callStep kind evm := by
    have code : p.pr.Is evm.code := sat.fix.code ▸ fits.code
    have hlt : evm.pc < evm.code.size := by rw [code.size, sat.fix.pc]; exact at_.inside
    refine step_of_messageInstruction hlt ?_ h1 h2
    rw [code.getElem (sat.fix.pc ▸ at_.inside), sat.fix.pc]
    exact at_.decoded
  have bill : ∀ {extra}, extra ≤ 5200 → Bill p s paid evm.memory.size (grow evm.memory args.ranges).size
      (extra + growCost evm.memory args.ranges) := fun hc =>
    sat.bill (s' := paid) [(a, n), (o, m)] (ranges := args.ranges) rfl hc capA capB rfl rfl rfl
  -- The operands do not depend on the variables that are not known.
  have fixed : ∀ e, Agree p.L M s e₀ e → dest.eval M e = dest.eval M e₀ ∧ a.eval M e = a.eval M e₀ ∧
      n.eval M e = n.eval M e₀ ∧ o.eval M e = o.eval M e₀ ∧ m.eval M e = m.eval M e₀ ∧
      st.map (W.eval M e) = st.map (W.eval M e₀) := fun e he => by
    obtain ⟨q1, q2⟩ := w e he
    revert q1
    cases kind <;>
      simp only [CallKind.sendsValue, ite_true, ite_false, Bool.false_eq_true, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.cons.injEq, and_true] <;>
      exact fun q1 => by simp only [q1, q2, and_self]
  rcases callStep_cases hwords (sat.asked hg) with ⟨x, hx⟩ | ⟨extra, hextra, h⟩
  · exact Covers.abort sat.fix.running (hstep.trans hx) rfl (sent _ sat.fix.world)
  rcases h with ⟨less, halted, hh, h3, h4, h5⟩ | ⟨enough, stack', sub, state', hst, hl, hr, h⟩
  · exact Covers.next sat.fix.running (hstep.trans hh) (.inl h5) (sent _ sat.fix.world)
      (Covers.stopped h3 (sent _ (sat.fix.world.of_readsAs h5)) (.inl (.inl ⟨h4, sat.fix.short (bill hextra) less⟩)))
  have grown := sat.grown fits enough
  have fitO : ∀ e, Agree p.L M s e₀ e → (m.eval M e).toNat = 0 ∨
      (o.eval M e).toNat + (m.eval M e).toNat ≤ (grow evm.memory args.ranges).size := fun e he => by
    obtain ⟨-, -, -, h3, h4, -⟩ := fixed e he
    rw [h3, h4]
    exact grown.fits (o.eval M e₀, m.eval M e₀) (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
  -- The frame after the call, from its fields.
  have back : ∀ {flag : U256} {out : ByteArray} {after : Frame} {c' : Cfg}, out.size ≤ p.L.reply →
      (∀ n ∈ p.L.callee, out.size ≤ n) → Fix p M log0 s' c' after → after.stack.val = flag :: st.map (W.eval M e₀) →
      after.memory = memoryWrite (grow evm.memory args.ranges) (o.eval M e₀).toNat
        (out.extract 0 (min (m.eval M e₀).toNat out.size)) →
      after.returnData = out → after.gas ≤ evm.gas →
      Sat p M log0 s' ((e₀.setW s.nw flag).setB s.nb out) c' after := by
    intro flag out after c' hout short fix hstack hmem hret hgas
    refine ⟨fix, (sat.hold.setW ..).setB _ hout, fun e he => ?_⟩
    obtain ⟨he, hx, hy⟩ := he.of_call (s := s) rfl rfl
    obtain ⟨-, -, -, h3, h4, h5⟩ := fixed e he
    have v := sat.val e he
    refine ⟨?_, ?_, hret.trans hy.symm, fun f hf => (List.mem_append.mp hf).elim
      (Limits.known_hold he.hold (by rw [hy]; exact short) f) (v.facts f), fun i hi => Nat.le_trans hgas (v.gasVars i hi)⟩
    · show after.stack.val = e.w s.nw :: st.map _
      rw [hstack, hx, h5]
    · have := reply_is (o := o) (n := m) (k := s.nb) (grown.is e he) hy (fitO e he)
      rw [h3, h4, ← hmem] at this
      exact this
  have depth : evm.message.depth = M.depth := congrArg Message.depth sat.fix.message
  rcases h with ⟨deep, hh⟩ | ⟨shallow, callee, resolved, hh⟩
  · -- At the limit of the depth, no call is sent and the flag is 0.
    rw [depth] at deep
    refine Covers.next sat.fix.running (hstep.trans hh) (.inl hr) (sent _ sat.fix.world) ?_
    refine refused deep _ _ (fun e he => he.of_call (s := s) rfl rfl) (back (Nat.zero_le _) (fun _ _ => Nat.zero_le _)
      ?_ rfl ?_ rfl (Nat.sub_le ..))
    · exact sat.fix.called (paid := paid) (bill hextra) enough ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
        (congrArg (· + 1) sat.fix.pc) (sat.fix.world.of_readsAs hr) (hl.trans sat.fix.logs)
        (.inl ⟨deep, rfl, rfl⟩)
    · exact (ite_eq_left (by rw [ByteArray.size_extract]; exact Nat.min_eq_right (Nat.zero_le _))).symm
  · -- The call is sent, and the frame goes on from the frame that ends it.
    rw [depth] at shallow
    refine Covers.child sat.fix.running (hstep.trans hh) (sent _ sat.fix.world) fun child hgas real => ?_
    let left := evm.gas - (extra + growCost evm.memory args.ranges)
    let caller := callerOf evm args stack' sub state' (left / 64)
    have hstack0 : caller.stack.val = st.map (W.eval M e₀) := hst
    have room : caller.stack.val.length < STACK_LIMIT := by
      rw [hstack0]
      exact CallArgs.rest_le hwords
    obtain ⟨after, h0, hcode, hjumps, hmessage, hpc, hstack, hmem, hgasA, hrun, herr, hout, hstate, hsub,
      hret⟩ := resumeCall_eq (fork := Spec.F) (caller := caller) (child := child) (o := args.outStart)
        (osz := args.outSize) room
    refine ⟨after, h0, ?_⟩
    let oc : OutCall := ⟨caller, callMessage kind args.operands callee (left - left / 64) 0 caller, child⟩
    let flag : U256 := if child.error.isNone then 1 else 0
    let c' : Cfg := c.called kind oc M.currentTarget
    have hgas : child.gas ≤ left - left / 64 := hgas
    have world : c.w.Is M.currentTarget caller.state := sat.fix.world.of_readsAs hr
    have sends : ∀ e, Agree p.L M s e₀ e →
        oc.Sends M kind (toAddressMasked (dest.eval M e)) (bytesOf M e input) := by
      intro e he
      obtain ⟨q1, q2, q3, -⟩ := fixed e he
      obtain ⟨own, code, res⟩ := resolved
      have share : left / 64 = (left / 64 + (left - left / 64)) / 64 := by omega
      have key := OutCall.sends_callMessage (kind := kind) family (call := args.operands) (callee := callee)
        (gas := left - left / 64) (reservoir := 0) (caller := caller) (ended := child) rfl share code res
      rw [← read e he _ grown, q1]
      have : caller.message = M := sat.fix.message
      rw [this] at key
      exact key
    have size : after.memory.size = (grow evm.memory args.ranges).size := by
      have fit := fitO e₀ (.refl sat.hold)
      have hs : (child.output.extract 0 (min args.outSize.toNat child.output.size)).size =
        min (m.eval M e₀).toNat child.output.size := by
          rw [ByteArray.size_extract]
          show min (min (m.eval M e₀).toNat _) _ - 0 = _
          omega
      rw [hmem]
      refine size_memoryWrite_of_fit fun hne => ?_
      rw [hs] at hne ⊢
      show (o.eval M e₀).toNat + _ ≤ (grow evm.memory args.ranges).size
      omega
    have sat' : Sat p M log0 s' ((e₀.setW s.nw flag).setB s.nb child.output) c' after := by
      refine back real.small real.short ?_ (hstack.trans (congrArg _ hstack0)) hmem hret ?_
      · refine sat.fix.called (paid := paid) (bill hextra) enough ⟨hrun, herr, hout, hmessage, hcode, hjumps⟩
          size rfl rfl rfl (hpc.trans (congrArg (· + 1) sat.fix.pc)) ?_ ?_ (.inr ⟨shallow, oc, rfl, ?_, ?_⟩)
        · rw [hstate, state_incorporateChild]
          show (worldAfter kind c.w oc M.currentTarget).Is M.currentTarget child.state
          cases kind with
          | staticcall => exact world.of_readsAs (real.static M _ _ (sends e₀ (.refl sat.hold))).1
          | _ => exact World.of_is ..
        · rw [hsub, logs_incorporateChild]
          show sub.logs ++ passedLogs child = log0 ++ logsAfter kind c.logs oc
          rw [hl, sat.fix.logs, Array.append_assoc]
          refine congrArg (log0 ++ ·) ?_
          have none : kind = .staticcall → passedLogs child = #[] := fun hk => by
            have := (real.static M _ _ (hk ▸ sends e₀ (.refl sat.hold))).2
            unfold passedLogs
            cases he : child.error with
            | some _ => rfl
            | none => exact this (by show child.error.isNone = true; rw [he]; rfl)
          have some : passedLogs child = (if child.error.isNone then child.substate.logs else #[]) := by
            unfold passedLogs
            cases child.error <;> rfl
          cases kind with
          | staticcall =>
            rw [none rfl]
            exact Array.append_empty
          | _ => rw [some]; rfl
        · rw [hgasA]
          exact Nat.le_add_right ..
        · rw [hgasA]
          show left / 64 + child.gas + (left - left / 64 - child.gas) = left
          omega
      · rw [hgasA]
        show left / 64 + child.gas ≤ evm.gas
        omega
    refine answered oc _ after sends world real shallow ?_ (fun e he => he.of_call (s := s) rfl rfl) sat'
    have spent := sat.fix.spent
    have booked : extra + growCost evm.memory args.ranges + memoryGasCost evm.memory.size + s.since ≤
      memoryGasCost (grow evm.memory args.ranges).size + (s.since + 5200) := (bill hextra).booked
    have grownCost : memoryGasCost (grow evm.memory args.ranges).size ≤
      memoryGasCost (topAfter p.L s.facts [(a, n), (o, m)] s.top) := memoryGasCost_mono (bill hextra).top
    show M.gas ≤ p.slack + p.A + p.B + uses c.done + (left / 64 + (left - left / 64))
    omega

theorem covers_send (fits : p.Fits M) {kind : CallKind} (family : kind ≠ .callcode) {op : Op}
    (at_ : At p s op) (h1 : instruction (Meter := Nat) Spec.F op = none)
    (h2 : messageInstruction (Meter := Nat) Spec.F op = some (callStep kind)) {g dest a n o m : W}
    {st : List W} (hs : s.stack =
      (g :: dest :: ((if kind.sendsValue then [.lit 0] else []) ++ [a, n, o, m])) ++ st)
    (hg : s.isGas g = true) {input : List Piece} (K : SFrame → Env → Cfg → Prop) (e₀ : Env) (c : Cfg)
    (evm : Frame) (sat : Sat p M log0 s e₀ c evm) (read : Reads p M s e₀ a n o m input) (sent : Q.At M c)
    (cont : ∀ s' e₁ c' evm', Sat p M log0 s' e₁ c' evm' → Q.At M c' →
      (∀ e, Agree p.L M s' e₁ e → K s' e c') → Covers p M bound Q c'.done evm')
    (tree : ∀ e, Agree p.L M s e₀ e →
      (s.send p kind dest a n o m st input).holds (fun s' c' => K s' e c') Q M log0 e c) :
    Covers p M bound Q c.done evm := by
  revert K e₀ c evm
  suffices h : s.before ≤ p.A → s.since + 5200 + memoryGasCost (topAfter p.L s.facts [(a, n), (o, m)] s.top) ≤ p.B →
      ∀ (K : SFrame → Env → Cfg → Prop) (e₀ : Env) (c : Cfg) (evm : Frame), Sat p M log0 s e₀ c evm →
      Reads p M s e₀ a n o m input → Q.At M c →
      (∀ s' e₁ c' evm', Sat p M log0 s' e₁ c' evm' → Q.At M c' →
        (∀ e, Agree p.L M s' e₁ e → K s' e c') → Covers p M bound Q c'.done evm') →
      (∀ e, Agree p.L M s e₀ e → (Tree.call kind dest input s.nw s.nb (.cut { s with
        since := 0, top := topAfter p.L s.facts [(a, n), (o, m)] s.top
        pc := s.pc + 1, stack := .var s.nw :: st
        mem := bif m.same (.lit 0) then s.mem else (o, .out s.nb m) :: s.mem
        nw := s.nw + 1, nb := s.nb + 1, ret := some s.nb, facts := p.L.known s.nb ++ s.facts
        before := s.before + (s.since + 5200) })).holds (fun s' c' => K s' e c') Q M log0 e c) →
      Covers p M bound Q c.done evm by
    intro K e₀ c evm sat read sent cont tree
    unfold SFrame.send SFrame.pay at tree
    cases hc : (Nat.ble s.before p.A &&
        Nat.ble (s.since + 5200 + memoryGasCost (topAfter p.L s.facts [(a, n), (o, m)] s.top)) p.B) with
    | false => rw [hc] at tree; exact (tree e₀ (.refl sat.hold)).elim
    | true =>
      rw [hc] at tree
      rw [Bool.and_eq_true] at hc
      exact h (Nat.le_of_ble_eq_true hc.1) (Nat.le_of_ble_eq_true hc.2) K e₀ c evm sat read sent cont tree
  intro capA capB K e₀ c evm sat read sent cont tree
  refine covers_ask fits family at_ h1 h2 hs hg capA capB sat read sent (fun deep e₁ evm' known sat' => ?_)
    fun oc e₁ evm' sends world real shallow _ known sat' => ?_
  · refine cont _ e₁ c evm' sat' sent fun e he => ?_
    obtain ⟨he, hx, hy⟩ := known e he
    exact (tree e he).2 deep hx hy
  · have rest : ∀ e, Agree p.L M (s.called p a n o m st) e₁ e →
        Q.At M (c.called kind oc M.currentTarget) ∧
          K (s.called p a n o m st) e (c.called kind oc M.currentTarget) := fun e he => by
      obtain ⟨he, hx, hy⟩ := known e he
      have after := (tree e he).1 oc (sends e he) world
        ⟨fun static => world.of_readsAs (real.static M _ _ (static ▸ sends e he)).1, real.natural, shallow⟩ hx hy
      refine ⟨fun s hs => after.1 s ?_, after.2⟩
      cases kind with
      | staticcall => exact (world.of_readsAs (real.static M _ _ (sends e he)).1).both hs
      | _ => exact hs
    exact cont _ _ _ evm' sat' (rest _ (.refl sat'.hold)).1 fun e he => (rest e he).2

theorem sound_call (fits : p.Fits M) {kind : CallKind} (family : kind ≠ .callcode) {op : Op}
    (at_ : At p s op) (h1 : instruction (Meter := Nat) Spec.F op = none)
    (h2 : messageInstruction (Meter := Nat) Spec.F op = some (callStep kind)) {g dest a n o m : W}
    {st : List W} (hs : s.stack =
      (g :: dest :: ((if kind.sendsValue then [.lit 0] else []) ++ [a, n, o, m])) ++ st) :
    Sound p M log0 bound Q s (s.call p kind g dest a n o m st) := by
  unfold SFrame.call
  cases hg : s.isGas g with
  | false => exact sound_stuck _
  | true =>
  rw [Bool.cond_true]
  -- The operands do not depend on the variables that are not known.
  have fixed : ∀ {e₀ : Env} {c : Cfg} {evm : Frame}, Sat p M log0 s e₀ c evm → ∀ e, Agree p.L M s e₀ e →
      a.eval M e = a.eval M e₀ ∧ n.eval M e = n.eval M e₀ := fun sat e he => by
    obtain ⟨q1, q2⟩ := (sat.pop hs).2 e he
    revert q1
    cases kind <;>
      simp only [CallKind.sendsValue, ite_true, ite_false, Bool.false_eq_true, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.cons.injEq, and_true] <;>
      exact fun q1 => by simp only [q1, and_self]
  cases hps : Mem.slice p.L s.facts s.mem sliceFuel a n with
  | some input =>
    intro K e₀ c evm sat sent cont tree
    refine covers_send fits family at_ h1 h2 hs hg K e₀ c evm sat (fun e he memory grown => ?_) sent cont tree
    obtain ⟨q2, q3⟩ := fixed sat e he
    have bytes := (grown.is e he).read he.hold (sat.val e he).facts grown.small (by
      rw [q2, q3]
      exact grown.fits (a.eval M e₀, n.eval M e₀) List.mem_cons_self) hps
    rw [q2, q3] at bytes
    exact bytes
  | none =>
    cases hl : (p.loose && Nat.ble (2 ^ 138) p.L.reply) with
    | false => exact sound_stuck _
    | true =>
      rw [Bool.and_eq_true] at hl
      intro K e₀ c evm sat sent cont tree
      have wide := Nat.le_of_ble_eq_true hl.2
      let r := s.input p a n
      -- Bytes beyond the limit are never paid for.
      let bytes := if (r.2.2.eval M e₀).toNat ≤ p.L.reply then
        bufferBytes evm.memory (r.2.1.eval M e₀).toNat (r.2.2.eval M e₀).toNat else .empty
      have hb : bytes.size ≤ p.L.reply := by
        show (if _ then _ else ByteArray.empty).size ≤ _
        split
        · rwa [size_bufferBytes]
        · exact Nat.zero_le _
      have known : ∀ e, Agree p.L M { s with nb := s.nb + 1 } (e₀.setB s.nb bytes) e →
          Agree p.L M s e₀ e ∧ e.b s.nb = bytes := fun e he =>
        ⟨he.weaken (Nat.le_refl _) (Nat.le_succ _) (fun _ _ => rfl) (fun k hk => ite_eq_right (by omega)),
          (he.b s.nb (Nat.lt_succ_self _)).trans (ite_eq_left rfl)⟩
      have sat' : Sat p M log0 { s with nb := s.nb + 1 } (e₀.setB s.nb bytes) c evm :=
        ⟨⟨sat.fix.running, sat.fix.error, sat.fix.output, sat.fix.message, sat.fix.code, sat.fix.jumps,
          sat.fix.pc, sat.fix.world, sat.fix.logs, sat.fix.fits, sat.fix.spent, sat.fix.spentLast, sat.fix.top,
          sat.fix.depth⟩, sat.hold.setB _ hb, fun e he =>
          have v := sat.val e (known e he).1
          ⟨v.stack, v.mem, v.ret, v.facts, v.gasVars⟩⟩
      have same := fixed sat _ (known _ (.refl sat'.hold)).1
      refine covers_send (s := { s with nb := s.nb + 1 }) fits family ⟨at_.inside, at_.decoded⟩ h1 h2 hs hg K _ c
        evm sat' (fun e he memory grown => ?_) sent cont fun e he => tree e (known e he).1
      have he' := he
      obtain ⟨he, hx⟩ := known e he
      rw [same.1, same.2] at grown ⊢
      obtain ⟨q2, q3⟩ := fixed sat e he
      obtain ⟨r1, r2⟩ := SFrame.input_fixed he q2 q3
      have fit := grown.fits (a.eval M e₀, n.eval M e₀) List.mem_cons_self
      obtain ⟨less, eq⟩ := SFrame.input_spec p s (a := a) (n := n) (grown.is e he') he.hold (sat.val e he).facts
        grown.small (by rw [q2, q3]; exact fit)
      rw [q2, q3] at eq
      rw [q3] at less
      have short : (r.2.2.eval M e₀).toNat ≤ p.L.reply := by
        have := grown.size
        simp only at fit
        have less : (r.2.2.eval M e).toNat ≤ (n.eval M e₀).toNat := less
        rw [show r.2.2.eval M e = r.2.2.eval M e₀ from r2] at less
        omega
      rw [eq, bytesOf_concat]
      refine congrArg (bytesOf M e r.1 ++ ·) ?_
      show bufferBytes memory (r.2.1.eval M e).toNat (r.2.2.eval M e).toNat = bufferBytes (e.b s.nb) 0 (r.2.2.eval M e).toNat
      have hbytes : bytes = bufferBytes evm.memory (r.2.1.eval M e₀).toNat (r.2.2.eval M e₀).toNat := ite_eq_left short
      rw [hx, hbytes, show r.2.1.eval M e = r.2.1.eval M e₀ from r1, show r.2.2.eval M e = r.2.2.eval M e₀ from r2]
      have is := grown.is (e₀.setB s.nb bytes) (.refl sat'.hold)
      have is' := (sat'.val _ (.refl sat'.hold)).mem
      refine EthLib.Base.eq_of_byteAtOrZero ?_ fun i => ?_
      · rw [size_bufferBytes, size_bufferBytes]
      · rw [byteAtOrZero_bufferBytes, byteAtOrZero_bufferBytes, byteAtOrZero_bufferBytes, Nat.zero_add]
        split
        · rw [is.bytes, is'.bytes]
        · rfl

end AaveV3EthereumVerify.Proofs.Sym
