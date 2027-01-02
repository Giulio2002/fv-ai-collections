import AaveV3EthereumVerify.Proofs.Sym.Step
import EthLib.Execution.Proofs.Evm.Instructions.Storage
import EthLib.Execution.Proofs.Evm.Instructions.TransientStorage
import EthLib.Execution.Proofs.Evm.Instructions.AccountData

/-!
# Symbolic opcodes of the state (`AaveV3EthereumVerify.Proofs.Sym.StateOps`)

SLOAD, TLOAD, EXTCODESIZE, EXTCODEHASH, SSTORE and TSTORE.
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

/-! ## Reads -/

theorem _root_.AaveV3EthereumVerify.Spec.World.Is.getAccount {w : World} {a : Address}
    {state : TransactionState} (h : w.Is a state) (o : Address) : state.getAccount o = w.base.getAccount o := by
  unfold TransactionState.getAccount
  rw [h.accounts o]

theorem _root_.AaveV3EthereumVerify.Spec.World.Is.getAccountCode {w : World} {a : Address}
    {state : TransactionState} (h : w.Is a state) (o : Address) :
    state.getAccountCode o = w.base.getAccountCode o := by
  unfold TransactionState.getAccountCode
  rw [h.getAccount o, h.codes]

/-- Pays, and pushes a word that the state holds. -/
def SFrame.read (p : Par) (s : SFrame) (cost : Nat) (r : Read) (st : List W) : Tree :=
  s.pay p cost [] fun s' => .read r s.nw
    (.cut { s' with pc := s.pc + 1, stack := .var s.nw :: st, nw := s.nw + 1 })

/-- An opcode that only pays, reads a word of the state in place of its operand, and records the read. -/
theorem sound_read (fits : p.Fits M) {op : Op} (at_ : At p s op) {C : Nat} {r : Read} {st : List W}
    (h : ∀ e₀ c evm, Sat p M log0 s e₀ c evm → ∃ run, instruction Spec.F op = some run ∧
      ((∃ price x, price ≤ C ∧ (StepResult.next <$> run evm : Except EvmError _) =
          if evm.gas < price then .error .outOfGas else .error (.state x)) ∨
        ∃ price state' substate' stack', price ≤ C ∧ state'.ReadsAs evm.state ∧
          substate'.logs = evm.substate.logs ∧
          stack'.val = r.value M e₀ c.w :: st.map (W.eval M e₀) ∧
          (StepResult.next <$> run evm : Except EvmError _) =
            if evm.gas < price then .error .outOfGas else .ok (.next { evm with
              gas := evm.gas - price, state := state', substate := substate', stack := stack'
              pc := evm.pc + 1 }))) (hop : ∀ e₀ c evm, Sat p M log0 s e₀ c evm → ∀ e, Agree p.L M s e₀ e →
        r.value M e c.w = r.value M e₀ c.w ∧ st.map (W.eval M e) = st.map (W.eval M e₀)) :
    Sound p M log0 bound Q s (s.read p C r st) := by
  refine sound_pay fun capA capB => ?_
  intro K e₀ c evm sat sent cont tree
  obtain ⟨run, hrun, h⟩ := h e₀ c evm sat
  have hstep := sat.step_eq fits at_ hrun
  let s' : SFrame := { s with
    since := s.since + C, top := topAfter p.L s.facts [] s.top
    pc := s.pc + 1, stack := .var s.nw :: st, nw := s.nw + 1 }
  rcases h with ⟨price, x, hp, h⟩ | ⟨price, state', substate', stack', hp, hs, hl, hst, h⟩
  · rw [h] at hstep
    have v := sat.val e₀ (.refl sat.hold)
    exact sat.charge sent hstep (Bill.of_ranges (s' := s') (ranges := []) sat.hold v.facts v.mem.words
      sat.fix.top capA capB hp rfl rfl rfl rfl) fun _ h => Covers.abort sat.fix.running h rfl (sent _ sat.fix.world)
  · rw [h] at hstep
    have known : ∀ e, Agree p.L M s' (e₀.setW s.nw (r.value M e₀ c.w)) e →
        Agree p.L M s e₀ e ∧ e.w s.nw = r.value M e₀ c.w := fun e he => he.of_setW rfl rfl
    refine sat.plainAt (s' := s') (e₁ := e₀.setW s.nw (r.value M e₀ c.w)) sent
      (fun evm' sat' => cont s' _ c evm' sat' sent fun e he => ?_)
      (fun e he => (known e he).1) (sat.hold.setW ..) hstep hp capA capB
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl hs hl (congrArg (· + 1) sat.fix.pc)
      rfl rfl rfl rfl rfl (fun e he => ?_) (fun _ _ h => h) (fun _ _ _ h => .inl h)
    · obtain ⟨he, hx⟩ := known e he
      exact tree e he (hx.trans (hop e₀ c evm sat e he).1.symm)
    · obtain ⟨he, hx⟩ := known e he
      show stack'.val = e.w s.nw :: st.map _
      rw [hst, hx, (hop e₀ c evm sat e he).2]

/-- The substate, with a slot in the accessed keys. -/
def withKey (sub : Substate) (a : Address) (k : EthLib.Base.Bytes32) : Substate := { sub with
  accessedStorageKeys := sub.accessedStorageKeys.insert a ((sub.accessedStorageKeys.getD a ∅).insert k) }

/-- The substate, with an address in the accessed addresses. -/
def withAddress (sub : Substate) (a : Address) : Substate := { sub with
  accessedAddresses := sub.accessedAddresses.insert a }

theorem accessStorageKey_eq (evm : Frame) (a : Address) (k : EthLib.Base.Bytes32) :
    accessStorageKey evm a k = (AccessKind.of k (evm.substate.accessedStorageKeys.getD a ∅),
      { evm with substate := withKey evm.substate a k }) := by
  unfold accessStorageKey
  rw [ite_eq_left (by decide)]
  rfl

theorem accessAddress_eq (evm : Frame) (a : Address) : accessAddress evm a =
    (AccessKind.of a evm.substate.accessedAddresses,
      { evm with substate := withAddress evm.substate a }) := by
  unfold accessAddress
  rw [ite_eq_left (by decide)]
  rfl

theorem sloadCost_le (k : AccessKind) : sloadCost Spec.F k ≤ 2100 := by cases k <;> decide
theorem extcodehashCost_le (k : AccessKind) : extcodehashCost Spec.F k ≤ 2600 := by cases k <;> decide
theorem externalBaseCost_le (k : AccessKind) : externalBaseCost Spec.F k ≤ 2600 := by cases k <;> decide

/-- The words of the operand and of the rest of the stack, for a read of one operand. -/
theorem Sat.operand {a : W} {st : List W} (sat : Sat p M log0 s e₀ c evm) (hs : s.stack = a :: st)
    (he : Agree p.L M s e₀ e) : a.eval M e = a.eval M e₀ ∧ st.map (W.eval M e) = st.map (W.eval M e₀) := by
  obtain ⟨-, w⟩ := sat.pop (as := [a]) hs
  obtain ⟨h1, h2⟩ := w e he
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
  exact ⟨h1, h2⟩

theorem sound_sload (fits : p.Fits M) {k : W} {st : List W} (hs : s.stack = k :: st) (at_ : At p s .sload) :
    Sound p M log0 bound Q s (s.read p 2100 (.sload k) st) := by
  refine sound_read fits at_ (fun e₀ c evm sat => ?_) fun e₀ c evm sat e he => ?_
  · obtain ⟨stk, -⟩ := sat.pop (as := [k]) hs
    refine ⟨sloadStep, rfl, .inr ⟨_, _,
      withKey evm.substate evm.message.currentTarget (EthLib.Base.U256.toBeBytes (k.eval M e₀)),
      ⟨evm.state.getStorage evm.message.currentTarget (EthLib.Base.U256.toBeBytes (k.eval M e₀)) :: st.map (W.eval M e₀),
      length_cons_le (dropped := [k.eval M e₀]) stk (by simp)⟩, sloadCost_le _,
      .recordStorageRead (.refl _) evm.message.currentTarget (EthLib.Base.U256.toBeBytes (k.eval M e₀)),
      rfl, ?_, by rw [sloadStep_cons stk, accessStorageKey_eq, charge_next]; rfl⟩⟩
    show evm.state.getStorage evm.message.currentTarget _ :: _ = c.w.storage (k.eval M e₀) :: _
    rw [← sat.fix.world.storage, sat.fix.message]
    rfl
  · obtain ⟨h1, h2⟩ := sat.operand hs he
    exact ⟨by simp only [Read.value, h1], h2⟩

theorem sound_tload (fits : p.Fits M) {k : W} {st : List W} (hs : s.stack = k :: st) (at_ : At p s .tload) :
    Sound p M log0 bound Q s (s.read p 100 (.tload k) st) := by
  refine sound_read fits at_ (fun e₀ c evm sat => ?_) fun e₀ c evm sat e he => ?_
  · obtain ⟨stk, -⟩ := sat.pop (as := [k]) hs
    refine ⟨tloadStep, rfl, .inr ⟨100, evm.state, evm.substate, ⟨evm.state.getTransientStorage
      evm.message.currentTarget (EthLib.Base.U256.toBeBytes (k.eval M e₀)) :: st.map (W.eval M e₀),
      length_cons_le (dropped := [k.eval M e₀]) stk (by simp)⟩, Nat.le_refl _, .refl _, rfl, ?_,
      by rw [tloadStep_cons stk, charge_next]; rfl⟩⟩
    show evm.state.getTransientStorage evm.message.currentTarget _ :: _ = c.w.transient (k.eval M e₀) :: _
    rw [← sat.fix.world.transient, sat.fix.message]
    rfl
  · obtain ⟨h1, h2⟩ := sat.operand hs he
    exact ⟨by simp only [Read.value, h1], h2⟩

theorem sound_codehash (fits : p.Fits M) {a : W} {st : List W} (hs : s.stack = a :: st)
    (at_ : At p s .extcodehash) : Sound p M log0 bound Q s (s.read p 2600 (.codehash a) st) := by
  refine sound_read fits at_ (fun e₀ c evm sat => ?_) fun e₀ c evm sat e he => ?_
  · obtain ⟨stk, -⟩ := sat.pop (as := [a]) hs
    refine ⟨extcodehashStep, rfl, .inr ⟨_, _, withAddress evm.substate (toAddressMasked (a.eval M e₀)),
      ⟨codeHashWord (evm.state.getAccount (toAddressMasked (a.eval M e₀))) :: st.map (W.eval M e₀),
      length_cons_le (dropped := [a.eval M e₀]) stk (by simp)⟩, extcodehashCost_le _,
      .recordAccountRead (.refl _) (toAddressMasked (a.eval M e₀)),
      rfl, ?_, by rw [extcodehashStep_cons stk, accessAddress_eq, charge_next]; rfl⟩⟩
    show codeHashWord (evm.state.getAccount _) :: _ = codeHashWord (c.w.base.getAccount _) :: _
    rw [← sat.fix.world.getAccount]
  · obtain ⟨h1, h2⟩ := sat.operand hs he
    exact ⟨by simp only [Read.value, h1], h2⟩

theorem sound_codesize (fits : p.Fits M) {a : W} {st : List W} (hs : s.stack = a :: st)
    (at_ : At p s .extcodesize) : Sound p M log0 bound Q s (s.read p 2600 (.codesize a) st) := by
  refine sound_read fits at_ (fun e₀ c evm sat => ?_) fun e₀ c evm sat e he => ?_
  · obtain ⟨stk, -⟩ := sat.pop (as := [a]) hs
    refine ⟨extcodesizeStep, rfl, ?_⟩
    have world := sat.fix.world.getAccountCode (toAddressMasked (a.eval M e₀))
    cases found : evm.state.getAccountCode (toAddressMasked (a.eval M e₀)) with
    | ok code =>
      refine .inr ⟨_, _, withAddress evm.substate (toAddressMasked (a.eval M e₀)),
        ⟨BitVec.ofNat 256 code.size :: st.map (W.eval M e₀),
        length_cons_le (dropped := [a.eval M e₀]) stk (by simp)⟩, externalBaseCost_le _,
        .recordAccountRead (.refl _) (toAddressMasked (a.eval M e₀)), rfl, ?_, by
          rw [extcodesizeStep_of_getAccountCode stk (code := code) (by rw [found]; rfl), accessAddress_eq,
            charge_next]
          rfl⟩
      show BitVec.ofNat 256 code.size :: _ = codeSizeWord c.w.base _ :: _
      rw [codeSizeWord, ← world, found]
    | error x =>
      refine .inl ⟨_, x, externalBaseCost_le
        (AccessKind.of (toAddressMasked (a.eval M e₀)) evm.substate.accessedAddresses), ?_⟩
      have stk : evm.stack.val = a.eval M e₀ :: st.map (W.eval M e₀) := stk
      have full : evm.stack = ⟨a.eval M e₀ :: st.map (W.eval M e₀), stk ▸ evm.stack.property⟩ :=
        Subtype.ext stk
      have found' : (evm.state.recordAccountRead (toAddressMasked (a.eval M e₀))).getAccountCode
          (toAddressMasked (a.eval M e₀)) = .error x := found
      simp only [extcodesizeStep, popWord, full, Stack.pop, accessAddress_eq, chargeGas, recordAccountRead,
        bind, Except.bind, pure, Except.pure, GasMeter.charge]
      by_cases less : evm.gas < externalBaseCost Spec.F
          (AccessKind.of (toAddressMasked (a.eval M e₀)) evm.substate.accessedAddresses)
      · rw [ite_eq_left less, ite_eq_left less]
        rfl
      · rw [ite_eq_right less, ite_eq_right less]
        simp only [found', Except.mapError]
        rfl
  · obtain ⟨h1, h2⟩ := sat.operand hs he
    exact ⟨by simp only [Read.value, h1], h2⟩

/-! ## Writes -/

/-- What SSTORE does: it runs out of gas, or it stops at the write in a static call, or it stores the word.

A frame that fails after the check of the stipend keeps the record of its read, so the step gives a frame
that is halted already. -/
theorem sstore_cases {k v : U256} {rest : List U256} (h : evm.stack.val = k :: v :: rest) :
    (evm.gas ≤ 2300 ∧ sstoreStep evm = .error .outOfGas) ∨
    ∃ (stack' : Stack) (sub : Substate) (price : Nat), stack'.val = rest ∧ price ≤ 22100 ∧
      sub.logs = evm.substate.logs ∧
      let key := EthLib.Base.U256.toBeBytes k
      let read : Frame := { evm with
        stack := stack', substate := sub, state := evm.state.recordStorageRead evm.message.currentTarget key }
      ((evm.gas < price ∧ sstoreStep evm = .ok (exceptionalHalt read .outOfGas)) ∨
        (evm.message.isStatic = true ∧ sstoreStep evm = .ok (exceptionalHalt read .writeInStaticContext)) ∨
        (∃ x, sstoreStep evm = .error (.state x)) ∨
        (price ≤ evm.gas ∧ evm.message.isStatic = false ∧ ∃ state' refund,
          read.state.setStorage evm.message.currentTarget key v = .ok state' ∧
          sstoreStep evm = .ok { read with
            gas := evm.gas - price, state := state', pc := evm.pc + 1
            substate := { sub with refundCounter := refund } })) := by
  have full : evm.stack = ⟨k :: v :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  have h1 : ¬(Spec.F ≥ .glamsterdam) := by decide
  have h2 : Spec.F ≥ .istanbul := by decide
  by_cases hg : evm.gas ≤ 2300
  · have h4 : GasMeter.gasLeft evm.gas ≤ CALL_STIPEND := hg
    left
    refine ⟨hg, ?_⟩
    simp only [sstoreStep, popWord, full, Stack.pop, bind, Except.bind, pure, Except.pure, h1, h2, false_and,
      true_and, ite_false, h4, ite_true]
    rfl
  · have h4 : ¬GasMeter.gasLeft evm.gas ≤ CALL_STIPEND := hg
    right
    have hz : ∀ o c n, sstoreStateGas Spec.F o c n = 0 := fun o c n => by
      simp only [sstoreStateGas, sstoreCase, h1, h2, false_and, decide_false, ite_true, Bool.false_eq_true,
        ite_false]
    refine ⟨⟨rest, by
        have := evm.stack.property
        rw [h, List.length_cons, List.length_cons] at this
        omega⟩, withKey evm.substate evm.message.currentTarget (EthLib.Base.U256.toBeBytes k),
      sstoreCost Spec.F
        (evm.state.getStorageOriginal evm.message.currentTarget (EthLib.Base.U256.toBeBytes k))
        (evm.state.getStorage evm.message.currentTarget (EthLib.Base.U256.toBeBytes k)) v
        (AccessKind.of (EthLib.Base.U256.toBeBytes k)
          (evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅)),
      rfl, sstoreCost_le (by decide) (by decide) .., rfl, ?_⟩
    simp only [sstoreStep, popWord, full, Stack.pop, bind, Except.bind, pure, Except.pure, h1, h2, false_and,
      true_and, ite_false, h4, accessStorageKey_eq, hz, chargeGas, refillStateGas, chargeStateGas,
      recordStorageRead, GasMeter.refill, GasMeter.charge, GasMeter.chargeState]
    generalize sstoreCost Spec.F _ _ _ _ = price
    by_cases less : evm.gas < price
    · left
      refine ⟨less, ?_⟩
      simp only [less, ite_true, keepReads]
      rfl
    · right
      simp only [less, ite_false, Nat.not_lt_zero, Nat.sub_zero]
      by_cases static : evm.message.isStatic = true
      · left
        refine ⟨static, ?_⟩
        simp only [static, ite_true, keepReads]
        rfl
      · right
        simp only [static, ite_false, Bool.false_eq_true]
        cases hset : (evm.state.recordStorageRead evm.message.currentTarget
            (EthLib.Base.U256.toBeBytes k)).setStorage evm.message.currentTarget
              (EthLib.Base.U256.toBeBytes k) v with
        | error x => exact .inl ⟨x, rfl⟩
        | ok state' => exact .inr ⟨Nat.le_of_not_lt less, trivial, state', _, rfl, rfl⟩

def SFrame.sstore (p : Par) (s : SFrame) (k v : W) (st : List W) : Tree :=
  s.pay p 22100 [] fun s' => .sstore k v (.cut { s' with pc := s.pc + 1, stack := st })

theorem sound_sstore (fits : p.Fits M) {k v : W} {st : List W} (hs : s.stack = k :: v :: st)
    (at_ : At p s .sstore) : Sound p M log0 bound Q s (s.sstore p k v st) := by
  refine sound_pay fun capA capB => ?_
  intro K e₀ c evm sat sent cont tree
  obtain ⟨stk, w⟩ := sat.pop (as := [k, v]) hs
  have hstep := sat.step_eq fits at_ (run := sstoreStep) rfl
  let s' : SFrame := { s with
    since := s.since + 22100, top := topAfter p.L s.facts [] s.top, pc := s.pc + 1, stack := st }
  have bill : ∀ {price}, price ≤ 22100 → Bill p s s' evm.memory.size
      (sizeAfter evm.memory.size (rangesOf M e₀ [])) (price + 0) := fun hp => by
    have v := sat.val e₀ (.refl sat.hold)
    exact Bill.of_ranges (s' := s') (ranges := []) sat.hold v.facts v.mem.words sat.fix.top capA capB hp
      rfl rfl rfl rfl
  have static : evm.message.isStatic = M.isStatic := congrArg Message.isStatic sat.fix.message
  rcases sstore_cases stk with ⟨less, h⟩ | ⟨stack', sub, price, hst, hp, hl, h⟩
  · rw [h] at hstep
    exact Covers.halt sat.fix.running hstep (sent _ sat.fix.world)
      (.inl (.inl ⟨rfl, sat.fix.short (bill (Nat.le_refl _)) (by omega)⟩))
  · have hread := (TransactionState.ReadsAs.refl evm.state).recordStorageRead evm.message.currentTarget
      (EthLib.Base.U256.toBeBytes (k.eval M e₀))
    rcases h with ⟨less, h⟩ | ⟨hstatic, h⟩ | ⟨x, h⟩ | ⟨enough, hstatic, state', refund, hset, h⟩
    · rw [h] at hstep
      exact Covers.next sat.fix.running hstep (.inl hread) (sent _ sat.fix.world)
        (Covers.stopped rfl (sent _ (sat.fix.world.of_readsAs hread))
        (.inl (.inl ⟨rfl, sat.fix.short (bill hp) less⟩)))
    · rw [h] at hstep
      exact Covers.next sat.fix.running hstep (.inl hread) (sent _ sat.fix.world)
        (Covers.stopped rfl (sent _ (sat.fix.world.of_readsAs hread))
        (.inl (.inr ⟨rfl, static ▸ hstatic, (tree e₀ (.refl sat.hold)).1 (static ▸ hstatic)⟩)))
    · rw [h] at hstep
      exact Covers.abort sat.fix.running hstep rfl (sent _ sat.fix.world)
    · rw [h] at hstep
      have hset' : (evm.state.recordStorageRead evm.message.currentTarget
          (EthLib.Base.U256.toBeBytes (k.eval M e₀))).setStorage M.currentTarget
            (EthLib.Base.U256.toBeBytes (k.eval M e₀)) (v.eval M e₀) = .ok state' := by
        rw [← hset, sat.fix.message]
      have world' := (sat.fix.world.of_readsAs hread).store hset'
      have ht : M.isStatic = false := static ▸ hstatic
      have words : ∀ e, Agree p.L M s e₀ e → k.eval M e = k.eval M e₀ ∧ v.eval M e = v.eval M e₀ ∧
          st.map (W.eval M e) = st.map (W.eval M e₀) := fun e he => by
        obtain ⟨h1, h2⟩ := w e he
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
        exact ⟨h1.1, h1.2, h2⟩
      refine Covers.next sat.fix.running hstep
        (.inr (((tree e₀ (.refl sat.hold)).2 ht).1 _ _ sat.fix.world world').1) (sent _ sat.fix.world) ?_
      refine cont s' e₀ { c with w := c.w.store (k.eval M e₀) (v.eval M e₀) } _
        ⟨sat.fix.next (bill hp) enough ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
          (congrArg (· + 1) sat.fix.pc) world' (hl.trans sat.fix.logs) rfl, sat.hold, fun e he => ?_⟩
        (fun s'' h => (((tree e₀ (.refl sat.hold)).2 ht).1 _ s'' sat.fix.world h).2)
        fun e he => ?_
      · have he : Agree p.L M s e₀ e := ⟨he.w, he.b, he.hold⟩
        have v := sat.val e he
        refine ⟨hst.trans (words e he).2.2.symm, v.mem, v.ret, v.facts, fun i hi => ?_⟩
        exact Nat.le_trans (Nat.sub_le ..) (v.gasVars i hi)
      · have he : Agree p.L M s e₀ e := ⟨he.w, he.b, he.hold⟩
        have := ((tree e he).2 ht).2
        rw [(words e he).1, (words e he).2.1] at this
        exact this

def SFrame.tstore (p : Par) (s : SFrame) (k v : W) (st : List W) : Tree :=
  s.pay p 100 [] fun s' => .tstore k v (.cut { s' with pc := s.pc + 1, stack := st })

theorem sound_tstore (fits : p.Fits M) {k v : W} {st : List W} (hs : s.stack = k :: v :: st)
    (at_ : At p s .tstore) : Sound p M log0 bound Q s (s.tstore p k v st) := by
  refine sound_pay fun capA capB => ?_
  intro K e₀ c evm sat sent cont tree
  obtain ⟨stk, w⟩ := sat.pop (as := [k, v]) hs
  have hstep := sat.step_eq fits at_ (run := tstoreStep) rfl
  let s' : SFrame := { s with
    since := s.since + 100, top := topAfter p.L s.facts [] s.top, pc := s.pc + 1, stack := st }
  have bill : Bill p s s' evm.memory.size (sizeAfter evm.memory.size (rangesOf M e₀ [])) (100 + 0) := by
    have v := sat.val e₀ (.refl sat.hold)
    exact Bill.of_ranges (s' := s') (ranges := []) sat.hold v.facts v.mem.words sat.fix.top capA capB
      (Nat.le_refl _) rfl rfl rfl rfl
  have static : evm.message.isStatic = M.isStatic := congrArg Message.isStatic sat.fix.message
  have hrun : (StepResult.next <$> tstoreStep evm : Except EvmError _) = if evm.gas < 100 + 0 then
      .error .outOfGas else if M.isStatic then .error .writeInStaticContext else .ok (.next { evm with
        stack := ⟨st.map (W.eval M e₀), by
          have := evm.stack.property
          rw [stk] at this
          simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.length_cons] at this
          omega⟩
        gas := evm.gas - 100, pc := evm.pc + 1
        state := evm.state.setTransientStorage M.currentTarget
          (EthLib.Base.U256.toBeBytes (k.eval M e₀)) (v.eval M e₀) }) := by
    rw [tstoreStep_cons stk, static, sat.fix.message]
    show (StepResult.next <$> ((GasMeter.charge evm.gas 100).bind _) : Except EvmError _) = _
    simp only [GasMeter.charge]
    split
    · rfl
    · simp only [Except.bind]
      split <;> rfl
  rw [hrun] at hstep
  refine sat.charge sent hstep bill fun enough hnext => ?_
  by_cases ht : M.isStatic = true
  · rw [ite_eq_left ht] at hnext
    exact Covers.halt sat.fix.running hnext (sent _ sat.fix.world) (.inl (.inr ⟨rfl, ht, (tree e₀ (.refl sat.hold)).1 ht⟩))
  · rw [ite_eq_right ht] at hnext
    have ht : M.isStatic = false := Bool.eq_false_iff.mpr ht
    have world' := sat.fix.world.tstore (k := k.eval M e₀) (v := v.eval M e₀)
    have words : ∀ e, Agree p.L M s e₀ e → k.eval M e = k.eval M e₀ ∧ v.eval M e = v.eval M e₀ ∧
        st.map (W.eval M e) = st.map (W.eval M e₀) := fun e he => by
      obtain ⟨h1, h2⟩ := w e he
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
      exact ⟨h1.1, h1.2, h2⟩
    refine Covers.next sat.fix.running hnext
      (.inr (((tree e₀ (.refl sat.hold)).2 ht).1 _ _ sat.fix.world world').1) (sent _ sat.fix.world) ?_
    refine cont s' e₀ { c with w := c.w.tstore (k.eval M e₀) (v.eval M e₀) } _
      ⟨sat.fix.next bill enough ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
        (congrArg (· + 1) sat.fix.pc) world' sat.fix.logs rfl, sat.hold, fun e he => ?_⟩
      (fun s'' h => (((tree e₀ (.refl sat.hold)).2 ht).1 _ s'' sat.fix.world h).2)
      fun e he => ?_
    · have he : Agree p.L M s e₀ e := ⟨he.w, he.b, he.hold⟩
      have v := sat.val e he
      refine ⟨(words e he).2.2.symm, v.mem, v.ret, v.facts, fun i hi => ?_⟩
      exact Nat.le_trans (Nat.sub_le ..) (v.gasVars i hi)
    · have he : Agree p.L M s e₀ e := ⟨he.w, he.b, he.hold⟩
      have := ((tree e he).2 ht).2
      rw [(words e he).1, (words e he).2.1] at this
      exact this

end AaveV3EthereumVerify.Proofs.Sym
