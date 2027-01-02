import AaveV3EthereumVerify.Proofs.Sym.MemOps
import EthLib.Execution.Proofs.Evm.Instructions.LogData
import EthLib.Execution.Proofs.Evm.Instructions.Return

/-!
# Symbolic opcodes that read a range of memory (`AaveV3EthereumVerify.Proofs.Sym.Data`)

KECCAK256, LOG, RETURN and REVERT.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address toAddressMasked byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Spec

variable {p : Par} {M : Msg} {bound : Nat} {Q : Goal} {log0 : Array Log} {s s' : SFrame}
  {e e₀ e₁ : Env} {c : Cfg} {evm after : Frame} {L : Limits} {F : Facts}

/-- A range of memory that an opcode reads has at most this many pieces. -/
def sliceFuel : Nat := 64

/-- The bytes of a range that is paid for. -/
theorem Grown.read {a n : W} {ps : List Piece} {memory : ByteArray} {x y : U256}
    (sat : Sat p M log0 s e₀ c evm) (g : Grown p M s e₀ [(x, y)] memory)
    (hs : Mem.slice p.L s.facts s.mem sliceFuel a n = some ps) (he : Agree p.L M s e₀ e)
    (ha : a.eval M e = x) (hn : n.eval M e = y) :
    memoryReadBytes memory x.toNat y.toNat = bytesOf M e ps := by
  subst ha hn
  exact (g.is e he).read he.hold (sat.val e he).facts g.small
    (g.fits (a.eval M e, n.eval M e) (List.mem_singleton.mpr rfl)) hs

/-! ## KECCAK256 -/

def hashOf : List Piece → Option W
  | [.word a] => some (.hash1 a)
  | [.word a, .word b] => some (.hash2 a b)
  | _ => none

theorem hashOf_sound {ps : List Piece} {w : W} (h : hashOf ps = some w) :
    keccak (bytesOf M e ps) = w.eval M e := by
  unfold hashOf at h
  split at h
  · cases h
    simp only [bytesOf, Piece.bytes, ByteArray.append_empty, W.eval]
  · cases h
    simp only [bytesOf, Piece.bytes, ByteArray.append_empty, W.eval]
  · cases h

theorem keccakStep_eq {x y : U256} {rest : List U256} (h : evm.stack.val = x :: y :: rest) :
    keccak256Step evm = (GasMeter.charge evm.gas (30 + 6 * wordCount y.toNat +
        growCost evm.memory [(x, y)])).map fun gas =>
      { evm with
        stack := ⟨keccak (memoryReadBytes (grow evm.memory [(x, y)]) x.toNat y.toNat) :: rest,
          length_cons_le (dropped := [x, y]) h (by simp)⟩
        gas
        memory := grow evm.memory [(x, y)]
        pc := evm.pc + 1 } := by
  have full : evm.stack = ⟨x :: y :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  have room : ¬(rest.length = STACK_LIMIT) := by
    have := length_cons_le (x := x) (dropped := [x, y]) h (by simp)
    simp only [List.length_cons] at this
    omega
  show _ = (GasMeter.charge evm.gas (keccak256Cost y + (extendMemory evm.memory.size [(x, y)]).cost)).map _
  simp only [keccak256Step, popWord, chargeGasAndMemory, chargeGas, pushWord, advance, full, Stack.pop,
    Stack.push, bind, Except.bind, pure, Except.pure]
  cases GasMeter.charge evm.gas (keccak256Cost y + (extendMemory evm.memory.size [(x, y)]).cost) with
  | error _ => rfl
  | ok gas => simp [room, Except.map, grow]

def SFrame.keccak (p : Par) (s : SFrame) (a n : W) (st : List W) : Tree :=
  s.pay p (30 + 6 * wordCount (n.range p.L s.facts).2) [(a, n)] fun s' =>
    match (Mem.slice p.L s.facts s.mem sliceFuel a n).bind hashOf with
    | some w => .cut { s' with pc := s.pc + 1, stack := w :: st }
    | none => .stuck s.pc

theorem sound_keccak (fits : p.Fits M) {a n : W} {st : List W} (hs : s.stack = a :: n :: st)
    (at_ : At p s .keccak256) : Sound p M log0 bound Q s (s.keccak p a n st) := by
  refine sound_pay fun capA capB => ?_
  cases hw : (Mem.slice p.L s.facts s.mem sliceFuel a n).bind hashOf with
  | none => exact sound_stuck _
  | some v =>
    obtain ⟨ps, hps, hv⟩ := Option.bind_eq_some_iff.mp hw
    refine sound_cut fun e₀ c evm sat sent go => ?_
    obtain ⟨stk, w⟩ := sat.pop (as := [a, n]) hs
    have hstep := sat.step_eq fits at_ (run := keccak256Step) rfl
    rw [keccakStep_eq stk, charge_next] at hstep
    have hn := wordCount_mono (n.range_has sat.hold (sat.val e₀ (.refl sat.hold)).facts).2
    refine Sat.touch [(a, n)] (ranges := [(a.eval M e₀, n.eval M e₀)]) rfl sat fits sent go (fun e he => ⟨he.w, he.b, he.hold⟩) sat.hold
      hstep (by omega) capA capB ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (.refl _) rfl
      (congrArg (· + 1) sat.fix.pc) rfl rfl rfl rfl rfl rfl fun g => ⟨rfl, fun e he => ⟨?_, ?_⟩⟩
    · have he : Agree p.L M s e₀ e := ⟨he.w, he.b, he.hold⟩
      obtain ⟨h1, h2⟩ := w e he
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
      have := g.read sat hps he h1.1 h1.2
      show keccak (memoryReadBytes (grow evm.memory [(a.eval M e₀, n.eval M e₀)])
        (a.eval M e₀).toNat (n.eval M e₀).toNat) :: st.map (W.eval M e₀) = v.eval M e :: st.map (W.eval M e)
      rw [this, hashOf_sound hv, h2]
    · exact g.is e ⟨he.w, he.b, he.hold⟩

/-! ## RETURN and REVERT -/

theorem returnStep_eq {x y : U256} {rest : List U256} (h : evm.stack.val = x :: y :: rest) :
    returnStep evm = (GasMeter.charge evm.gas (0 + growCost evm.memory [(x, y)])).map fun gas =>
      { evm with
        stack := ⟨rest, by have := evm.stack.property; rw [h] at this; simp at this; omega⟩
        gas
        memory := grow evm.memory [(x, y)]
        output := memoryReadBytes (grow evm.memory [(x, y)]) x.toNat y.toNat
        running := false } := by
  rw [Nat.zero_add]
  exact returnStep_cons h

theorem revertStep_eq' {x y : U256} {rest : List U256} (h : evm.stack.val = x :: y :: rest) :
    revertStep evm = (GasMeter.charge evm.gas (0 + growCost evm.memory [(x, y)])).map fun gas =>
      { evm with
        stack := ⟨rest, by have := evm.stack.property; rw [h] at this; simp at this; omega⟩
        gas
        memory := grow evm.memory [(x, y)]
        output := memoryReadBytes (grow evm.memory [(x, y)]) x.toNat y.toNat
        running := false
        error := some .revert } := by
  rw [revertStep_eq, returnStep_eq h]
  cases GasMeter.charge evm.gas (0 + growCost evm.memory [(x, y)]) <;> rfl

/-- What RETURN and REVERT give back. In the loose mode these can be unknown bytes. -/
def SFrame.output (p : Par) (s : SFrame) (a n : W) : Option (List Piece) :=
  match Mem.slice p.L s.facts s.mem sliceFuel a n with
  | some ps => some ps
  | none => bif p.loose && Nat.ble (2 ^ 138) p.L.reply then some [.src (.ret s.nb) (.lit 0) n] else none

/-- RETURN if `ok`, and REVERT if not. -/
def SFrame.ends (p : Par) (s : SFrame) (ok : Bool) (a n : W) : Tree :=
  s.pay p 0 [(a, n)] fun _ =>
    match s.output p a n with
    | some ps => bif ok then .stop ps else .revert ps
    | none => .stuck s.pc

/-- The bytes that RETURN and REVERT give back, with values for the variables that fit. -/
theorem Sat.output {ranges : List (U256 × U256)} (sat : Sat p M log0 s e₀ c evm) {a n : W} {ps : List Piece}
    (hr : ranges = [(a.eval M e₀, n.eval M e₀)]) (g : Grown p M s e₀ ranges (grow evm.memory ranges))
    (same : ∀ e, Agree p.L M s e₀ e → a.eval M e = a.eval M e₀ ∧ n.eval M e = n.eval M e₀)
    (hs : s.output p a n = some ps) : ∃ e, Agree p.L M s e₀ e ∧
      memoryReadBytes (grow evm.memory ranges) (a.eval M e₀).toNat (n.eval M e₀).toNat = bytesOf M e ps := by
  subst hr
  unfold SFrame.output at hs
  split at hs
  · rename_i qs hq
    cases hs
    exact ⟨e₀, .refl sat.hold, g.read sat hq (.refl sat.hold) rfl rfl⟩
  · cases hl : (p.loose && Nat.ble (2 ^ 138) p.L.reply) with
    | false => rw [hl] at hs; cases hs
    | true =>
      rw [hl] at hs
      cases hs
      have wide := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp hl).2
      let x := heldBytes p.L.reply evm.memory (a.eval M e₀).toNat (n.eval M e₀).toNat
      have he : Agree p.L M s e₀ (e₀.setB s.nb x) :=
        ⟨fun _ _ => rfl, fun k hk => ite_eq_right (by omega), sat.hold.setB _ (size_heldBytes ..)⟩
      refine ⟨_, he, ?_⟩
      have hx : (e₀.setB s.nb x).b s.nb = x := ite_eq_left rfl
      have size : x.size = (n.eval M e₀).toNat := by
        show (heldBytes ..).size = _
        rw [g.held wide List.mem_cons_self fun i => byteAtOrZero_memoryExtend ..]
        rcases g.fits (a.eval M e₀, n.eval M e₀) List.mem_cons_self with h0 | h0
        · have h0 : (n.eval M e₀).toNat = 0 := h0
          rw [h0]; exact (size_bufferBytes ByteArray.empty 0 0 :)
        · exact size_memoryReadBytes h0
      show _ = bufferBytes ((e₀.setB s.nb x).b s.nb) 0 (n.eval M (e₀.setB s.nb x)).toNat ++ ByteArray.empty
      have whole : bufferBytes x 0 (n.eval M e₀).toNat = x := by
        rw [← size]
        exact bufferBytes_all x
      rw [ByteArray.append_empty, hx, (same _ he).2, whole]
      exact (g.held wide List.mem_cons_self fun i => byteAtOrZero_memoryExtend ..).symm

theorem Sat.bill (sat : Sat p M log0 s e₀ c evm) (rs : List (W × W)) {ranges : List (U256 × U256)}
    (hr : rangesOf M e₀ rs = ranges) {cost C : Nat} (hc : cost ≤ C) (capA : s.before ≤ p.A)
    (capB : s.since + C + memoryGasCost (topAfter p.L s.facts rs s.top) ≤ p.B)
    (h1 : s'.before = s.before) (h2 : s'.since = s.since + C)
    (h3 : s'.top = topAfter p.L s.facts rs s.top) :
    Bill p s s' evm.memory.size (grow evm.memory ranges).size (cost + growCost evm.memory ranges) := by
  subst hr
  have v := sat.val e₀ (.refl sat.hold)
  have := Bill.of_ranges (ranges := rs) sat.hold v.facts v.mem.words sat.fix.top capA capB hc rfl h1 h2 h3
  rw [grow, size_memoryExtend]
  exact this

theorem sound_return (fits : p.Fits M) {a n : W} {st : List W} (hs : s.stack = a :: n :: st)
    (at_ : At p s .«return») : Sound p M log0 bound Q s (s.ends p true a n) := by
  refine sound_pay fun capA capB => ?_
  cases hps : s.output p a n with
  | none => exact sound_stuck _
  | some ps =>
    intro K e₀ c evm sat sent cont tree
    obtain ⟨stk, w⟩ := sat.pop (as := [a, n]) hs
    have hstep := sat.step_eq fits at_ (run := returnStep) rfl
    rw [returnStep_eq stk, charge_next] at hstep
    refine sat.charge sent hstep (sat.bill (s' := { s with
      since := s.since + 0, top := topAfter p.L s.facts [(a, n)] s.top }) [(a, n)]
      (ranges := [(a.eval M e₀, n.eval M e₀)]) rfl (Nat.le_refl 0) capA capB rfl rfl rfl)
      fun enough hnext => ?_
    have g := sat.grown fits enough
    refine Covers.next sat.fix.running hnext (.inl (.refl _)) (sent _ sat.fix.world)
      (Covers.stopped rfl (sent _ sat.fix.world) (.inr ?_))
    obtain ⟨e, he, bytes⟩ := sat.output rfl g (fun e he => by
      have := (w e he).1
      simpa only [List.map_cons, List.map_nil, List.cons.injEq, and_true] using this) hps
    exact tree e he _ rfl sat.fix.error bytes sat.fix.world sat.fix.logs

theorem sound_revert (fits : p.Fits M) {a n : W} {st : List W} (hs : s.stack = a :: n :: st)
    (at_ : At p s .revert) : Sound p M log0 bound Q s (s.ends p false a n) := by
  refine sound_pay fun capA capB => ?_
  cases hps : s.output p a n with
  | none => exact sound_stuck _
  | some ps =>
    intro K e₀ c evm sat sent cont tree
    obtain ⟨stk, w⟩ := sat.pop (as := [a, n]) hs
    have hstep := sat.step_eq fits at_ (run := revertStep) rfl
    rw [revertStep_eq' stk, charge_next] at hstep
    refine sat.charge sent hstep (sat.bill (s' := { s with
      since := s.since + 0, top := topAfter p.L s.facts [(a, n)] s.top }) [(a, n)]
      (ranges := [(a.eval M e₀, n.eval M e₀)]) rfl (Nat.le_refl 0) capA capB rfl rfl rfl)
      fun enough hnext => ?_
    have g := sat.grown fits enough
    refine Covers.next sat.fix.running hnext (.inl (.refl _)) (sent _ sat.fix.world)
      (Covers.stopped rfl (sent _ sat.fix.world) (.inr ?_))
    obtain ⟨e, he, bytes⟩ := sat.output rfl g (fun e he => by
      have := (w e he).1
      simpa only [List.map_cons, List.map_nil, List.cons.injEq, and_true] using this) hps
    exact tree e he _ rfl rfl bytes

/-! ## LOG -/

def SFrame.log (p : Par) (s : SFrame) (k : Nat) (a n : W) (st : List W) : Tree :=
  bif Nat.ble k st.length then
    s.pay p (375 + 8 * (n.range p.L s.facts).2 + 375 * k) [(a, n)] fun s' =>
      match Mem.slice p.L s.facts s.mem sliceFuel a n with
      | some ps => .log (st.take k) ps (.cut { s' with pc := s.pc + 1, stack := st.drop k })
      | none => .stuck s.pc
  else .stuck s.pc

theorem logStep_eq {x y : U256} {words rest : List U256} {n : Nat} (hn : words.length = n)
    (h : evm.stack.val = x :: y :: (words ++ rest)) :
    (StepResult.next <$> logStep n evm : Except EvmError _) =
      if evm.gas < 375 + 8 * y.toNat + 375 * n + growCost evm.memory [(x, y)] then
        .error .outOfGas
      else if evm.message.isStatic then .error .writeInStaticContext
      else .ok (.next { evm with
        stack := ⟨rest, by
          have bounded := evm.stack.property
          rw [h, List.length_cons, List.length_cons, List.length_append] at bounded
          omega⟩
        gas := evm.gas - (375 + 8 * y.toNat + 375 * n + growCost evm.memory [(x, y)])
        memory := grow evm.memory [(x, y)]
        pc := evm.pc + 1
        substate := { evm.substate with
          logs := evm.substate.logs.push ⟨evm.message.currentTarget, words.map EthLib.Base.U256.toBeBytes,
            memoryReadBytes (grow evm.memory [(x, y)]) x.toNat y.toNat⟩
          simulatedLogs := evm.substate.simulatedLogs.push ⟨evm.message.currentTarget,
            words.map EthLib.Base.U256.toBeBytes,
            memoryReadBytes (grow evm.memory [(x, y)]) x.toNat y.toNat⟩ } }) := by
  subst hn
  rw [logStep_cons h]
  show (StepResult.next <$> ((GasMeter.charge evm.gas
    (logCost words.length y + (extendMemory evm.memory.size [(x, y)]).cost)).bind _) : Except EvmError _) = _
  have hc : logCost words.length y + (extendMemory evm.memory.size [(x, y)]).cost =
      375 + 8 * y.toNat + 375 * words.length + growCost evm.memory [(x, y)] := rfl
  rw [hc]
  simp only [GasMeter.charge]
  split
  · rfl
  · simp only [Except.bind]
    split <;> rfl

theorem sound_log (fits : p.Fits M) (k : Fin 5) {a n : W} {st : List W} (hs : s.stack = a :: n :: st)
    (at_ : At p s (.log k)) : Sound p M log0 bound Q s (s.log p k a n st) := by
  unfold SFrame.log
  cases hk : Nat.ble k st.length with
  | false => exact sound_stuck _
  | true =>
    rw [Bool.cond_true]
    have hk := Nat.le_of_ble_eq_true hk
    refine sound_pay fun capA capB => ?_
    cases hps : Mem.slice p.L s.facts s.mem sliceFuel a n with
    | none => exact sound_stuck _
    | some ps =>
      intro K e₀ c evm sat sent cont tree
      obtain ⟨stk, w⟩ := sat.pop (as := [a, n]) hs
      have hlen : ((st.take k).map (W.eval M e₀)).length = k := by
        rw [List.length_map, List.length_take]; omega
      have split : st.map (W.eval M e₀) = (st.take k).map (W.eval M e₀) ++ (st.drop k).map (W.eval M e₀) := by
        rw [← List.map_append, List.take_append_drop]
      have stk' : evm.stack.val = a.eval M e₀ :: n.eval M e₀ ::
          ((st.take k).map (W.eval M e₀) ++ (st.drop k).map (W.eval M e₀)) := by rw [← split]; exact stk
      have hstep := sat.step_eq fits at_ (run := logStep k.val) rfl
      rw [logStep_eq hlen stk'] at hstep
      have hn := (n.range_has sat.hold (sat.val e₀ (.refl sat.hold)).facts).2
      let s' : SFrame := { s with
        since := s.since + (375 + 8 * (n.range p.L s.facts).2 + 375 * k)
        top := topAfter p.L s.facts [(a, n)] s.top, pc := s.pc + 1, stack := st.drop k }
      have bill := sat.bill (s' := s') [(a, n)] rfl
        (cost := 375 + 8 * (n.eval M e₀).toNat + 375 * k)
        (C := 375 + 8 * (n.range p.L s.facts).2 + 375 * k) (by omega) capA capB rfl rfl rfl
      refine sat.charge sent hstep bill fun enough hnext => ?_
      have g := sat.grown fits enough
      by_cases static : M.isStatic = true
      · rw [sat.fix.message, ite_eq_left static] at hnext
        exact Covers.halt sat.fix.running hnext (sent _ sat.fix.world) (.inl (.inr ⟨rfl, static, (tree e₀ (.refl sat.hold)).1 static⟩))
      · rw [ite_eq_right (by rw [sat.fix.message]; exact static)] at hnext
        have words : ∀ e, Agree p.L M s e₀ e → a.eval M e = a.eval M e₀ ∧ n.eval M e = n.eval M e₀ ∧
            (st.take k).map (W.eval M e) = (st.take k).map (W.eval M e₀) ∧
            (st.drop k).map (W.eval M e) = (st.drop k).map (W.eval M e₀) := fun e he => by
          obtain ⟨h1, h2⟩ := w e he
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
          exact ⟨h1.1, h1.2, by rw [List.map_take, List.map_take, h2], by rw [List.map_drop, List.map_drop, h2]⟩
        have log : ∀ e, Agree p.L M s e₀ e → logOf M e (st.take k) ps = ⟨evm.message.currentTarget,
            ((st.take k).map (W.eval M e₀)).map EthLib.Base.U256.toBeBytes,
            memoryReadBytes (grow evm.memory [(a.eval M e₀, n.eval M e₀)]) (a.eval M e₀).toNat
              (n.eval M e₀).toNat⟩ := fun e he => by
          obtain ⟨h1, h2, h3, -⟩ := words e he
          rw [g.read sat hps he h1 h2, ← h3, logOf, sat.fix.message, List.map_map]
          rfl
        refine Covers.next sat.fix.running hnext (.inl (.refl _)) (sent _ sat.fix.world) ?_
        refine cont s' e₀ { c with logs := c.logs.push (logOf M e₀ (st.take k) ps) } _
          ⟨sat.fix.next bill enough ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (congrArg (· + 1) sat.fix.pc)
            sat.fix.world ?_ rfl, sat.hold, fun e he => ?_⟩ sent fun e he => ?_
        · show evm.substate.logs.push _ = log0 ++ c.logs.push _
          rw [sat.fix.logs, log e₀ (.refl sat.hold), Array.append_push]
        · have he : Agree p.L M s e₀ e := ⟨he.w, he.b, he.hold⟩
          have v := sat.val e he
          refine ⟨(words e he).2.2.2.symm, g.is e he, v.ret, v.facts, fun i hi => ?_⟩
          have := v.gasVars i hi
          show evm.gas - _ ≤ _
          omega
        · have he : Agree p.L M s e₀ e := ⟨he.w, he.b, he.hold⟩
          have := (tree e he).2 (Bool.eq_false_iff.mpr static)
          rw [log e₀ (.refl sat.hold), ← log e he]
          exact this

end AaveV3EthereumVerify.Proofs.Sym
