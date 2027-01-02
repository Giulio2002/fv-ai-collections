import AaveV3EthereumVerify.Proofs.Sym.Step

/-!
# Symbolic control flow (`AaveV3EthereumVerify.Proofs.Sym.Flow`)

JUMP, JUMPI, GAS, STOP, and the bytes that are no opcode.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open AaveV3EthereumVerify.Spec

variable {p : Par} {M : Msg} {bound : Nat} {Q : Goal} {log0 : Array EthLib.Execution.Blocks.Log}
  {s s' : SFrame} {e e₀ e₁ : Env} {c : Cfg} {evm after : Frame} {L : Limits} {F : Facts}

theorem Sat.valid (sat : Sat p M log0 s e₀ c evm) (fits : p.Fits M) {n : Nat}
    (h : p.pr.dests.testBit (n % P) = true) :
    isValidJumpDest evm.validJumpDestinations (BitVec.ofNat 256 n).toNat = true := by
  rw [sat.fix.jumps, BitVec.toNat_ofNat]
  exact fits.code.dests _ h

/-! ## JUMP -/

def SFrame.jump (p : Par) (s : SFrame) (n : Nat) (st : List W) : Tree :=
  bif p.pr.dests.testBit (n % P) then
    s.pay p 8 [] fun s' => .cut { s' with pc := n % P, stack := st }
  else .stuck s.pc

theorem sound_jump (fits : p.Fits M) {n : Nat} {st : List W} (hs : s.stack = .lit n :: st)
    (at_ : At p s .jump) : Sound p M log0 bound Q s (s.jump p n st) := by
  unfold SFrame.jump
  cases hd : p.pr.dests.testBit (n % P) with
  | false => exact sound_stuck _
  | true =>
    refine sound_plain fits at_ fun e₀ c evm sat => ?_
    obtain ⟨stk, w⟩ := sat.pop (as := [.lit n]) hs
    have valid := sat.valid fits hd
    refine ⟨jumpStep, rfl, 8, Nat.le_refl _, ⟨st.map (W.eval M e₀), by
      have := evm.stack.property
      rw [stk] at this
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.length_cons] at this
      omega⟩, ?_, fun e he => (w e he).2.symm⟩
    show _ = (GasMeter.charge evm.gas OPCODE_JUMP).map _
    simp only [jumpStep, popWord_of_cons stk, chargeGas, bind, Except.bind, pure, Except.pure]
    cases h : GasMeter.charge evm.gas OPCODE_JUMP with
    | error x => rfl
    | ok gas =>
      show (if isValidJumpDest evm.validJumpDestinations (BitVec.ofNat 256 n).toNat = true then _ else _) = _
      rw [ite_eq_left valid]
      simp only [Except.map, W.eval, BitVec.toNat_ofNat]
      rfl

/-! ## JUMPI -/

/-- The facts, with what follows when the word `w` is zero.

When a sum is not above `t` and cannot overflow, no summand is above the largest value of `t`. The checks of the
ABI decoder bound the length of its bytes only in this way. -/
def Facts.learn (L : Limits) (F : Facts) : W → Facts
  | .bin .gt (.bin .add (.lit k) (.bin .add a b)) t =>
    bif Nat.blt (k % P + (a.range L F).2 + (b.range L F).2) P then
      (.bin .gt a (.lit (min (t.range L F).2 (P - 1))), false) ::
        (.bin .gt b (.lit (min (t.range L F).2 (P - 1))), false) :: F
    else F
  | _ => F

def SFrame.jumpi (p : Par) (s : SFrame) (n : Nat) (cond : W) (st : List W) : Tree :=
  bif p.pr.dests.testBit (n % P) then
    s.pay p 10 [] fun s' =>
      match cond.decide p.L s.facts with
      | some true => .cut { s' with pc := n % P, stack := st }
      | some false => .cut { s' with pc := s.pc + 1, stack := st }
      | none =>
        match cond.strip true with
        | (w, true) => .branch w (.cut { s' with pc := n % P, stack := st, facts := (w, true) :: s.facts })
            (.cut { s' with pc := s.pc + 1, stack := st, facts := (w, false) :: s.facts.learn p.L w })
        | (w, false) => .branch w
            (.cut { s' with pc := s.pc + 1, stack := st, facts := (w, true) :: s.facts })
            (.cut { s' with pc := n % P, stack := st, facts := (w, false) :: s.facts.learn p.L w })
  else .stuck s.pc

theorem jumpiStep_eq {x y : U256} {rest : List U256} (h : evm.stack.val = x :: y :: rest)
    (valid : isValidJumpDest evm.validJumpDestinations x.toNat = true) :
    jumpiStep evm = (GasMeter.charge evm.gas 10).map fun gas => { evm with
      stack := ⟨rest, by
        have := evm.stack.property
        rw [h, List.length_cons, List.length_cons] at this
        omega⟩
      gas
      pc := if y = 0 then evm.pc + 1 else x.toNat } := by
  show _ = (GasMeter.charge evm.gas OPCODE_JUMPI).map _
  have full : evm.stack = ⟨x :: y :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  simp only [jumpiStep, popWord, full, Stack.pop, chargeGas, bind, Except.bind, pure, Except.pure]
  cases hg : GasMeter.charge evm.gas OPCODE_JUMPI with
  | error x => rfl
  | ok gas =>
    by_cases hy : y = 0
    · subst hy
      rfl
    · simp only [Except.map, ite_eq_right hy, ite_eq_left valid]

theorem Facts.Hold.cons {w : W} {b : Bool} (h : F.Hold M e) (hw : w.eval M e ≠ 0 ↔ b = true) :
    Facts.Hold M e ((w, b) :: F) := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact hw
  · exact h f hf

theorem not_above {x y : U256} {n : Nat} (h : x.toNat ≤ y.toNat) (hy : y.toNat ≤ n) :
    EthLib.Execution.Evm.greaterThan x (BitVec.ofNat 256 (min n (P - 1))) = 0 := by
  have hm : (BitVec.ofNat 256 (min n (P - 1))).toNat = min n (P - 1) := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide))
  have := x.isLt
  have := y.isLt
  refine ite_eq_right ?_
  show ¬(BitVec.ofNat 256 (min n (P - 1))).toNat < x.toNat
  rw [hm]
  unfold P
  omega

theorem Facts.Hold.learn_hold {e : Env} (h : F.Hold M e) (hL : L.Hold M e) {w : W} (hw : w.eval M e = 0) :
    (F.learn L w).Hold M e := by
  unfold Facts.learn
  split
  · rename_i k a b t
    cases hb : Nat.blt (k % P + (a.range L F).2 + (b.range L F).2) P with
    | false => exact h
    | true =>
      rw [Bool.cond_true]
      have room : k % P + (a.range L F).2 + (b.range L F).2 < P := Nat.blt_eq.mp hb
      have ha := (a.range_has hL h).2
      have hb' := (b.range_has hL h).2
      have ht := (t.range_has hL h).2
      have sum : (BitVec.ofNat 256 k + (a.eval M e + b.eval M e)).toNat =
          k % P + (a.eval M e).toNat + (b.eval M e).toNat := by
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
        unfold P at *
        omega
      have below : k % P + (a.eval M e).toNat + (b.eval M e).toNat ≤ (t.eval M e).toNat := by
        rw [← sum]
        refine Nat.le_of_not_lt fun lt => ?_
        have : (if (t.eval M e).toNat < (BitVec.ofNat 256 k + (a.eval M e + b.eval M e)).toNat then (1 : U256)
          else 0) = 0 := hw
        rw [ite_eq_left lt] at this
        exact absurd this (by decide)
      have one : ∀ {x : W}, (x.eval M e).toNat ≤ (t.eval M e).toNat →
          ((W.bin .gt x (.lit (min (t.range L F).2 (P - 1)))).eval M e ≠ 0 ↔ false = true) := fun hx =>
        ⟨fun h => absurd (not_above hx ht) h, fun h => nomatch h⟩
      exact Facts.Hold.cons (Facts.Hold.cons h (one (by omega))) (one (by omega))
  · exact h

theorem sound_jumpi (fits : p.Fits M) {n : Nat} {cond : W} {st : List W}
    (hs : s.stack = .lit n :: cond :: st) (at_ : At p s .jumpi) :
    Sound p M log0 bound Q s (s.jumpi p n cond st) := by
  unfold SFrame.jumpi
  cases hd : p.pr.dests.testBit (n % P) with
  | false => exact sound_stuck _
  | true =>
    rw [Bool.cond_true]
    refine sound_pay fun capA capB => ?_
    intro K e₀ c evm sat sent cont tree
    obtain ⟨stk, w⟩ := sat.pop (as := [.lit n, cond]) hs
    have hstep := sat.step_eq fits at_ (run := jumpiStep) rfl
    rw [jumpiStep_eq stk (sat.valid fits hd), charge_next] at hstep
    -- The value of the condition does not depend on the unknown variables.
    have same : ∀ e, Agree p.L M s e₀ e → cond.eval M e = cond.eval M e₀ := fun e he => by
      have := (w e he).1
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at this
      exact this.2
    have rest : ∀ e, Agree p.L M s e₀ e → st.map (W.eval M e₀) = st.map (W.eval M e) :=
      fun e he => (w e he).2.symm
    -- The run goes on where the condition says, with the facts `F'`.
    have go : ∀ (F' : Facts) (pc' : Nat),
        pc' = (if cond.eval M e₀ = 0 then s.pc + 1 else n % P) →
        (∀ e, Agree p.L M s e₀ e → s.facts.Hold M e → F'.Hold M e) →
        (∀ e, Agree p.L M s e₀ e → K { s with
          since := s.since + 10, top := topAfter p.L s.facts [] s.top
          pc := pc', stack := st, facts := F' } e c) → Covers p M bound Q c.done evm := by
      intro F' pc' hpc hF hK
      refine sat.plain (s' := { s with
          since := s.since + 10, top := topAfter p.L s.facts [] s.top
          pc := pc', stack := st, facts := F' }) (e₁ := e₀) sent
        (fun e₁ evm' known sat' => cont _ _ _ _ sat' sent fun e he => hK e (known e he))
        (fun e he => ⟨he.w, he.b, he.hold⟩) sat.hold hstep (Nat.le_refl 10) capA capB
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl (.refl _) rfl ?_
        rfl rfl rfl rfl rfl (fun e he => rest e ⟨he.w, he.b, he.hold⟩)
        (fun e he => hF e ⟨he.w, he.b, he.hold⟩) (fun _ _ _ h => .inl h)
      show (if cond.eval M e₀ = 0 then evm.pc + 1 else (BitVec.ofNat 256 n).toNat) = pc'
      rw [hpc, sat.fix.pc, BitVec.toNat_ofNat]
    have v := sat.val e₀ (.refl sat.hold)
    cases hdec : cond.decide p.L s.facts with
    | some b =>
      have hb := W.decide_sound sat.hold v.facts hdec
      cases b with
      | true =>
        rw [hdec] at tree
        exact go s.facts _ (ite_eq_right (hb.mpr rfl)).symm (fun _ _ h => h) tree
      | false =>
        rw [hdec] at tree
        exact go s.facts _ (ite_eq_left (Decidable.not_not.mp fun h => nomatch hb.mp h)).symm
          (fun _ _ h => h) tree
    | none =>
      rw [hdec] at tree
      -- The fact that is stored says the same as the condition.
      have key : ∀ e, Agree p.L M s e₀ e →
          (((cond.strip true).1.eval M e ≠ 0 ↔ (cond.strip true).2 = true) ↔ cond.eval M e₀ ≠ 0) :=
        fun e he => by rw [W.strip_eval, same e he]; simp
      revert tree key
      rcases cond.strip true with ⟨w', b⟩
      intro tree key
      cases b with
      | true =>
        by_cases h0 : cond.eval M e₀ = 0
        · have hw : ∀ e, Agree p.L M s e₀ e → w'.eval M e = 0 := fun e he =>
            Decidable.not_not.mp fun h => absurd h0 ((key e he).mp ⟨fun _ => rfl, fun _ => h⟩)
          refine go ((w', false) :: s.facts.learn p.L w') _ (ite_eq_left h0).symm
            (fun e he h => (h.learn_hold he.hold (hw e he)).cons
              ⟨fun h => absurd (hw e he) h, fun h => nomatch h⟩) fun e he => ?_
          exact (tree e he).2 fun h => (W.true_iff w').mp h (hw e he)
        · have hw : ∀ e, Agree p.L M s e₀ e → w'.eval M e ≠ 0 := fun e he =>
            ((key e he).mpr h0).mpr rfl
          refine go ((w', true) :: s.facts) _ (ite_eq_right h0).symm
            (fun e he h => h.cons ⟨fun _ => rfl, fun _ => hw e he⟩) fun e he => ?_
          exact (tree e he).1 ((W.true_iff w').mpr (hw e he))
      | false =>
        by_cases h0 : cond.eval M e₀ = 0
        · have hw : ∀ e, Agree p.L M s e₀ e → w'.eval M e ≠ 0 := fun e he h =>
            absurd h0 ((key e he).mp ⟨fun h' => absurd h h', fun h => nomatch h⟩)
          refine go ((w', true) :: s.facts) _ (ite_eq_left h0).symm
            (fun e he h => h.cons ⟨fun _ => rfl, fun _ => hw e he⟩) fun e he => ?_
          exact (tree e he).1 ((W.true_iff w').mpr (hw e he))
        · have hw : ∀ e, Agree p.L M s e₀ e → w'.eval M e = 0 := fun e he =>
            Decidable.not_not.mp fun h => nomatch ((key e he).mpr h0).mp h
          refine go ((w', false) :: s.facts.learn p.L w') _ (ite_eq_right h0).symm
            (fun e he h => (h.learn_hold he.hold (hw e he)).cons
              ⟨fun h => absurd (hw e he) h, fun h => nomatch h⟩) fun e he => ?_
          exact (tree e he).2 fun h => (W.true_iff w').mp h (hw e he)

/-! ## GAS -/

def SFrame.pushGas (p : Par) (s : SFrame) : Tree :=
  bif Nat.blt s.stack.length 1024 then
    s.pay p 2 [] fun s' => .cut { s' with
      pc := s.pc + 1, stack := .var s.nw :: s.stack, nw := s.nw + 1, gasVars := s.nw :: s.gasVars }
  else .stuck s.pc

theorem sound_gas (fits : p.Fits M) (at_ : At p s .gas) : Sound p M log0 bound Q s (s.pushGas p) := by
  unfold SFrame.pushGas
  cases hl : Nat.blt s.stack.length 1024 with
  | false => exact sound_stuck _
  | true =>
    rw [Bool.cond_true]
    refine sound_pay fun capA capB => sound_cut fun e₀ c evm sat sent go => ?_
    have room : evm.stack.val.length < STACK_LIMIT := by
      rw [sat.stk, List.length_map]; exact Nat.le_of_ble_eq_true hl
    have hstep := sat.step_eq fits at_ (run := readFrame OPCODE_GAS
      fun evm => BitVec.ofNat 256 (GasMeter.gasLeft evm.gas)) rfl
    rw [readFrame_eq _ _ room, charge_next] at hstep
    have known : ∀ e, Agree p.L M { s with
          since := s.since + 2, top := topAfter p.L s.facts [] s.top, pc := s.pc + 1
          stack := .var s.nw :: s.stack, nw := s.nw + 1, gasVars := s.nw :: s.gasVars }
        (e₀.setW s.nw (BitVec.ofNat 256 (evm.gas - 2))) e →
        Agree p.L M s e₀ e ∧ e.w s.nw = BitVec.ofNat 256 (evm.gas - 2) :=
      fun e he => he.of_setW rfl rfl
    refine sat.plain sent go (fun e he => (known e he).1) (sat.hold.setW ..) hstep (Nat.le_refl 2) capA capB
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl (.refl _) rfl (congrArg (· + 1) sat.fix.pc)
      rfl rfl rfl rfl rfl (fun e he => ?_) (fun _ _ h => h) (fun e he i hi => ?_)
    · obtain ⟨he, hx⟩ := known e he
      show BitVec.ofNat 256 (evm.gas - 2) :: evm.stack.val = e.w s.nw :: s.stack.map _
      rw [hx, (sat.val e he).stack]
    · rcases List.mem_cons.mp hi with rfl | hi
      · right
        rw [(known e he).2, BitVec.toNat_ofNat]
        have h1 := sat.fix.fits
        have h2 := fits.gas
        unfold P at h2
        have h3 : evm.gas - 2 < 2 ^ 256 := by omega
        rw [Nat.mod_eq_of_lt h3]
        exact Nat.le_refl _
      · exact .inl hi

/-! ## STOP, and bytes that are no opcode -/

theorem sound_stop (fits : p.Fits M) (at_ : At p s .stop) :
    Sound p M log0 bound Q s (.stop []) := by
  intro K e₀ c evm sat sent cont tree
  have hstep := sat.step_eq fits at_ (run := stopStep) rfl
  refine Covers.next sat.fix.running hstep (.inl (.refl _)) (sent _ sat.fix.world)
    (Covers.stopped rfl (sent _ sat.fix.world) (.inr (tree e₀ (.refl sat.hold) _ rfl sat.fix.error ?_ sat.fix.world sat.fix.logs)))
  exact sat.fix.output

theorem sound_invalid (fits : p.Fits M) (inside : s.pc < p.pr.size) {b : UInt8}
    (hb : UInt8.ofNat (p.pr.byte s.pc) = b) (none : Op.ofByte Spec.F b = none) :
    Sound p M log0 bound Q s (.bad (.invalidOpcode b)) := by
  intro K e₀ c evm sat sent cont tree
  have code : p.pr.Is evm.code := sat.fix.code ▸ fits.code
  have hlt : evm.pc < evm.code.size := by rw [code.size, sat.fix.pc]; exact inside
  have hget : evm.code[evm.pc] = b := by
    rw [code.getElem (sat.fix.pc ▸ inside), sat.fix.pc]; exact hb
  have hstep := step_of_ofByte_eq_none (Meter := Nat) hlt (by rw [hget]; exact none)
  rw [hget] at hstep
  exact Covers.halt sat.fix.running hstep (sent _ sat.fix.world) (.inr (tree e₀ (.refl sat.hold) _ rfl rfl))

end AaveV3EthereumVerify.Proofs.Sym
