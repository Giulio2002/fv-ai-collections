import AaveV3EthereumVerify.Proofs.Sym.Data

/-!
# The symbolic opcode MCOPY (`AaveV3EthereumVerify.Proofs.Sym.Mcopy`)

MCOPY writes the bytes that it reads. If they are one piece of the call data, of the code or of return data,
the executor writes that piece. If not, it writes unknown bytes, but only in the loose mode.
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

/-! ## The step -/

theorem mcopyStep_eq {x y z : U256} {rest : List U256} (h : evm.stack.val = x :: y :: z :: rest) :
    mcopyStep evm = (GasMeter.charge evm.gas
        (3 + 3 * wordCount z.toNat + growCost evm.memory [(y, z), (x, z)])).map fun gas =>
      { evm with
        stack := ⟨rest, by
          have := evm.stack.property
          rw [h, List.length_cons, List.length_cons, List.length_cons] at this
          omega⟩
        gas
        memory := memoryWrite (grow evm.memory [(y, z), (x, z)]) x.toNat
          (memoryReadBytes (grow evm.memory [(y, z), (x, z)]) y.toNat z.toNat)
        pc := evm.pc + 1 } := mcopyStep_cons h

/-- What MCOPY writes to `d`: a chunk with the bytes that it reads from `o`. -/
def SFrame.mcopy (p : Par) (s : SFrame) (d o n : W) (st : List W) : Tree :=
  s.pay p (3 + 3 * wordCount (n.range p.L s.facts).2) [(o, n), (d, n)] fun s' =>
    match Mem.slice p.L s.facts s.mem sliceFuel o n with
    | some [.src src x k] => bif k.same n then
        .cut { s' with
          pc := s.pc + 1, stack := st
          mem := bif n.same (.lit 0) then s.mem else (d, .data src x n) :: s.mem }
      else .stuck s.pc
    | _ => bif p.loose && Nat.ble (2 ^ 138) p.L.reply then
        .cut { s' with
          pc := s.pc + 1, stack := st, nb := s.nb + 1, facts := (.bin .gt n (.lit (2 ^ 138)), false) :: s.facts
          mem := bif n.same (.lit 0) then s.mem else (d, .data (.ret s.nb) (.lit 0) n) :: s.mem }
      else .stuck s.pc

/-- MCOPY writes the bytes of `src` from `x`, if memory holds these from `o`. -/
theorem sound_mcopy_of (fits : p.Fits M) {src : Src} {d o x n : W} {st : List W}
    (hs : s.stack = d :: o :: n :: st) (at_ : At p s .mcopy) {nb : Nat} (value : ByteArray → Env → ByteArray)
    (hold : ∀ memory e₀, p.L.Hold M e₀ → p.L.Hold M (e₀.setB s.nb (value memory e₀)))
    (known : ∀ {s'' : SFrame} {memory : ByteArray} {e₀ e},
      Agree p.L M s'' (e₀.setB s.nb (value memory e₀)) e → s''.nw = s.nw → s''.nb = nb →
        Agree p.L M s e₀ e ∧ (nb = s.nb ∨ e.b s.nb = value memory e₀))
    {more : Facts} (learn : ∀ e, (n.eval M e).toNat ≤ 2 ^ 138 → more.Hold M e)
    (bytes : ∀ e₀ c evm, Sat p M log0 s e₀ c evm → ∀ e, Agree p.L M s e₀ e →
      (nb = s.nb ∨ e.b s.nb = value evm.memory e₀) → ∀ memory,
      Grown p M s e₀ [(o.eval M e₀, n.eval M e₀), (d.eval M e₀, n.eval M e₀)] memory →
      (∀ i, byteAtOrZero memory i = byteAtOrZero evm.memory i) →
      o.eval M e = o.eval M e₀ → n.eval M e = n.eval M e₀ →
      ∀ j < (n.eval M e₀).toNat, byteAtOrZero memory ((o.eval M e₀).toNat + j) =
        byteAtOrZero (src.bytes M e) ((x.eval M e).toNat + j)) :
    Sound p M log0 bound Q s (s.pay p (3 + 3 * wordCount (n.range p.L s.facts).2) [(o, n), (d, n)] fun s' =>
      .cut { s' with
        pc := s.pc + 1, stack := st, nb, facts := more ++ s.facts
        mem := bif n.same (.lit 0) then s.mem else (d, .data src x n) :: s.mem }) := by
  refine sound_pay fun capA capB => sound_cut fun e₀ c evm sat sent go => ?_
  obtain ⟨stk, w⟩ := sat.pop (as := [d, o, n]) hs
  have hstep := sat.step_eq fits at_ instruction_mcopy
  rw [mcopyStep_eq stk, charge_next] at hstep
  have v := sat.val e₀ (.refl sat.hold)
  have hn := wordCount_mono (n.range_has sat.hold v.facts).2
  refine Sat.touchLearn [(o, n), (d, n)] (e₁ := e₀.setB s.nb (value evm.memory e₀)) rfl sat fits sent go
    (fun e he => (known he rfl rfl).1) (hold _ _ sat.hold)
    hstep (by omega) capA capB ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (.refl _) rfl
    (congrArg (· + 1) sat.fix.pc) rfl rfl rfl rfl rfl (fun g e he hF => ?_) fun g => ?_
  · have g : Grown p M s e₀ [(o.eval M e₀, n.eval M e₀), (d.eval M e₀, n.eval M e₀)]
        (grow evm.memory [(o.eval M e₀, n.eval M e₀), (d.eval M e₀, n.eval M e₀)]) := g
    have h1 := (w e (known he rfl rfl).1).1
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
    have fit := g.fits (o.eval M e₀, n.eval M e₀) List.mem_cons_self
    have size := g.size
    have short : (n.eval M e).toNat ≤ 2 ^ 138 := by
      rw [h1.2.2]
      simp only at fit
      omega
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact learn e short f hf
    · exact hF f hf
  have g : Grown p M s e₀ [(o.eval M e₀, n.eval M e₀), (d.eval M e₀, n.eval M e₀)]
      (grow evm.memory [(o.eval M e₀, n.eval M e₀), (d.eval M e₀, n.eval M e₀)]) := g
  have fitR : (n.eval M e₀).toNat = 0 ∨ (o.eval M e₀).toNat + (n.eval M e₀).toNat ≤
    (grow evm.memory [(o.eval M e₀, n.eval M e₀), (d.eval M e₀, n.eval M e₀)]).size :=
      g.fits (o.eval M e₀, n.eval M e₀) List.mem_cons_self
  have fitW : (n.eval M e₀).toNat = 0 ∨ (d.eval M e₀).toNat + (n.eval M e₀).toNat ≤
    (grow evm.memory [(o.eval M e₀, n.eval M e₀), (d.eval M e₀, n.eval M e₀)]).size :=
      g.fits (d.eval M e₀, n.eval M e₀) (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
  have size : (memoryReadBytes (grow evm.memory [(o.eval M e₀, n.eval M e₀), (d.eval M e₀, n.eval M e₀)])
      (o.eval M e₀).toNat (n.eval M e₀).toNat).size = (n.eval M e₀).toNat := by
    rcases Nat.eq_zero_or_pos (n.eval M e₀).toNat with h0 | h0
    · rw [h0]; exact (size_bufferBytes ByteArray.empty 0 0 :)
    · exact size_memoryReadBytes (fitR.resolve_left (by omega))
  refine ⟨size_memoryWrite_of_fit fun hne => ?_, fun e he => ?_⟩
  · exact (Nat.add_le_add_left (Nat.le_of_eq size) _).trans
      (fitW.resolve_left fun h => hne (size.trans h))
  · obtain ⟨he, hx⟩ := known he rfl rfl
    obtain ⟨h1, h2⟩ := w e he
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
    obtain ⟨h1, h3, h4⟩ := h1
    refine ⟨h2.symm, ?_⟩
    have := copied_is (src := src) (d := d) (o := x) (n := n) (g.is e he)
      (data := memoryReadBytes (grow evm.memory [(o.eval M e₀, n.eval M e₀), (d.eval M e₀, n.eval M e₀)])
        (o.eval M e₀).toNat (n.eval M e₀).toNat)
      (by rw [h1, h4]; exact fitW) (by rw [h4]; exact size) (fun j hj => by
        rw [h4] at hj
        have hpos : ¬(n.eval M e₀).toNat = 0 := by omega
        rw [byteAtOrZero_memoryReadBytes (fitR.resolve_left hpos), ite_eq_left hj]
        exact bytes e₀ c evm sat e he hx _ g (fun i => byteAtOrZero_memoryExtend ..) h3 h4 j hj)
    rw [h1] at this
    exact this

theorem sound_mcopy (fits : p.Fits M) {d o n : W} {st : List W} (hs : s.stack = d :: o :: n :: st)
    (at_ : At p s .mcopy) : Sound p M log0 bound Q s (s.mcopy p d o n st) := by
  have unknown : ∀ {b : Bool}, b = (p.loose && Nat.ble (2 ^ 138) p.L.reply) →
      Sound p M log0 bound Q s (s.pay p (3 + 3 * wordCount (n.range p.L s.facts).2) [(o, n), (d, n)] fun s' =>
        bif b then .cut { s' with
            pc := s.pc + 1, stack := st, nb := s.nb + 1, facts := (.bin .gt n (.lit (2 ^ 138)), false) :: s.facts
            mem := bif n.same (.lit 0) then s.mem else (d, .data (.ret s.nb) (.lit 0) n) :: s.mem }
          else .stuck s.pc) := by
    intro b hb
    cases b with
    | false => exact sound_pay fun _ _ => sound_stuck _
    | true =>
      have wide := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp hb.symm).2
      refine sound_mcopy_of fits hs at_ (fun memory e₀ => heldBytes p.L.reply memory (o.eval M e₀).toNat
        (n.eval M e₀).toNat) (fun _ _ h => h.setB _ (size_heldBytes ..))
        (fun h h1 h2 => ⟨(h.of_setB (s := s) h1 h2).1, .inr (h.of_setB (s := s) h1 h2).2⟩)
        (more := [(.bin .gt n (.lit (2 ^ 138)), false)]) (fun e short f hf => ?_) ?_
      · rw [List.mem_singleton.mp hf, ← W.true_iff]
        show (BitVec.ofNat 256 (2 ^ 138) : U256).toNat < (n.eval M e).toNat ↔ false = true
        rw [show (BitVec.ofNat 256 (2 ^ 138) : U256).toNat = 2 ^ 138 by decide]
        exact ⟨fun h => absurd h (Nat.not_lt.mpr short), fun h => nomatch h⟩
      intro e₀ c evm sat e he hx memory g same _ _ j hj
      have hx := hx.resolve_left (by omega)
      have fit := g.fits (o.eval M e₀, n.eval M e₀) List.mem_cons_self
      have short : (n.eval M e₀).toNat ≤ p.L.reply := by
        have := g.size
        simp only at fit
        omega
      show _ = byteAtOrZero (e.b s.nb) (0 + j)
      rw [hx, same, heldBytes, ite_eq_left short, byteAtOrZero_bufferBytes, Nat.zero_add, ite_eq_left hj]
  unfold SFrame.mcopy
  split
  · rename_i src x k hps
    cases hk : k.same n with
    | false => exact sound_pay fun _ _ => sound_stuck _
    | true =>
      have hk := W.eq_of_same hk
      subst hk
      refine sound_mcopy_of (nb := s.nb) fits hs at_ (fun _ e₀ => e₀.b s.nb) (fun _ e₀ h => ?_)
        (fun {s'' memory e₀ e} h h1 h2 => ⟨?_, .inl rfl⟩) (more := []) (fun _ _ _ h => nomatch h) ?_
      · have : e₀.setB s.nb (e₀.b s.nb) = e₀ := by
          cases e₀
          simp only [Env.setB, Env.mk.injEq, true_and]
          funext j
          split
          · rename_i hj; rw [hj]
          · rfl
        rw [this]; exact h
      · exact h.weaken (by omega) (by omega) (fun _ _ => rfl) fun k hk => ite_eq_right (by omega)
      · intro e₀ c evm sat e he _ memory g same ho hn j hj
        have fit : (k.eval M e₀).toNat = 0 ∨ (o.eval M e₀).toNat + (k.eval M e₀).toNat ≤ memory.size :=
          g.fits (o.eval M e₀, k.eval M e₀) List.mem_cons_self
        have := (g.is e he).read he.hold (sat.val e he).facts g.small (by rw [ho, hn]; exact fit) hps
        rw [ho, hn] at this
        have key := congrArg (byteAtOrZero · j) this
        have hpos : ¬(k.eval M e₀).toNat = 0 := by omega
        simp only [byteAtOrZero_memoryReadBytes (fit.resolve_left hpos), ite_eq_left hj] at key
        rw [key]
        show byteAtOrZero (bufferBytes (src.bytes M e) _ _ ++ ByteArray.empty) j = _
        rw [ByteArray.append_empty, byteAtOrZero_bufferBytes, hn, ite_eq_left hj]
  · exact unknown rfl

end AaveV3EthereumVerify.Proofs.Sym
