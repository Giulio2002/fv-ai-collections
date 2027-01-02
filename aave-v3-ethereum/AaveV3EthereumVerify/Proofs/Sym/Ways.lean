import AaveV3EthereumVerify.Proofs.Sym.Budget
import AaveV3EthereumVerify.Proofs.Sym.Heads
import AaveV3EthereumVerify.Proofs.Sym.Script

/-!
# The gas of loops whose invariant speaks about the memory (`AaveV3EthereumVerify.Proofs.Sym.Ways`)

`Heads.lean` follows such loops at any gas and with data of any size. Here the same invariant may also count the gas. Then a
run that starts with enough gas ends with STOP, RETURN or REVERT.

A `Way` says how the executor looks at the loops. So one proof about the turns serves both: one way for any gas, and one that
counts and has small data.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Spec

variable {p : Par} {M : Msg} {bound : Nat} {log0 : Array Log} {s : SFrame} {e e₀ : Env} {c : Cfg} {evm : Frame}
  {quiet : List OutCall → Prop} {static : Prop} {state entry : TransactionState} {substate entrySubstate : Substate}
  {whole : Script} {K : SFrame → Cfg → Prop} {Q : Goal}

/-! ## Trees -/

/-- All frames where the tree stops on purpose are fine. -/
def Tree.cuts (ok : SFrame → Bool) : Tree → Bool
  | .cut s => ok s
  | .branch _ yes no => Tree.cuts ok yes && Tree.cuts ok no
  | .read _ _ next => Tree.cuts ok next
  | .sstore _ _ next => Tree.cuts ok next
  | .tstore _ _ next => Tree.cuts ok next
  | .log _ _ next => Tree.cuts ok next
  | .call _ _ _ _ _ next => Tree.cuts ok next
  | _ => true

theorem Tree.holds.fine {ok : SFrame → Bool} : ∀ {t : Tree} {c : Cfg}, t.holds K Q M log0 e c → t.cuts ok = true →
    t.holds (fun s c => K s c ∧ ok s = true) Q M log0 e c
  | .stuck _, _, h, _ => h
  | .cut _, _, h, t => ⟨h, t⟩
  | .stop _, _, h, _ => h
  | .revert _, _, h, _ => h
  | .bad _, _, h, _ => h
  | .branch _ _ _, _, h, t =>
    have t := Bool.and_eq_true_iff.mp t
    ⟨fun yes => fine (h.1 yes) t.1, fun no => fine (h.2 no) t.2⟩
  | .read _ _ next, _, h, t => fun hr => fine (t := next) (h hr) t
  | .sstore _ _ next, _, h, t => ⟨h.1, fun live => ⟨(h.2 live).1, fine (t := next) (h.2 live).2 t⟩⟩
  | .tstore _ _ next, _, h, t => ⟨h.1, fun live => ⟨(h.2 live).1, fine (t := next) (h.2 live).2 t⟩⟩
  | .log _ _ next, _, h, t => ⟨h.1, fun live => fine (t := next) (h.2 live) t⟩
  | .call _ _ _ _ _ next, _, h, t =>
    ⟨fun oc sends is real flag reply => ⟨(h.1 oc sends is real flag reply).1,
      fine (t := next) (h.1 oc sends is real flag reply).2 t⟩, fun deep flag reply => fine (t := next) (h.2 deep flag reply) t⟩

/-- A code that does what a script says ends with STOP, RETURN or REVERT, when it does not stop early. -/
theorem Tree.holds.lasting (live : M.isStatic = false) : ∀ {t : Tree} {c : Cfg},
    t.holds K (doing static M state substate whole) M log0 e c → t.holds K (lasting quiet) M log0 e c
  | .stuck _, _, h => h
  | .cut _, _, h => h
  | .stop _, _, _ => fun _ _ none _ _ _ _ => .inl none
  | .revert _, _, _ => fun _ _ some _ _ => .inr some
  | .bad x, _, h => fun b halted some _ =>
    (h b halted some { b with state := state } (.inr ⟨x, some, some, rfl, .refl _⟩)).1
  | .branch _ _ _, _, h => ⟨fun yes => lasting live (h.1 yes), fun no => lasting live (h.2 no)⟩
  | .read _ _ next, _, h => fun hr => lasting (t := next) live (h hr)
  | .sstore _ _ next, _, h => ⟨fun no => absurd (no.symm.trans live) (by decide),
      fun yes => ⟨fun _ _ _ _ => ⟨trivial, trivial⟩, lasting (t := next) live (h.2 yes).2⟩⟩
  | .tstore _ _ next, _, h => ⟨fun no => absurd (no.symm.trans live) (by decide),
      fun yes => ⟨fun _ _ _ _ => ⟨trivial, trivial⟩, lasting (t := next) live (h.2 yes).2⟩⟩
  | .log _ _ next, _, h => ⟨fun no => absurd (no.symm.trans live) (by decide), fun yes => lasting (t := next) live (h.2 yes)⟩
  | .call _ _ _ _ _ next, _, h =>
    ⟨fun oc sends is real flag reply => ⟨fun _ _ => trivial, lasting (t := next) live (h.1 oc sends is real flag reply).2⟩,
      fun deep flag reply => lasting (t := next) live (h.2 deep flag reply)⟩

/-! ## Ways -/

/-- The code itself used at most `k` gas so far, memory apart. -/
def SoFar (M : Msg) (k g : Nat) (memory : ByteArray) (c : Cfg) : Prop :=
  M.gas ≤ g + memoryGasCost memory.size + k + uses c.done

theorem SoFar.le {k k' g : Nat} {memory : ByteArray} (h : SoFar M k g memory c) (le : k ≤ k') : SoFar M k' g memory c := by
  have h : M.gas ≤ g + memoryGasCost memory.size + k + uses c.done := h
  show M.gas ≤ g + memoryGasCost memory.size + k' + uses c.done
  omega

/-- How the executor looks at loops. -/
structure Way where
  p : Par
  /-- More facts that it may use at a head, for bounds of addresses and sizes. -/
  more : Head → Facts := fun _ => []
  /-- The gas that a head books for its jump destination. -/
  since : Nat := P
  /-- The memory has at most this many bytes at a head. -/
  top : Nat := 2 ^ 138
  /-- The gas is counted. -/
  counts : Bool := false
  /-- Then a turn from this place costs at most this much, memory and calls apart. -/
  price : Nat → Nat := fun _ => 0

namespace Way

variable {w : Way} {pcs : List Nat} {n : Nat} {I : Head.Inv}

/-- The frame just after the jump destination. -/
def frame (w : Way) (h : Head) : SFrame := { h.frame with facts := w.more h ++ h.facts, since := w.since, top := w.top }

/-- All that the code does from a head, up to the next of these places. -/
def tree (w : Way) (pcs : List Nat) (n : Nat) (h : Head) : Tree :=
  (explore w.p (fun s => pcs.any fun pc => Nat.beq pc s.pc) n (w.frame h)).bind (Head.arrive pcs (some h.nw))

/-- A frame where the executor stops is within these bounds. -/
def within (price top : Nat) (s : SFrame) : Bool := Nat.ble (s.before + s.since) price && Nat.ble s.top top

/-- A turn from this head costs no more than the price of its place. -/
def cheap (w : Way) (pcs : List Nat) (n : Nat) (h : Head) : Bool :=
  (explore w.p (fun s => pcs.any fun pc => Nat.beq pc s.pc) n (w.frame h)).cuts (within (w.price h.pc) w.top)

/-- From the head at `pc` to a later moment: the gas went down, by no more than the price. -/
def After (w : Way) (M : Msg) (pc g : Nat) (memory : ByteArray) (c : Cfg) (g' : Nat) (memory' : ByteArray) (c' : Cfg) : Prop :=
  g' < g ∧ (w.counts = true → ∀ k, SoFar M k g memory c → SoFar M (k + w.price pc) g' memory' c')

/-- The invariant holds of every real frame where the executor stops, if `now` holds of its gas and its memory. -/
def Back (M : Msg) (e : Env) (now : Nat → ByteArray → Cfg → Prop) (I : Head.Inv) (s : SFrame) (c : Cfg) : Prop :=
  ∀ g memory, now g memory c → Mem.Is M e s.mem memory → memory.size < 2 ^ 138 →
    I s.pc (s.stack.map (W.eval M e)) memory g c

/-- Some head describes this frame, and the tree from there leads back to the invariant. -/
def Goes (w : Way) (M : Msg) (Q : Goal) (log0 : Array Log) (pcs : List Nat) (n : Nat) (I : Head.Inv) (pc : Nat)
    (stack : List U256) (memory : ByteArray) (g : Nat) (c : Cfg) : Prop :=
  ∃ (h : Head) (v : Nat → U256) (b : Nat → ByteArray), (h.pc = pc ∧ 2 ≤ h.nb) ∧ (∀ k, (b k).size ≤ w.p.L.reply) ∧
    (w.counts = true → w.cheap pcs n h = true) ∧
    ∀ e, w.p.L.Hold M e → (∀ i < h.nw, e.w i = v i) → e.b 0 = memory → (∀ k, 2 ≤ k → k < h.nb → e.b k = b k) →
      h.Shows M e stack memory ∧ (w.more h).Hold M e ∧
        (w.tree pcs n h).holds (Back M e (w.After M pc g memory c) I) Q M log0 e c

/-- The way for any gas. -/
abbrev any (p : Par) : Way := { p }

/-- It is the one of `Heads.lean`. -/
theorem Goes.plain {pc g : Nat} {stack : List U256} {memory : ByteArray}
    (goes : (any p).Goes M Q log0 pcs n I pc stack memory g c) : Head.Goes p M Q log0 pcs n I pc stack memory g c := by
  obtain ⟨h, v, b, at_, sizes, -, go⟩ := goes
  refine ⟨h, v, b, at_, sizes, fun e hold hw h0 hb => ?_⟩
  obtain ⟨shows_, -, tree⟩ := go e hold hw h0 hb
  exact ⟨shows_, tree.mono fun _ _ back g' less memory is size => back g' memory ⟨less, fun h => nomatch h⟩ is size⟩

/-- A head describes the real frame, with the gas that was paid so far. -/
theorem sat {k k0 lax : Nat} {h : Head} {v : Nat → U256} {b : Nat → ByteArray} (code : w.p.Fits M)
    (all : 2 ^ 138 ≤ w.p.L.reply) (one : w.since = 1) (pc : h.pc = s.pc) (sat : Sat (w.p.after k lax) M log0 s e₀ c evm)
    (size : evm.memory.size ≤ w.top) (sizes : ∀ k, (b k).size ≤ w.p.L.reply)
    (shows_ : ∀ e, w.p.L.Hold M e → (∀ i < h.nw, e.w i = v i) → e.b 0 = evm.memory →
      (∀ k, 2 ≤ k → k < h.nb → e.b k = b k) → h.Shows M e evm.stack.val evm.memory ∧ (w.more h).Hold M e)
    (nb : 2 ≤ h.nb) (gas : 1 ≤ evm.gas) (paid : SoFar M k0 evm.gas evm.memory c) :
    Sat (w.p.after k0 (laxAfter M c.done)) M log0 (w.frame h) (h.env v b (afterDest evm)) c (afterDest evm) := by
  have old := Head.sat (p := w.p.after k lax) ⟨code.code, code.gas⟩ all pc sat sizes
    (fun e hold hw h0 hb => (shows_ e hold hw h0 hb).1) nb
  refine ⟨⟨old.fix.running, old.fix.error, old.fix.output, old.fix.message, old.fix.code, old.fix.jumps, old.fix.pc,
    old.fix.world, old.fix.logs, old.fix.fits, ?_, fun hne => ?_, size, old.fix.depth⟩, old.hold, fun e he => ?_⟩
  · show M.gas ≤ evm.gas - 1 + memoryGasCost evm.memory.size + k0 + 0 + w.since + uses c.done
    have : M.gas ≤ evm.gas + memoryGasCost evm.memory.size + k0 + uses c.done := paid
    omega
  · have := le_laxAfter (M := M) hne
    show M.gas ≤ k0 + laxAfter M c.done + 0 + _ + _ + 63
    omega
  · have val := old.val e ⟨he.w, he.b, he.hold⟩
    have here := shows_ e he.hold (fun i hi => (he.w i (Nat.lt_succ_of_lt hi)).trans (ite_eq_right (Nat.ne_of_lt hi)))
      (he.b 0 (by show 0 < h.nb; omega)) fun k h2 hk =>
        (he.b k hk).trans ((ite_eq_right (by omega)).trans (ite_eq_right (by omega)))
    exact ⟨val.stack, val.mem, val.ret, here.2.append val.facts, val.gasVars⟩

/-- Every run from one of the places ends before its gas does, if the invariant holds there. It says that at most `total` gas
was paid so far. -/
theorem lasts (code : w.p.Fits M) (all : 2 ^ 138 ≤ w.p.L.reply) (counts : w.counts = true) (one : w.since = 1)
    (room : memoryGasCost w.top < w.p.A + w.p.B) (live : M.isStatic = false) {total : Nat}
    (gas : total + w.p.A + w.p.B + 2 ^ 22 ≤ M.gas) (every : ∀ calls, quiet calls → uses calls ≤ 2 ^ 22)
    (dests : Head.dests w.p pcs = true)
    (paid : ∀ pc stack memory g c, I pc stack memory g c → ∃ k ≤ total, SoFar M k g memory c)
    (keep : ∀ pc ∈ pcs, ∀ stack memory g c, (∃ calls, quiet (c.done ++ calls)) → memory.size ≤ w.top →
      I pc stack memory g c → w.Goes M (doing static M state substate whole) log0 pcs n I pc stack memory g c) :
    ∀ (g : Nat) {k lax : Nat} {s : SFrame} {e₀ : Env} {c : Cfg} {evm : Frame}, evm.gas = g → s.pc ∈ pcs →
      Sat (w.p.after k lax) M log0 s e₀ c evm → s.top ≤ w.top → I s.pc evm.stack.val evm.memory evm.gas c →
      Lasts w.p.L bound quiet c.done evm := by
  intro g
  induction g using Nat.strongRecOn with
  | ind g ih =>
  intro k lax s e₀ c evm hg hp now low' inv
  by_cases calm : ∃ calls, quiet (c.done ++ calls)
  swap
  · exact fun _ calls _ _ _ _ hq => absurd ⟨calls, hq⟩ calm
  have gasP := code.gas
  have fits := now.fix.fits
  have size : evm.memory.size ≤ w.top := Nat.le_trans now.fix.top low'
  have cost := memoryGasCost_mono size
  obtain ⟨k2, small, spent⟩ := paid _ _ _ _ _ inv
  have spent : M.gas ≤ evm.gas + memoryGasCost evm.memory.size + k2 + uses c.done := spent
  -- The least number that is paid.
  obtain ⟨k0, hk0⟩ : ∃ k0, k0 = M.gas - (evm.gas + memoryGasCost evm.memory.size + uses c.done) := ⟨_, rfl⟩
  have here : SoFar M k0 evm.gas evm.memory c := by
    show M.gas ≤ evm.gas + memoryGasCost evm.memory.size + k0 + uses c.done
    omega
  obtain ⟨h, v, b, ⟨pc, nb⟩, sizes, cheap, goes⟩ := keep s.pc hp _ _ _ c calm size inv
  have check := List.all_eq_true.mp dests s.pc hp
  rw [Bool.and_eq_true] at check
  obtain ⟨inside, dest⟩ := check
  have at_ : At (w.p.after k lax) s .jumpdest := by
    refine ⟨Nat.le_of_ble_eq_true inside, ?_⟩
    show Op.ofByte Spec.F (UInt8.ofNat (w.p.pr.byte s.pc)) = _
    rw [Nat.eq_of_beq_eq_true dest]
    rfl
  have hstep := now.step_eq ⟨code.code, code.gas⟩ at_ (run := jumpdestStep) rfl
  rw [jumpdestStep_eq, charge_next, show GasCosts.OPCODE_JUMPDEST = 1 from rfl] at hstep
  refine Lasts.of_covers (p := w.p.after k0 (laxAfter M c.done)) (M := M) ?_ fun calls hq short => ?_
  swap
  · have short : M.gas < k0 + w.p.A + w.p.B + uses (c.done ++ calls) := short.all
    have := every _ hq
    omega
  by_cases less : evm.gas < 1
  · rw [ite_eq_left less] at hstep
    refine Covers.halt now.fix.running hstep trivial (.inl (.inl ⟨rfl, ?_, fun hne => ?_⟩))
    · show M.gas < k0 + w.p.A + w.p.B + uses c.done
      have : M.gas ≤ evm.gas + memoryGasCost evm.memory.size + k0 + uses c.done := here
      omega
    · have := le_laxAfter (M := M) hne
      show M.gas ≤ k0 + laxAfter M c.done + _ + _ + _ + 63
      omega
  rw [ite_eq_right less] at hstep
  refine Covers.next (after := afterDest evm) now.fix.running hstep (.inr trivial) trivial ?_
  have now' := Way.sat code all one pc now size sizes
    (fun e hold hw h0 hb => ⟨(goes e hold hw h0 hb).1, (goes e hold hw h0 hb).2.1⟩) nb (by omega) here
  refine explore_sound (p := w.p.after k0 (laxAfter M c.done)) ⟨code.code, code.gas⟩
    (fun s => pcs.any fun pc => Nat.beq pc s.pc) n (w.frame h)
    (fun s' e' c' => ((Head.arrive pcs (some h.nw) s').holds (Back M e' (w.After M s.pc evm.gas evm.memory c) I)
      (lasting quiet) M log0 e' c' ∧ (e'.w h.nw).toNat = evm.gas - 1) ∧ within (w.price h.pc) w.top s' = true) _ c _ now'
    (fun _ _ => trivial) (fun s' e₁ c' evm' sat'' _ known => ?_) fun e he => ?_
  · obtain ⟨⟨back, value⟩, bounds⟩ := known e₁ (.refl sat''.hold)
    obtain ⟨price, top⟩ := Bool.and_eq_true_iff.mp bounds
    have price := Nat.le_of_ble_eq_true price
    have top := Nat.le_of_ble_eq_true top
    have val := sat''.val e₁ (.refl sat''.hold)
    have fits' := sat''.fix.fits
    have spent' : M.gas ≤ evm'.gas + memoryGasCost evm'.memory.size + k0 + s'.before + s'.since + uses c'.done :=
      sat''.fix.spent
    unfold Head.arrive at back
    cases ok : ((match some h.nw with | none => true | some g => s'.gasVars.contains g) &&
        pcs.any fun pc => Nat.beq pc s'.pc) with
    | false => rw [ok] at back; exact back.elim
    | true =>
      rw [ok, Bool.cond_true] at back
      obtain ⟨ghost, place⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨pc', mem, eq⟩ := List.any_eq_true.mp place
      have less := val.gasVars _ (List.contains_iff_mem.mp ghost)
      have next : Lasts w.p.L bound quiet c'.done evm' := by
        refine ih evm'.gas (by omega) rfl (Nat.eq_of_beq_eq_true eq ▸ mem) sat'' top ?_
        rw [val.stack]
        refine back _ _ ⟨by omega, fun _ k hk => ?_⟩ val.mem (size_lt_of_gas (gas := M.gas) (by omega) gasP)
        have hk : M.gas ≤ evm.gas + memoryGasCost evm.memory.size + k + uses c.done := hk
        show M.gas ≤ evm'.gas + memoryGasCost evm'.memory.size + (k + w.price s.pc) + uses c'.done
        rw [pc] at price
        omega
      exact next.covers (p := w.p.after k0 (laxAfter M c.done))
  · have hw : ∀ i < h.nw, e.w i = v i := fun i hi =>
      (he.w i (Nat.lt_succ_of_lt hi)).trans (ite_eq_right (Nat.ne_of_lt hi))
    have value : (e.w h.nw).toNat = evm.gas - 1 := by
      rw [he.w _ (Nat.lt_succ_self _)]
      show (if h.nw = h.nw then BitVec.ofNat 256 (evm.gas - 1) else _).toNat = _
      rw [ite_eq_left rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold P at gasP; omega)]
    have tree := (goes e he.hold hw (he.b 0 (by show 0 < h.nb; omega)) fun k h2 hk =>
      (he.b k hk).trans ((ite_eq_right (by omega)).trans (ite_eq_right (by omega)))).2.2
    rw [explore_after]
    refine Tree.holds.fine ?_ (cheap counts)
    exact ((Tree.holds_bind _ _ _ _).mp (tree.lasting live)).mono fun s' c' hs' => ⟨hs', value⟩

/-- Every run from the start ends before its gas does. The executor starts with the facts `F0` and stops at the places, where
the code has used at most `first` gas. -/
theorem ends (code : w.p.Fits M) (holds : w.p.Holds M) (all : 2 ^ 138 ≤ w.p.L.reply) (counts : w.counts = true)
    (one : w.since = 1) (room : memoryGasCost w.top < w.p.A + w.p.B) (live : M.isStatic = false)
    {total first : Nat} (gas : total + w.p.A + w.p.B + 2 ^ 22 ≤ M.gas) (every : ∀ calls, quiet calls → uses calls ≤ 2 ^ 22)
    (dests : Head.dests w.p pcs = true)
    (paid : ∀ pc stack memory g c, I pc stack memory g c → ∃ k ≤ total, SoFar M k g memory c)
    (keep : ∀ pc ∈ pcs, ∀ stack memory g c, (∃ calls, quiet (c.done ++ calls)) → memory.size ≤ w.top →
      I pc stack memory g c →
        w.Goes M (doing static M state substate whole) entrySubstate.logs pcs n I pc stack memory g c)
    {m : Nat} {F0 : Facts} (hF : ∀ e, w.p.L.Hold M e → F0.Hold M e) {stops : SFrame → Bool}
    (cheap : (explore w.p stops m { facts := F0 }).cuts (within first w.top) = true)
    (tree : ∀ e, w.p.L.Hold M e → ((explore w.p stops m { facts := F0 }).bind (Head.arrive pcs none)).holds
      (Back M e (SoFar M first) I) (doing static M state substate whole) M entrySubstate.logs e (.start M entry))
    {calls : List OutCall} {last : Frame} {runChild : MessageRunner Spec.F Nat M.gas}
    (path : Path runChild (firstFrame M entry entrySubstate) calls last) (real : ∀ oc ∈ calls, RealCall w.p.L oc)
    (halted : last.running = false) (hq : quiet calls) : last.error = none ∨ last.error = some .revert := by
  have key : Lasts w.p.L M.gas quiet (Cfg.start M entry).done (firstFrame M entry entrySubstate) := by
    refine Lasts.of_covers (p := w.p.after 0 0) (M := M) ?_ fun calls hq short => ?_
    swap
    · have short : M.gas < 0 + w.p.A + w.p.B + uses ([] ++ calls) := short.all
      have := every _ hq
      rw [List.nil_append] at short
      have : uses calls ≤ 2 ^ 22 := this
      omega
    refine explore_sound (p := w.p.after 0 0) ⟨code.code, code.gas⟩ stops m { facts := F0 }
      (fun s e c => (Head.arrive pcs none s).holds (Back M e (SoFar M first) I) (lasting quiet) M entrySubstate.logs e c ∧
        within first w.top s = true) .start (.start M entry) _
      (sat_start (p := w.p.after 0 0) ⟨holds.calldata, holds.small, holds.smallCalldata⟩ hF) (fun _ _ => trivial)
      (fun s' e₁ c' evm' sat' _ known => ?_) fun e he => ?_
    · obtain ⟨back, bounds⟩ := known e₁ (.refl sat'.hold)
      obtain ⟨price, top⟩ := Bool.and_eq_true_iff.mp bounds
      have price := Nat.le_of_ble_eq_true price
      have top := Nat.le_of_ble_eq_true top
      have val := sat'.val e₁ (.refl sat'.hold)
      have fits := sat'.fix.fits
      have spent : M.gas ≤ evm'.gas + memoryGasCost evm'.memory.size + 0 + s'.before + s'.since + uses c'.done :=
        sat'.fix.spent
      unfold Head.arrive at back
      cases ok : ((match (none : Option Nat) with | none => true | some g => s'.gasVars.contains g) &&
          pcs.any fun pc => Nat.beq pc s'.pc) with
      | false => rw [ok] at back; exact back.elim
      | true =>
        rw [ok, Bool.cond_true] at back
        obtain ⟨-, place⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨pc', mem, eq⟩ := List.any_eq_true.mp place
        have next : Lasts w.p.L M.gas quiet c'.done evm' := by
          refine lasts code all counts one room live gas every dests paid keep _ rfl (Nat.eq_of_beq_eq_true eq ▸ mem)
            sat' top ?_
          rw [val.stack]
          refine back _ _ ?_ val.mem (size_lt_of_gas (gas := M.gas) (by omega) code.gas)
          show M.gas ≤ evm'.gas + memoryGasCost evm'.memory.size + first + uses c'.done
          omega
        exact next.covers (p := w.p.after 0 0)
    · rw [explore_after]
      exact Tree.holds.fine ((Tree.holds_bind _ _ _ _).mp ((tree e he.hold).lasting live)) cheap
  exact key runChild calls last path real halted hq

end Way

end AaveV3EthereumVerify.Proofs.Sym
