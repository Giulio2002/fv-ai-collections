import AaveV3EthereumVerify.Proofs.Sym.Kept
import AaveV3EthereumVerify.Proofs.Sym.Ready
import AaveV3EthereumVerify.Proofs.Sym.Same

/-!
# Loops end before the gas does (`AaveV3EthereumVerify.Proofs.Sym.Budget`)

The executor bounds the gas and the memory between two heads of loops. Here these bounds are added up over all turns. So a
run that starts with enough gas, and whose callees leave enough of it, ends with STOP, RETURN or REVERT.

* `Lasts` says this of all runs from a frame. It does not say what the run does: that is the part of the safety proofs, and
  `lively_of_lasts` puts both together.
* `lasts_of_points` is the induction over the turns. At each head of a loop, a number says what the code may still spend.
  Each turn takes from it what it costs.
* `Paced` is the usual head of a loop: a counter goes up to a limit, each turn has a largest price, and addresses go up by
  the same amount in every turn. `Paced.test` is the check that the kernel computes.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Spec

variable {p : Par} {M : Msg} {bound : Nat} {log0 : Array Log} {s : SFrame} {e e₀ : Env} {c : Cfg} {evm : Frame}
  {quiet : List OutCall → Prop} {done : List OutCall} {entry : TransactionState} {entrySubstate : Substate}

/-! ## Runs that do not stop early -/

/-- The run does not end with a failure other than REVERT, if `quiet` holds of its calls. -/
def lasting (quiet : List OutCall → Prop) : Goal where
  stop calls b := quiet calls → b.error = none ∨ b.error = some .revert
  sent _ _ := True
  wrote _ _ _ := True
  static := False

/-- This holds of every run from `evm`, which has sent the calls `done`. -/
def Lasts (L : Limits) (bound : Nat) (quiet : List OutCall → Prop) (done : List OutCall) (evm : Frame) : Prop :=
  ∀ (runChild : MessageRunner Spec.F Nat bound) calls last, Path runChild evm calls last →
    (∀ oc ∈ calls, RealCall L oc) → last.running = false → quiet (done ++ calls) →
    last.error = none ∨ last.error = some .revert

theorem Lasts.covers (h : Lasts p.L bound quiet done evm) : Covers p M bound (lasting quiet) done evm :=
  fun runChild calls last path real =>
    ⟨trivial, fun halted => .inr (h runChild calls last path real halted), fun _ _ _ => .inr trivial⟩

theorem Lasts.of_covers (h : Covers p M bound (lasting quiet) done evm)
    (enough : ∀ calls, quiet (done ++ calls) → ¬GasShort p M (done ++ calls)) : Lasts p.L bound quiet done evm := by
  intro runChild calls last path real halted hq
  rcases (h runChild calls last path real).stop halted with (⟨-, short⟩ | ⟨-, -, no⟩) | stop
  · exact absurd short (enough calls hq)
  · exact no.elim
  · exact stop hq

/-! ## The gas so far -/

/-- The same code and limits, after the code used `k` gas. -/
def Par.after (p : Par) (k lax : Nat) : Par := { p with slack := k, lax }

theorem stepTree_after (k lax : Nat) (s : SFrame) : stepTree (p.after k lax) s = stepTree p s := rfl

theorem explore_after (k lax : Nat) (stops : SFrame → Bool) :
    ∀ (n : Nat) (s : SFrame), explore (p.after k lax) stops n s = explore p stops n s
  | 0, _ => rfl
  | n + 1, s => by
    unfold explore
    rw [stepTree_after]
    congr 1
    funext s'
    congr 1
    funext s'
    rw [explore_after k lax stops n s']

/-- Once a call was sent, only the sum of all gas counts. -/
def laxAfter (M : Msg) : List OutCall → Nat
  | [] => 0
  | _ :: _ => M.gas

theorem le_laxAfter {done : List OutCall} (h : done ≠ []) : M.gas ≤ laxAfter M done := by
  cases done with
  | nil => exact absurd rfl h
  | cons _ _ => exact Nat.le_refl _

/-! ## Points -/

/-- The frame just after the head of a loop, with memory of at most `top` bytes. -/
def Point.tight (h : Point) (top : Nat) : SFrame := { h.frame with since := 1, top }

theorem Point.sat_tight {h : Point} {k lax top : Nat} (ok : h.ok = true) (code : p.Fits M) (all : 2 ^ 138 ≤ p.L.reply)
    (fit : h.fits p.L s = true) (sat : Sat (p.after k lax) M log0 s e₀ c evm)
    (given : ∀ e, (∀ i < h.count, e.w i = (h.env M (afterDest evm)).w i) → h.given.Hold M e) (gas : 1 ≤ evm.gas)
    (low : s.top ≤ top) :
    Sat (p.after (k + s.before + s.since) (laxAfter M c.done)) M log0 (h.tight top) (h.env M (afterDest evm)) c
      (afterDest evm) := by
  have old := Point.sat (p := p.after k lax) ok ⟨code.code, code.gas⟩ all fit sat given
  have spent := sat.fix.spent
  have size := sat.fix.top
  refine ⟨⟨old.fix.running, old.fix.error, old.fix.output, old.fix.message, old.fix.code, old.fix.jumps, old.fix.pc,
    old.fix.world, old.fix.logs, old.fix.fits, ?_, fun hne => ?_, Nat.le_trans size low, old.fix.depth⟩, old.hold,
    fun e he => ?_⟩
  · show M.gas ≤ evm.gas - 1 + memoryGasCost evm.memory.size + (k + s.before + s.since) + 0 + 1 + uses c.done
    have : M.gas ≤ evm.gas + memoryGasCost evm.memory.size + k + s.before + s.since + uses c.done := spent
    omega
  · have := le_laxAfter (M := M) hne
    show M.gas ≤ k + s.before + s.since + laxAfter M c.done + 0 + _ + _ + 63
    omega
  · have v := old.val e ⟨he.w, he.b, he.hold⟩
    exact ⟨v.stack, v.mem, v.ret, v.facts, v.gasVars⟩

/-- The facts of a frame, and the bounds of the addresses in its memory, hold where a run is as the frame says. -/
theorem Sat.learned (code : p.Fits M) (sat : Sat p M log0 s e₀ c evm) : (Point.learned p.L s).Hold M e₀ := by
  have v := sat.val e₀ (.refl sat.hold)
  have gasP := code.gas
  have paid := sat.fix.fits
  have size : evm.memory.size < 2 ^ 138 := size_lt_of_gas (gas := M.gas) (by omega) gasP
  exact v.facts.append (Mem.small_hold sat.hold v.facts (Nat.le_of_lt size) v.mem.within)

/-- What holds where a run comes to one of the points with the frame `s`: what the code spent since the last one, and what
it may still spend, is no more than `left`. -/
def Arrives (p : Par) (M : Msg) (hs : List Point) (I : Nat → List U256 → List OutCall → Prop)
    (still : Nat → List U256 → Nat) (top left : Nat) (e : Env) (s : SFrame) (done : List OutCall) : Prop :=
  ∃ j h, hs[j]? = some h ∧ h.fits p.L s = true ∧ s.top ≤ top ∧ 0 < s.before + s.since ∧
    s.before + s.since + still j ((h.words s.stack).map (W.eval M e)) ≤ left ∧
    I j ((h.words s.stack).map (W.eval M e)) done

/-- The executor stops at the points. -/
def Point.stops (hs : List Point) (s : SFrame) : Bool := hs.any fun h => Nat.beq h.pc s.pc

/-- What the points ask of an invariant `I`, and of a bound `still` of the gas that the code may spend from there on. -/
def Keeps (p : Par) (M : Msg) (quiet : List OutCall → Prop) (log0 : Array Log) (hs : List Point) (n top : Nat)
    (I : Nat → List U256 → List OutCall → Prop) (still : Nat → List U256 → Nat) : Prop :=
  ∀ i h, hs[i]? = some h → ∀ e c, p.L.Hold M e → (h.given ++ h.facts).Hold M e → I i (h.vars e) c.done →
    (explore p (Point.stops hs) n (h.tight top)).holds
      (fun s c' => (Point.learned p.L s).Hold M e → Arrives p M hs I still top (still i (h.vars e)) e s c'.done)
      (lasting quiet) M log0 e c

/-- Every run from one of the points ends before its gas does. `total` bounds the gas of the code up to any point, apart
from calls and memory. -/
theorem lasts_of_points {total top n : Nat} (code : p.Fits M) (all : 2 ^ 138 ≤ p.L.reply) {hs : List Point}
    (dests : Point.dests p hs = true) {I : Nat → List U256 → List OutCall → Prop} {still : Nat → List U256 → Nat}
    (gives : ∀ i h, hs[i]? = some h → ∀ e done, I i (h.vars e) done → h.given.Hold M e)
    (enough : ∀ i vars done calls k, I i vars done → k ≤ total → quiet (done ++ calls) →
      ¬GasShort (p.after k (laxAfter M done)) M (done ++ calls))
    (room : memoryGasCost top < p.A + p.B) (keeps : Keeps p M quiet log0 hs n top I still) :
    ∀ (φ k lax : Nat) {i : Nat} {h : Point} {s : SFrame} {e₀ : Env} {c : Cfg} {evm : Frame}, hs[i]? = some h →
      h.fits p.L s = true → Sat (p.after k lax) M log0 s e₀ c evm → s.top ≤ top →
      still i ((h.words s.stack).map (W.eval M e₀)) = φ → k + (s.before + s.since + φ) ≤ total →
      I i ((h.words s.stack).map (W.eval M e₀)) c.done → Lasts p.L bound quiet c.done evm := by
  intro φ
  induction φ using Nat.strongRecOn with
  | ind φ ih =>
  intro k lax i h s e₀ c evm hi fit sat low hφ budget inv
  have check := List.all_eq_true.mp dests h (List.mem_of_getElem? hi)
  rw [Bool.and_eq_true, Bool.and_eq_true] at check
  obtain ⟨ok, inside, dest⟩ := check
  have pc : h.pc = s.pc := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp fit).1
  have at_ : At (p.after k lax) s .jumpdest := by
    refine ⟨pc ▸ Nat.le_of_ble_eq_true inside, ?_⟩
    show Op.ofByte Spec.F (UInt8.ofNat (p.pr.byte s.pc)) = _
    rw [← pc, Nat.eq_of_beq_eq_true dest]
    rfl
  have hstep := sat.step_eq ⟨code.code, code.gas⟩ at_ (run := jumpdestStep) rfl
  rw [jumpdestStep_eq, charge_next, show GasCosts.OPCODE_JUMPDEST = 1 from rfl] at hstep
  have spent : M.gas ≤ evm.gas + memoryGasCost evm.memory.size + k + s.before + s.since + uses c.done := sat.fix.spent
  have size := Nat.lt_of_le_of_lt (memoryGasCost_mono (Nat.le_trans sat.fix.top low)) room
  refine Lasts.of_covers (p := p.after (k + s.before + s.since) (laxAfter M c.done)) ?_
    fun calls hq => enough i _ _ calls _ inv (by omega) hq
  by_cases less : evm.gas < 1
  · rw [ite_eq_left less] at hstep
    refine Covers.halt sat.fix.running hstep trivial (.inl (.inl ⟨rfl, ?_, fun hne => ?_⟩))
    · show M.gas < k + s.before + s.since + p.A + p.B + uses c.done
      omega
    · have := le_laxAfter (M := M) hne
      show M.gas ≤ k + s.before + s.since + laxAfter M c.done + _ + _ + _ + 63
      omega
  · rw [ite_eq_right less] at hstep
    refine Covers.next (after := afterDest evm) sat.fix.running hstep (.inr trivial) trivial ?_
    have sat' := Point.sat_tight ok code all fit sat (fun e he => gives i h hi e c.done (by rw [Point.vars_eq ok sat he]; exact inv))
      (by omega) low
    refine explore_sound (p := p.after (k + s.before + s.since) (laxAfter M c.done)) ⟨code.code, code.gas⟩
      (Point.stops hs) n (h.tight top) (fun s' e' c' => (Point.learned p.L s').Hold M e' →
        Arrives p M hs I still top φ e' s' c'.done) _ c _ sat'
      (fun _ _ => trivial) (fun s' e₁ c' evm' sat'' _ known => ?_) fun e he => ?_
    · obtain ⟨j, h', hj, fit', low', pos, cost, inv'⟩ :=
        known e₁ (.refl sat''.hold) (sat''.learned (p := p.after (k + s.before + s.since) (laxAfter M c.done)) ⟨code.code, code.gas⟩)
      have next : Lasts p.L bound quiet c'.done evm' := ih _ (by omega) _ _ hj fit' sat'' low' rfl (by omega) inv'
      exact next.covers (p := p.after (k + s.before + s.since) (laxAfter M c.done))
    · have vars := Point.vars_eq ok sat fun i hi => he.w i (Nat.lt_succ_of_lt hi)
      have tree := keeps i h hi e c he.hold (sat'.val e he).facts (by rw [vars]; exact inv)
      rw [vars, hφ] at tree
      rw [explore_after]
      exact tree

/-- The same from any frame that the executor comes to before the loops. -/
theorem lasts_from_frame {total top n m : Nat} (code : p.Fits M) (all : 2 ^ 138 ≤ p.L.reply) {hs : List Point}
    (dests : Point.dests p hs = true) {I : Nat → List U256 → List OutCall → Prop} {still : Nat → List U256 → Nat}
    (gives : ∀ i h, hs[i]? = some h → ∀ e done, I i (h.vars e) done → h.given.Hold M e)
    (enough : ∀ i vars done calls k, I i vars done → k ≤ total → quiet (done ++ calls) →
      ¬GasShort (p.after k (laxAfter M done)) M (done ++ calls))
    (room : memoryGasCost top < p.A + p.B) (keeps : Keeps p M quiet log0 hs n top I still) {stops : SFrame → Bool}
    (sat : Sat (p.after 0 0) M log0 s e₀ c evm)
    (first : ∀ e, Agree p.L M s e₀ e → (explore p stops m s).holds
      (fun s c => (Point.learned p.L s).Hold M e → Arrives p M hs I still top total e s c.done) (lasting quiet) M log0 e c)
    (plenty : ∀ calls, quiet calls → ¬GasShort (p.after 0 0) M calls) : Lasts p.L bound quiet c.done evm := by
  refine Lasts.of_covers (p := p.after 0 0) ?_ fun calls hq => plenty _ hq
  refine explore_sound (p := p.after 0 0) ⟨code.code, code.gas⟩ stops m s
    (fun s e c => (Point.learned p.L s).Hold M e → Arrives p M hs I still top total e s c.done) e₀ c _ sat (fun _ _ => trivial)
    (fun s' e₁ c' evm' sat' _ known => ?_) fun e he => by rw [explore_after]; exact first e he
  obtain ⟨j, h', hj, fit', low', -, cost, inv'⟩ :=
    known e₁ (.refl sat'.hold) (sat'.learned (p := p.after 0 0) ⟨code.code, code.gas⟩)
  have next : Lasts p.L bound quiet c'.done evm' :=
    lasts_of_points code all dests gives enough room keeps _ 0 0 hj fit' sat' low' rfl (by omega) inv'
  exact next.covers (p := p.after 0 0)

/-! ## What is known of the storage -/

/-- The executor may use more facts, if they hold whatever the unknown words are. -/
theorem Sat.more {X : Facts} (sat : Sat p M log0 s e₀ c evm) (h : ∀ e, Agree p.L M s e₀ e → X.Hold M e) :
    Sat p M log0 { s with facts := X ++ s.facts } e₀ c evm := by
  have f := sat.fix
  refine ⟨⟨f.running, f.error, f.output, f.message, f.code, f.jumps, f.pc, f.world, f.logs, f.fits, f.spent, f.spentLast,
    f.top, f.depth⟩, sat.hold, fun e he => ?_⟩
  have he : Agree p.L M s e₀ e := ⟨he.w, he.b, he.hold⟩
  have v := sat.val e he
  exact ⟨v.stack, v.mem, v.ret, (h e he).append v.facts, v.gasVars⟩

/-- What the executor may use of a word that the code reads from the state. -/
structure Known where
  /-- The code is here just after the read. -/
  pc : Nat
  read : Read
  /-- Facts about the word, when it is the variable with this number. -/
  facts : Nat → Facts

/-- The executor stops just after the read. -/
def Known.stops (k : Known) (s : SFrame) : Bool := Nat.beq k.pc s.pc

/-- The tree stops only after the read of `k`, and `next` holds of each such frame with the facts of `k`. Before this, the
code may read, write to the slots `keys` and to the transient storage, and ask with static calls. -/
def Tree.learns (k : Known) (keys : List W) (writes late : Bool) (next : SFrame → Bool) : Tree → Bool
  | .read r i (.cut s) => r.same k.read && (Nat.beq s.nw (i + 1) && next { s with facts := k.facts i ++ s.facts })
  | .read _ _ t => Tree.learns k keys writes late next t
  | .branch _ yes no => Tree.learns k keys writes late next yes && Tree.learns k keys writes late next no
  | .stop _ | .revert _ => true
  | .sstore key _ t => writes && (keys.any key.same && Tree.learns k keys writes late next t)
  | .tstore _ _ t => writes && Tree.learns k keys writes late next t
  | .call .staticcall _ _ _ _ t => late && Tree.learns k keys writes late next t
  | _ => false

theorem Tree.holds_of_learns {k : Known} {keys : List W} {writes late : Bool} {next : SFrame → Bool} {J : World → Prop}
    (live : writes = true → M.isStatic = false)
    (known : ∀ w i, J w → e.w i = k.read.value M e w → (k.facts i).Hold M e)
    (stored : ∀ w, J w → ∀ key ∈ keys, ∀ v, J (w.store (key.eval M e) v)) (kept : ∀ w k v, J w → J (w.tstore k v)) :
    ∀ {t : Tree} {c : Cfg}, J c.w → (late = false → c.done = []) → t.learns k keys writes late next = true →
      t.holds (fun s c' => (J c'.w ∧ (late = false → c'.done = [])) ∧
        next { s with facts := k.facts (s.nw - 1) ++ s.facts } = true ∧ (k.facts (s.nw - 1)).Hold M e)
        (lasting quiet) M log0 e c := by
  intro t
  induction t with
  | stuck _ => intro _ _ _ h; cases h
  | cut _ => intro _ _ _ h; cases h
  | bad _ => intro _ _ _ h; cases h
  | tstore key v next' ih =>
    intro c hJ hs h
    obtain ⟨t1, t2⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨fun static => absurd (static.symm.trans (live t1)) (by decide),
      fun _ => ⟨fun _ _ _ _ => ⟨trivial, trivial⟩, ih (kept _ _ _ hJ) hs t2⟩⟩
  | log _ _ _ _ => intro _ _ _ h; cases h
  | stop _ => intro _ _ _ _; exact fun _ _ none _ _ _ _ => .inl none
  | revert _ => intro _ _ _ _; exact fun _ _ some _ _ => .inr some
  | branch _ yes no h1 h2 =>
    intro c hJ hs h
    obtain ⟨t1, t2⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨fun _ => h1 hJ hs t1, fun _ => h2 hJ hs t2⟩
  | read r i next' ih =>
    intro c hJ hs h hr
    cases next' with
    | cut s =>
      obtain ⟨t1, t2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨t2, t3⟩ := Bool.and_eq_true_iff.mp t2
      have hi : s.nw - 1 = i := by rw [Nat.eq_of_beq_eq_true t2]; rfl
      rw [Read.eq_of_same t1] at hr
      exact ⟨⟨hJ, hs⟩, by rw [hi]; exact t3, by rw [hi]; exact known _ _ hJ hr⟩
    | _ => exact ih hJ hs h
  | sstore key v next' ih =>
    intro c hJ hs h
    obtain ⟨t1, t2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨t2, t3⟩ := Bool.and_eq_true_iff.mp t2
    obtain ⟨key', mem, same⟩ := List.any_eq_true.mp t2
    refine ⟨fun static => absurd (static.symm.trans (live t1)) (by decide), fun _ => ⟨fun _ _ _ _ => ⟨trivial, trivial⟩, ?_⟩⟩
    refine ih ?_ hs t3
    rw [W.eq_of_same same]
    exact stored _ hJ key' mem _
  | call kind dest input i k' next' ih =>
    intro c hJ hs h
    cases kind with
    | staticcall =>
      obtain ⟨t1, t2⟩ := Bool.and_eq_true_iff.mp h
      have no : late = false → False := fun h => by rw [h] at t1; cases t1
      exact ⟨fun _ _ _ _ _ _ => ⟨fun _ _ => trivial, ih hJ (fun h => (no h).elim) t2⟩,
        fun _ _ _ => ih hJ (fun h => (no h).elim) t2⟩
    | _ => cases h

/-- A run ends before its gas does, if it does so from each frame that the executor finds after the read of `k`. -/
theorem lasts_of_learns {k : Known} {keys : List W} {writes late : Bool} {next : SFrame → Bool} {J : World → Prop} {m : Nat}
    (code : p.Fits M) (live : writes = true → M.isStatic = false)
    (known : ∀ e w i, J w → e.w i = k.read.value M e w → (k.facts i).Hold M e)
    (stored : ∀ e w, J w → ∀ key ∈ keys, ∀ v, J (w.store (key.eval M e) v)) (kept : ∀ w k v, J w → J (w.tstore k v))
    (plenty : ∀ calls, quiet calls → ¬GasShort (p.after 0 0) M calls) (sat : Sat (p.after 0 0) M log0 s e₀ c evm)
    (hJ : J c.w) (sent : late = false → c.done = []) (test : (explore p k.stops m s).learns k keys writes late next = true)
    (rest : ∀ {s' : SFrame} {e₁ : Env} {c' : Cfg} {evm' : Frame}, next s' = true → J c'.w → (late = false → c'.done = []) →
      Sat (p.after 0 0) M log0 s' e₁ c' evm' → Lasts p.L bound quiet c'.done evm') : Lasts p.L bound quiet c.done evm := by
  refine Lasts.of_covers (p := p.after 0 0) ?_ fun calls hq => plenty _ hq
  refine explore_sound (p := p.after 0 0) ⟨code.code, code.gas⟩ k.stops m s (fun s e c' => (J c'.w ∧ (late = false → c'.done = [])) ∧
    next { s with facts := k.facts (s.nw - 1) ++ s.facts } = true ∧ (k.facts (s.nw - 1)).Hold M e) e₀ c _ sat
    (fun _ _ => trivial) (fun s' e₁ c' evm' sat' _ here => ?_) fun e he => ?_
  · obtain ⟨⟨hJ', sent'⟩, h, -⟩ := here e₁ (.refl sat'.hold)
    have next : Lasts p.L bound quiet c'.done evm' :=
      rest h hJ' sent' (sat'.more (p := p.after 0 0) fun e he => (here e he).2.2)
    exact next.covers (p := p.after 0 0)
  · rw [explore_after]
    exact Tree.holds_of_learns live (known e) (stored e) kept hJ sent test

/-! ## Loops with a counter -/

/-- The head of a loop with a counter that goes up to a limit. All its words use the variables of the point. -/
structure Paced where
  point : Point
  counter : W
  limit : W
  /-- The counter goes up by this much in every turn. -/
  step : Nat := 1
  /-- The limit is at most this much. -/
  most : Nat
  /-- One turn costs at most `each * step` gas, apart from calls and memory. -/
  each : Nat
  /-- And all that the code does after this loop, up to its last call and at the heads of other loops, at most this much. -/
  rest : Nat
  /-- Words that go up with the counter: each one is at most its second part, and its third part times the counter. -/
  ramps : List (W × Nat × Nat) := []
  /-- Words that never get ahead of the counter. -/
  behind : List W := []

/-- The values of the variables of a point, as the executor takes them. -/
def envOf (vars : List U256) : Env := ⟨fun i => vars.getD i 0, fun _ => .empty⟩

/-- The value of a word of a point. -/
def worth (M : Msg) (vars : List U256) (w : W) : Nat := (w.eval M (envOf vars)).toNat

namespace Paced

variable {L : Limits} {hs : List Paced} {h : Paced}

/-- What the turns so far say. The executor may use it. -/
def given (h : Paced) : Facts :=
  (.bin .gt h.limit (.lit h.most), false) :: (.bin .gt h.counter h.limit, false) :: (.bin .gt h.counter (.lit h.most), false) ::
    (h.ramps.map fun r => (.bin .gt r.1 (.lit (r.2.1 + r.2.2 * h.most)), false)) ++ h.behind.flatMap fun u =>
      [(.bin .gt u h.counter, false), (.bin .gt u h.limit, false), (.bin .gt (.bin .sub h.limit u) (.lit h.most), false),
        (.bin .gt (.bin .sub h.counter u) (.lit h.most), false)]

def head (h : Paced) : Point := { h.point with given := h.given }

/-- The words of the loop use only the variables of the point, and the numbers are small. -/
def ok (h : Paced) : Bool :=
  h.counter.closed h.head.count && (h.limit.closed h.head.count && (Nat.blt (h.most + h.step) P &&
    ((h.ramps.all fun r => r.1.closed h.head.count && Nat.blt (r.2.1 + r.2.2 * h.most) P) &&
      h.behind.all fun u => u.closed h.head.count)))

/-- What holds at the head of the loop: the counter is not above its limit, and the ramps are as the turns say. -/
structure Inside (M : Msg) (h : Paced) (vars : List U256) : Prop where
  counter : worth M vars h.counter ≤ worth M vars h.limit
  limit : worth M vars h.limit ≤ h.most
  ramps : ∀ r ∈ h.ramps, worth M vars r.1 ≤ r.2.1 + r.2.2 * worth M vars h.counter
  behind : ∀ u ∈ h.behind, worth M vars u ≤ worth M vars h.counter

/-- The same for loop number `i`. Without `late`, no call was sent before. -/
def inv (M : Msg) (late : Bool) (hs : List Paced) (i : Nat) (vars : List U256) (done : List OutCall) : Prop :=
  (late = false → done = []) ∧ ∀ h, hs[i]? = some h → Inside M h vars

/-- What the code may still spend from loop number `i` on. -/
def still (M : Msg) (hs : List Paced) (i : Nat) (vars : List U256) : Nat :=
  match hs[i]? with
  | some h => h.each * (worth M vars h.limit - worth M vars h.counter) + h.rest
  | none => 0

/-- The values of the variables of a point, in a list. -/
theorem worth_vars {w : W} (closed : w.closed h.head.count = true) : worth M (h.head.vars e) w = (w.eval M e).toNat := by
  refine congrArg BitVec.toNat (W.eval_closed (n := h.head.count) (fun i hi => ?_) closed)
  show ((List.range h.head.count).map e.w).getD i 0 = e.w i
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- The same for the frame that comes to a point. -/
theorem worth_words {w : W} (closed : w.closed h.head.count = true) :
    worth M ((h.head.words s.stack).map (W.eval M e)) w = ((w.put (h.head.word s.stack)).eval M e).toNat := by
  refine congrArg BitVec.toNat (W.eval_put (n := h.head.count) (fun i hi => ?_) closed)
  show (((List.range h.head.count).map (h.head.word s.stack)).map (W.eval M e)).getD i 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- A word that is not above another one. -/
theorem not_gt {v w : W} (h : (v.eval M e).toNat ≤ (w.eval M e).toNat) : (W.bin .gt v w).eval M e ≠ 0 ↔ false = true := by
  rw [← W.true_iff]
  exact ⟨fun h' => absurd h' (Nat.not_lt.mpr h), fun h => nomatch h⟩

theorem gives (oks : (hs.all ok) = true) {late : Bool} : ∀ i g, (hs.map head)[i]? = some g → ∀ e done,
    inv M late hs i (g.vars e) done → g.given.Hold M e := by
  rintro i g hg e done ⟨-, inside⟩
  rw [List.getElem?_map] at hg
  cases hi : hs[i]? with
  | none => rw [hi] at hg; cases hg
  | some h =>
    rw [hi] at hg
    cases hg
    have closed := List.all_eq_true.mp oks h (List.mem_of_getElem? hi)
    unfold ok at closed
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at closed
    obtain ⟨c1, c2, c3, c4, c5⟩ := closed
    have c3 : h.most + h.step < P := Nat.le_of_ble_eq_true c3
    have now := inside h hi
    have h1 := now.counter
    have h2 := now.limit
    rw [worth_vars c1, worth_vars c2] at h1
    rw [worth_vars c2] at h2
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact gt_false (by unfold P at c3; omega) h2
    rcases List.mem_cons.mp hf with rfl | hf
    · exact not_gt h1
    rcases List.mem_cons.mp hf with rfl | hf
    · exact gt_false (by unfold P at c3; omega) (Nat.le_trans h1 h2)
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hf
      obtain ⟨c5, c6⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp c4 r hr)
      have c6 : r.2.1 + r.2.2 * h.most < P := Nat.le_of_ble_eq_true c6
      have h3 := now.ramps r hr
      rw [worth_vars c5, worth_vars c1] at h3
      refine gt_false c6 (Nat.le_trans h3 (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_trans h1 h2)) _))
    · obtain ⟨u, hu, hf⟩ := List.mem_flatMap.mp hf
      have h3 := now.behind u hu
      rw [worth_vars (List.all_eq_true.mp c5 u hu), worth_vars c1] at h3
      have h4 := Nat.le_trans h3 h1
      rcases List.mem_cons.mp hf with rfl | hf
      · exact not_gt h3
      rcases List.mem_cons.mp hf with rfl | hf
      · exact not_gt h4
      have less : ∀ {w : W}, (u.eval M e).toNat ≤ (w.eval M e).toNat → (w.eval M e).toNat ≤ h.most →
          ((W.bin .sub w u).eval M e).toNat ≤ h.most := fun {w} h1 h2 => by
        have big := (w.eval M e).isLt
        show (w.eval M e - u.eval M e).toNat ≤ _
        rw [BitVec.toNat_sub]
        omega
      rcases List.mem_cons.mp hf with rfl | hf
      · exact gt_false (by unfold P at c3; omega) (less h4 h2)
      rw [List.mem_singleton.mp hf]
      exact gt_false (by unfold P at c3; omega) (less h3 (Nat.le_trans h1 h2))

/-! ### The check -/

/-- The first loop that `s` is at, with its number. -/
def find (L : Limits) (s : SFrame) : List Paced → Nat → Option (Nat × Paced)
  | [], _ => none
  | h :: hs, i => bif h.head.fits L s then some (i, h) else find L s hs (i + 1)

theorem find_spec : ∀ {hs : List Paced} {i n : Nat} {h : Paced}, find L s hs i = some (n, h) →
    i ≤ n ∧ hs[n - i]? = some h ∧ h.head.fits L s = true
  | h :: hs, i, n, h', hn => by
    unfold find at hn
    cases hf : h.head.fits L s with
    | true =>
      rw [hf] at hn
      cases hn
      exact ⟨Nat.le_refl _, by rw [Nat.sub_self]; rfl, hf⟩
    | false =>
      rw [hf] at hn
      obtain ⟨h1, h2, h3⟩ := find_spec (hs := hs) (i := i + 1) hn
      refine ⟨by omega, ?_, h3⟩
      rw [show n - i = (n - (i + 1)) + 1 by omega]
      exact h2

/-- A fact compares two words whose difference is that of the counter and its limit, less `step - 1`. -/
def below (L : Limits) (F : Facts) (h : Paced) : Bool := F.any fun f => match f with
  | (.bin .lt x y, true) => Nat.ble ((y.range L F).2 + h.step) P &&
      (W.add' h.limit x).equal (W.add' (.lit (h.step - 1)) (W.add' h.counter y))
  | _ => false

/-- The counter is below its limit, by a whole step. -/
def goes (L : Limits) (F : Facts) (h : Paced) : Bool :=
  (Nat.beq h.step 1 && ((W.bin .lt h.counter h.limit).decide L F == some true ||
    (W.bin .gt h.limit h.counter).decide L F == some true)) ||
      (((W.bin .gt h.limit (W.add' (.lit h.step) h.counter)).decide L F == some true ||
        (W.add' (.lit h.step) h.counter).le L F h.limit) || h.below L F)

/-- `a` is not above `b`: by its bounds, or since the code has compared them. -/
def notAfter (L : Limits) (F : Facts) (a b : W) : Bool := a.le L F b || (W.bin .gt a b).decide L F == some false

/-- `s` is back at this loop, for its next turn. -/
def again (L : Limits) (h : Paced) (s : SFrame) : Bool :=
  (h.counter.put (h.head.word s.stack)).equal (.add' (.lit h.step) h.counter) &&
    ((h.limit.put (h.head.word s.stack)).equal h.limit && (h.goes L (Point.learned L s) &&
      (Nat.ble (s.before + s.since) (h.each * h.step) &&
        ((h.ramps.all fun r => (r.1.put (h.head.word s.stack)).equal (.add' (.lit (r.2.2 * h.step)) r.1)) &&
          h.behind.all fun u => (u.put (h.head.word s.stack)).equal u ||
            (u.put (h.head.word s.stack)).equal (.add' (.lit h.step) u)))))

/-- `s` comes to this loop from elsewhere, where the code may still spend `left` gas. -/
def enters (L : Limits) (left : Nat) (h : Paced) (s : SFrame) : Bool :=
  notAfter L (Point.learned L s) (h.counter.put (h.head.word s.stack)) (h.limit.put (h.head.word s.stack)) &&
    ((h.limit.put (h.head.word s.stack)).le L (Point.learned L s) (.lit h.most) &&
      (Nat.ble (s.before + s.since + (h.each * h.most + h.rest)) left &&
        ((h.ramps.all fun r => (r.1.put (h.head.word s.stack)).le L (Point.learned L s) (.lit r.2.1)) &&
          h.behind.all fun u => (u.put (h.head.word s.stack)).le L (Point.learned L s)
            (h.counter.put (h.head.word s.stack)))))

/-- `s` comes to one of the loops, from the head of loop `now` or from the start. -/
def arrives (L : Limits) (hs : List Paced) (now : Option Nat) (top left : Nat) (s : SFrame) : Bool :=
  Nat.ble s.top top && (Nat.blt 0 (s.before + s.since) && match find L s hs 0 with
    | some (j, h) => (match now with
        | some i => Nat.beq i j && h.again L s
        | none => false) || h.enters L left s
    | none => false)

theorem le_lit {F : Facts} (hL : L.Hold M e) (hF : F.Hold M e) {w : W} {n : Nat} (h : w.le L F (.lit n) = true) :
    (w.eval M e).toNat ≤ n :=
  Nat.le_trans (W.le_sound hL hF h) (by
    show (BitVec.ofNat 256 n).toNat ≤ n
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_le _ _)

theorem notAfter_sound {F : Facts} (hL : L.Hold M e) (hF : F.Hold M e) {a b : W} (h : notAfter L F a b = true) :
    (a.eval M e).toNat ≤ (b.eval M e).toNat := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact W.le_sound hL hF h
  · have no := (W.decide_sound hL hF (beq_iff_eq.mp h)).not.mpr (fun h => nomatch h)
    exact Nat.le_of_not_lt fun more => no ((W.true_iff (.bin .gt a b)).mp more)

theorem below_sound {F : Facts} (hL : L.Hold M e) (hF : F.Hold M e)
    (le : (h.counter.eval M e).toNat ≤ (h.limit.eval M e).toNat) (go : h.below L F = true) :
    (h.counter.eval M e).toNat + h.step ≤ (h.limit.eval M e).toNat := by
  obtain ⟨f, mem, go⟩ := List.any_eq_true.mp go
  split at go
  · rename_i x y
    obtain ⟨small, same⟩ := Bool.and_eq_true_iff.mp go
    have small := Nat.le_of_ble_eq_true small
    have less : (x.eval M e).toNat < (y.eval M e).toNat := (W.true_iff (.bin .lt x y)).mpr ((hF _ mem).mpr rfl)
    have top := (W.range_has hL hF y).2
    have sum := congrArg BitVec.toNat (W.eq_of_equal (M := M) (e := e) same)
    rw [W.eval_add', W.eval_add', W.eval_add', W.eval_lit] at sum
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at sum
    have big := (h.limit.eval M e).isLt
    unfold P at small
    omega
  · cases go

theorem goes_sound {F : Facts} (hL : L.Hold M e) (hF : F.Hold M e) (small : h.most + h.step < P)
    (bound : (h.counter.eval M e).toNat ≤ h.most) (le : (h.counter.eval M e).toNat ≤ (h.limit.eval M e).toNat)
    (go : h.goes L F = true) : (h.counter.eval M e).toNat + h.step ≤ (h.limit.eval M e).toNat := by
  rcases Bool.or_eq_true_iff.mp go with go | go
  · obtain ⟨one, go⟩ := Bool.and_eq_true_iff.mp go
    rw [Nat.eq_of_beq_eq_true one]
    rcases Bool.or_eq_true_iff.mp go with go | go
    · exact (W.true_iff _).mpr ((W.decide_sound hL hF (beq_iff_eq.mp go)).mpr rfl)
    · exact (W.true_iff _).mpr ((W.decide_sound hL hF (beq_iff_eq.mp go)).mpr rfl)
  · have sum : ((W.add' (.lit h.step) h.counter).eval M e).toNat = h.step + (h.counter.eval M e).toNat := by
      unfold P at small
      rw [W.eval_add']
      show (BitVec.ofNat 256 h.step + h.counter.eval M e).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : h.step < 2 ^ 256)]
      exact Nat.mod_eq_of_lt (by omega)
    rcases Bool.or_eq_true_iff.mp go with go | go
    rotate_left
    · exact below_sound hL hF le go
    rcases Bool.or_eq_true_iff.mp go with go | go
    · have less : ((W.add' (.lit h.step) h.counter).eval M e).toNat < (h.limit.eval M e).toNat :=
        (W.true_iff _).mpr ((W.decide_sound hL hF (beq_iff_eq.mp go)).mpr rfl)
      omega
    · have le := W.le_sound hL hF go
      omega

/-- A word that went up by `n`. -/
theorem toNat_up {v w : W} {n : Nat} (h : v.equal (.add' (.lit n) w) = true) :
    (v.eval M e).toNat ≤ (w.eval M e).toNat + n := by
  rw [W.eq_of_equal h, W.eval_add']
  show (BitVec.ofNat 256 n + _).toNat ≤ _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 := Nat.mod_le (n % 2 ^ 256 + (w.eval M e).toNat) (2 ^ 256)
  have h2 := Nat.mod_le n (2 ^ 256)
  omega

/-- What the check says at the head of a loop. `left` is what the code may spend in loop `now`, or from the start on. -/
theorem arrives_sound {late : Bool} (oks : (hs.all ok) = true) {now : Option Nat} {top rest left : Nat}
    (hL : p.L.Hold M e) (hF : (Point.learned p.L s).Hold M e) (test : arrives p.L hs now top rest s = true)
    (least : rest ≤ left)
    (turn : ∀ i h, now = some i → hs[i]? = some h → (h.counter.eval M e).toNat ≤ (h.limit.eval M e).toNat ∧
      (h.limit.eval M e).toNat ≤ h.most ∧ (∀ r ∈ h.ramps, (r.1.eval M e).toNat ≤ r.2.1 + r.2.2 * (h.counter.eval M e).toNat) ∧
      (∀ u ∈ h.behind, (u.eval M e).toNat ≤ (h.counter.eval M e).toNat) ∧
      left = h.each * ((h.limit.eval M e).toNat - (h.counter.eval M e).toNat) + h.rest)
    (sent : late = false → done = []) :
    Arrives p M (hs.map head) (inv M late hs) (still M hs) top left e s done := by
  unfold arrives at test
  rw [Bool.and_eq_true, Bool.and_eq_true] at test
  obtain ⟨low, pos, test⟩ := test
  have low := Nat.le_of_ble_eq_true low
  have pos : 0 < s.before + s.since := Nat.le_of_ble_eq_true pos
  cases hf : find p.L s hs 0 with
  | none => rw [hf] at test; cases test
  | some found =>
    obtain ⟨j, h⟩ := found
    rw [hf] at test
    obtain ⟨-, hj, fit⟩ := find_spec hf
    rw [Nat.sub_zero] at hj
    have closed := List.all_eq_true.mp oks h (List.mem_of_getElem? hj)
    unfold ok at closed
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at closed
    obtain ⟨c1, c2, c3, c4, c5⟩ := closed
    have c3 : h.most + h.step < P := Nat.le_of_ble_eq_true c3
    have hj' : (hs.map head)[j]? = some h.head := by rw [List.getElem?_map, hj]; rfl
    have counter := worth_words (M := M) (e := e) (s := s) c1
    have limit := worth_words (M := M) (e := e) (s := s) c2
    have ramp : ∀ r ∈ h.ramps, worth M ((h.head.words s.stack).map (W.eval M e)) r.1 =
        ((r.1.put (h.head.word s.stack)).eval M e).toNat := fun r hr =>
      worth_words (Bool.and_eq_true_iff.mp (List.all_eq_true.mp c4 r hr)).1
    have slow : ∀ u ∈ h.behind, worth M ((h.head.words s.stack).map (W.eval M e)) u =
        ((u.put (h.head.word s.stack)).eval M e).toNat := fun u hu => worth_words (List.all_eq_true.mp c5 u hu)
    have here : ∀ {vars}, still M hs j vars = h.each * (worth M vars h.limit - worth M vars h.counter) + h.rest := by
      intro vars
      unfold still
      rw [hj]
    rcases Bool.or_eq_true_iff.mp test with test | test
    · -- One more turn.
      cases now with
      | none => cases test
      | some i =>
        obtain ⟨same, back⟩ := Bool.and_eq_true_iff.mp test
        obtain rfl := Nat.eq_of_beq_eq_true same
        obtain ⟨t1, t2, t3, t5, t4⟩ := turn i h rfl hj
        unfold again at back
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at back
        obtain ⟨b1, b2, b3, b4, b5, b6⟩ := back
        have b4 := Nat.le_of_ble_eq_true b4
        have up := goes_sound hL hF c3 (Nat.le_trans t1 t2) t1 b3
        have next : ((h.counter.put (h.head.word s.stack)).eval M e).toNat = (h.counter.eval M e).toNat + h.step := by
          have big := (h.limit.eval M e).isLt
          rw [W.eq_of_equal b1, W.eval_add']
          show (BitVec.ofNat 256 h.step + _).toNat = _
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : h.step < 2 ^ 256), Nat.add_comm]
          exact Nat.mod_eq_of_lt (by omega)
        have end_ : ((h.limit.put (h.head.word s.stack)).eval M e).toNat = (h.limit.eval M e).toNat :=
          congrArg BitVec.toNat (W.eq_of_equal b2)
        refine ⟨i, h.head, hj', fit, low, pos, ?_, sent, fun h' hh => ?_⟩
        · rw [here, counter, limit, next, end_, t4]
          have split : h.each * ((h.limit.eval M e).toNat - (h.counter.eval M e).toNat) =
              h.each * ((h.limit.eval M e).toNat - ((h.counter.eval M e).toNat + h.step)) + h.each * h.step := by
            rw [← Nat.mul_add]
            congr 1
            omega
          omega
        · rw [hj] at hh
          cases hh
          refine ⟨by rw [counter, limit, next, end_]; exact up, by rw [limit, end_]; exact t2, fun r hr => ?_, fun u hu => ?_⟩
          · rw [ramp r hr, counter, next, Nat.mul_add, ← Nat.add_assoc]
            exact Nat.le_trans (toNat_up (List.all_eq_true.mp b5 r hr)) (Nat.add_le_add_right (t3 r hr) _)
          · rw [slow u hu, counter, next]
            have old := t5 u hu
            rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp b6 u hu) with same | more
            · rw [W.eq_of_equal same]
              exact Nat.le_trans old (Nat.le_add_right _ _)
            · exact Nat.le_trans (toNat_up more) (Nat.add_le_add_right old _)
    · -- The first turn.
      unfold enters at test
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at test
      obtain ⟨b1, b2, b3, b4, b5⟩ := test
      have b1 := notAfter_sound hL hF b1
      have b2 := le_lit hL hF b2
      have b3 := Nat.le_of_ble_eq_true b3
      refine ⟨j, h.head, hj', fit, low, pos, ?_, sent, fun h' hh => ?_⟩
      · rw [here, counter, limit]
        have := Nat.mul_le_mul_left h.each (Nat.le_trans (Nat.sub_le _ ((h.counter.put (h.head.word s.stack)).eval M e).toNat) b2)
        omega
      · rw [hj] at hh
        cases hh
        refine ⟨by rw [counter, limit]; exact b1, by rw [limit]; exact b2, fun r hr => ?_, fun u hu => ?_⟩
        · rw [ramp r hr]
          exact Nat.le_trans (le_lit hL hF (List.all_eq_true.mp b4 r hr)) (Nat.le_add_right _ _)
        · rw [slow u hu, counter]
          exact W.le_sound hL hF (List.all_eq_true.mp b5 u hu)

end Paced

/-! ## The check of a whole tree -/

/-- The tree has no dead end and no failure other than REVERT. It writes only if `writes` allows it. Where the executor
stops, `ok` holds: its first argument says whether a call was sent before. -/
def Tree.lasts (ok : Bool → SFrame → Bool) (writes : Bool) : Bool → Tree → Bool
  | _, .stuck _ => false
  | sent, .cut s => ok sent s
  | _, .stop _ => true
  | _, .revert _ => true
  | _, .bad _ => false
  | sent, .branch _ yes no => Tree.lasts ok writes sent yes && Tree.lasts ok writes sent no
  | sent, .read _ _ next => Tree.lasts ok writes sent next
  | sent, .sstore _ _ next => writes && Tree.lasts ok writes sent next
  | sent, .tstore _ _ next => writes && Tree.lasts ok writes sent next
  | sent, .log _ _ next => writes && Tree.lasts ok writes sent next
  | _, .call _ _ _ _ _ next => Tree.lasts ok writes true next

theorem Tree.holds_of_lasts {ok : Bool → SFrame → Bool} {writes : Bool} {K : SFrame → Cfg → Prop}
    (live : writes = true → M.isStatic = false) : ∀ {t : Tree} {sent : Bool} {c : Cfg},
      Tree.lasts ok writes sent t = true →
      (∀ s sent' c', ok sent' s = true → (sent' = false → sent = false ∧ c'.done = c.done) → K s c') →
      t.holds K (lasting quiet) M log0 e c
  | .stuck _, _, _, h, _ => nomatch h
  | .cut s, sent, c, h, hK => hK s sent c h fun h => ⟨h, rfl⟩
  | .stop _, _, _, _, _ => fun _ _ none _ _ _ _ => .inl none
  | .revert _, _, _, _, _ => fun _ _ some _ _ => .inr some
  | .bad _, _, _, h, _ => nomatch h
  | .branch _ yes no, _, _, h, hK => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨fun _ => holds_of_lasts live h1 hK, fun _ => holds_of_lasts live h2 hK⟩
  | .read _ _ next, _, _, h, hK => fun _ => holds_of_lasts (t := next) live h hK
  | .sstore _ _ next, _, _, h, hK => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨fun static => absurd (static.symm.trans (live h1)) (by decide),
      fun _ => ⟨fun _ _ _ _ => ⟨trivial, trivial⟩, holds_of_lasts (t := next) live h2 hK⟩⟩
  | .tstore _ _ next, _, _, h, hK => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨fun static => absurd (static.symm.trans (live h1)) (by decide),
      fun _ => ⟨fun _ _ _ _ => ⟨trivial, trivial⟩, holds_of_lasts (t := next) live h2 hK⟩⟩
  | .log _ _ next, _, _, h, hK => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨fun static => absurd (static.symm.trans (live h1)) (by decide), fun _ => holds_of_lasts (t := next) live h2 hK⟩
  | .call _ _ _ _ _ next, _, _, h, hK =>
    ⟨fun _ _ _ _ _ _ => ⟨fun _ _ => trivial, holds_of_lasts (t := next) live h
      fun s sent' c' good none => hK s sent' c' good fun h => nomatch (none h).1⟩,
      fun _ _ _ => holds_of_lasts (t := next) live h
        fun s sent' c' good none => hK s sent' c' good fun h => nomatch (none h).1⟩

/-- Gas that is enough for the code and for callees that leave enough of it. With `late`, all callees leave enough. -/
theorem not_short {late : Bool} {total k : Nat} (most : ∀ calls, quiet calls → uses calls.dropLast ≤ 2 ^ 22)
    (every : late = true → ∀ calls, quiet calls → uses calls ≤ 2 ^ 22)
    (gas : total + p.A + (bif late then p.B else 64 * p.B + 64) + 2 ^ 22 ≤ M.gas) (none : late = false → done = [])
    (hk : k ≤ total) {calls : List OutCall} (hq : quiet (done ++ calls)) :
    ¬GasShort (p.after k (laxAfter M done)) M (done ++ calls) := by
  rintro ⟨h1, h2⟩
  have h1 : M.gas < k + p.A + p.B + uses (done ++ calls) := h1
  have h2 : done ++ calls ≠ [] →
    M.gas ≤ k + laxAfter M done + p.A + uses (done ++ calls).dropLast + 64 * p.B + 63 := h2
  cases late with
  | true =>
    have gas : total + p.A + p.B + 2 ^ 22 ≤ M.gas := gas
    have := every rfl _ hq
    omega
  | false =>
    have gas : total + p.A + (64 * p.B + 64) + 2 ^ 22 ≤ M.gas := gas
    have := most _ hq
    obtain rfl := none rfl
    have h2 : calls ≠ [] → M.gas ≤ k + 0 + p.A + uses calls.dropLast + 64 * p.B + 63 := h2
    rw [List.nil_append] at this h1
    cases calls with
    | nil =>
      have : uses [] = 0 := rfl
      omega
    | cons _ _ =>
      have := h2 (List.cons_ne_nil _ _)
      omega

namespace Paced

variable {hs : List Paced} {total top n m : Nat} {writes late : Bool} {F0 : Facts}

/-- The heads are jump destinations, and their words use their variables only. -/
def made (p : Par) (hs : List Paced) : Bool := Point.dests p (hs.map head) && hs.all ok

/-- The code from the frame `s`, before the loops. It may spend `total` gas up to its last call or its end. -/
def fromTest (p : Par) (hs : List Paced) (m total top : Nat) (writes late : Bool) (s : SFrame) : Bool :=
  Tree.lasts (fun sent s => (late || !sent) && arrives p.L hs none top total s) writes false
    (explore p (Point.stops (hs.map head)) m s)

/-- The same, when the executor may use what is known of the words that the code reads. It stops after each of these reads,
in their order, and goes on with the new facts. Before the last one the code may write to the slots `keys`. -/
def learnTest (p : Par) (hs : List Paced) (m total top : Nat) (writes late : Bool) (keys : List W) : List Known → SFrame → Bool
  | [], s => fromTest p hs m total top writes late s
  | k :: ks, s => (explore p k.stops m s).learns k keys writes late (learnTest p hs m total top writes late keys ks)

/-- The code from its start, with the facts `F0`. -/
def startTest (p : Par) (hs : List Paced) (m total top : Nat) (writes late : Bool) (F0 : Facts) : Bool :=
  fromTest p hs m total top writes late { facts := F0 }

/-- The code from the head of loop number `i`. -/
def turnTest (p : Par) (hs : List Paced) (n top : Nat) (writes late : Bool) (i : Nat) : Bool :=
  match hs[i]? with
  | some h => Tree.lasts (fun sent s => (late || !sent) && arrives p.L hs (some i) top h.rest s) writes false
      (explore p (Point.stops (hs.map head)) n (h.head.tight top))
  | none => true

theorem keeps_of_tests (made : made p hs = true) (live : writes = true → M.isStatic = false)
    (tests : ∀ i < hs.length, turnTest p hs n top writes late i = true) :
    Keeps p M quiet log0 (hs.map head) n top (inv M late hs) (still M hs) := by
  intro i g hg e c hL _ now
  rw [List.getElem?_map] at hg
  cases hi : hs[i]? with
  | none => rw [hi] at hg; cases hg
  | some h =>
    rw [hi] at hg
    cases hg
    have oks := (Bool.and_eq_true_iff.mp made).2
    have closed := List.all_eq_true.mp oks h (List.mem_of_getElem? hi)
    unfold ok at closed
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at closed
    obtain ⟨c1, c2, -, c4, c5⟩ := closed
    have test := tests i (List.getElem?_eq_some_iff.mp hi).1
    unfold turnTest at test
    rw [hi] at test
    have inside := now.2 h hi
    have h1 := inside.counter
    have h2 := inside.limit
    have left : still M hs i (h.head.vars e) = h.each * ((h.limit.eval M e).toNat - (h.counter.eval M e).toNat) + h.rest := by
      unfold still
      rw [hi]
      show h.each * (worth M _ _ - worth M _ _) + h.rest = _
      rw [worth_vars c1, worth_vars c2]
    rw [worth_vars c1, worth_vars c2] at h1
    rw [worth_vars c2] at h2
    refine Tree.holds_of_lasts live test fun s sent c' good none hF => ?_
    obtain ⟨early, good⟩ := Bool.and_eq_true_iff.mp good
    refine arrives_sound oks hL hF good (left ▸ Nat.le_add_left _ _) (fun i' h' e1 e2 => ?_) fun hl => ?_
    · cases e1
      rw [hi] at e2
      cases e2
      refine ⟨h1, h2, fun r hr => ?_, fun u hu => ?_, left⟩
      · have := inside.ramps r hr
        rwa [worth_vars (Bool.and_eq_true_iff.mp (List.all_eq_true.mp c4 r hr)).1, worth_vars c1] at this
      · have := inside.behind u hu
        rwa [worth_vars (List.all_eq_true.mp c5 u hu), worth_vars c1] at this
    · rw [hl, Bool.false_or, Bool.not_eq_true'] at early
      rw [(none early).2]
      exact now.1 hl

/-- What does not depend on where the executor starts. -/
structure Loops (p : Par) (M : Msg) (quiet : List OutCall → Prop) (hs : List Paced) (n total top : Nat) (writes late : Bool) :
    Prop where
  code : p.Fits M
  all : 2 ^ 138 ≤ p.L.reply
  made : made p hs = true
  live : writes = true → M.isStatic = false
  turns : ∀ i < hs.length, turnTest p hs n top writes late i = true
  room : memoryGasCost top < p.A + p.B
  most : ∀ calls, quiet calls → uses calls.dropLast ≤ 2 ^ 22
  every : late = true → ∀ calls, quiet calls → uses calls ≤ 2 ^ 22
  gas : total + p.A + (bif late then p.B else 64 * p.B + 64) + 2 ^ 22 ≤ M.gas

theorem Loops.plenty (h : Loops p M quiet hs n total top writes late) :
    ∀ calls, quiet calls → ¬GasShort (p.after 0 0) M calls :=
  fun _ hq => not_short (done := []) h.most h.every h.gas (fun _ => rfl) (Nat.zero_le _) hq

theorem lasts_of_fromTest (h : Loops p M quiet hs n total top writes late) (sat : Sat (p.after 0 0) M log0 s e₀ c evm)
    (sent : late = false → c.done = []) (test : fromTest p hs m total top writes late s = true) :
    Lasts p.L bound quiet c.done evm := by
  have oks := (Bool.and_eq_true_iff.mp h.made).2
  refine lasts_from_frame (m := m) (stops := Point.stops (hs.map head)) h.code h.all (Bool.and_eq_true_iff.mp h.made).1 (gives oks)
    (fun _ _ _ _ _ now hk hq => not_short h.most h.every h.gas now.1 hk hq) h.room
    (keeps_of_tests h.made h.live h.turns) sat (fun e he => ?_) h.plenty
  refine Tree.holds_of_lasts h.live test fun s sent' c' good none hF => ?_
  obtain ⟨early, good⟩ := Bool.and_eq_true_iff.mp good
  refine arrives_sound oks he.hold hF good (Nat.le_refl _) (fun _ _ h => nomatch h) fun hl => ?_
  rw [hl, Bool.false_or, Bool.not_eq_true'] at early
  exact (none early).2.trans (sent hl)

theorem lasts_of_learnTest {keys : List W} {J : World → Prop} (h : Loops p M quiet hs n total top writes late)
    (stored : ∀ e w, J w → ∀ key ∈ keys, ∀ v, J (w.store (key.eval M e) v)) (kept : ∀ w k v, J w → J (w.tstore k v)) :
    ∀ {ks : List Known} {s : SFrame} {e₀ : Env} {c : Cfg} {evm : Frame},
      (∀ k ∈ ks, ∀ e w i, J w → e.w i = k.read.value M e w → (k.facts i).Hold M e) →
      Sat (p.after 0 0) M log0 s e₀ c evm → J c.w → (late = false → c.done = []) →
      learnTest p hs m total top writes late keys ks s = true → Lasts p.L bound quiet c.done evm
  | [], _, _, _, _, _, sat, _, sent, test => lasts_of_fromTest h sat sent test
  | k :: _, _, _, _, _, known, sat, hJ, sent, test =>
    lasts_of_learns h.code h.live (known k List.mem_cons_self) stored kept h.plenty sat hJ sent test
      fun test' hJ' sent' sat' => lasts_of_learnTest h stored kept (fun k' hk => known k' (List.mem_cons_of_mem _ hk)) sat' hJ'
        sent' test'

/-- A run ends before its gas does, when the executor finds so from the start and from the heads of the loops. -/
theorem ends_of_test {keys : List W} {J : World → Prop} {ks : List Known} (h : Loops p M quiet hs n total top writes late)
    (holds : p.Holds M) (stored : ∀ e w, J w → ∀ key ∈ keys, ∀ v, J (w.store (key.eval M e) v))
    (kept : ∀ w k v, J w → J (w.tstore k v))
    (known : ∀ k ∈ ks, ∀ e w i, J w → e.w i = k.read.value M e w → (k.facts i).Hold M e) (hJ : J (.of entry M.currentTarget))
    (hF : ∀ e, p.L.Hold M e → F0.Hold M e)
    (test : learnTest p hs m total top writes late keys ks { facts := F0 } = true)
    {calls : List OutCall} {last : Frame} {runChild : MessageRunner Spec.F Nat M.gas}
    (path : Path runChild (firstFrame M entry entrySubstate) calls last) (real : ∀ oc ∈ calls, RealCall p.L oc)
    (halted : last.running = false) (hq : quiet calls) : last.error = none ∨ last.error = some .revert :=
  lasts_of_learnTest (c := .start M entry) h stored kept known
    (sat_start (p := p.after 0 0) ⟨holds.calldata, holds.small, holds.smallCalldata⟩ hF) hJ (fun _ => rfl) test runChild calls
    last path real halted hq

end Paced

/-! ## Liveness from safety -/

/-- A run that does what the script says, and that does not stop early, gets to the end of the script. -/
theorem lively_of_lasts {α : Type} {modest : List OutCall → Prop} {code : ByteArray} {covers : α → Msg → World → Prop}
    {script : α → Msg → World → Script}
    (safe : ∀ (request : α) (M : Msg) (state entry : TransactionState) (substate entrySubstate : Substate) (ended : Frame),
      CallOf code M → Entered Spec.F M state substate entry entrySubstate →
      covers request M (.of entry M.currentTarget) → Completed M state substate ended →
      ∃ calls, Runs M state substate entry calls ended ∧
        Follows M state substate ended (script request M (.of entry M.currentTarget)) calls)
    (h : ∀ (request : α) (M : Msg) (state entry : TransactionState) (substate entrySubstate : Substate),
      CallOf code M → 14500000 ≤ M.gas → M.calldata.size ≤ 2 ^ 16 →
      Entered Spec.F M state substate entry entrySubstate →
      covers request M (.of entry M.currentTarget) → ∀ calls last,
      Path (processRunner Spec.F M.gas) (firstFrame M entry entrySubstate) calls last → last.running = false →
      modest calls → last.error = none ∨ last.error = some .revert) :
    Lively 14500000 modest code covers script := by
  intro request M state entry substate entrySubstate ended call enough small entered hc completed
  obtain ⟨calls, runs, follows⟩ := safe request M state entry substate entrySubstate ended call entered hc completed
  refine ⟨calls, runs, fun modest => ?_⟩
  obtain ⟨entrySubstate', stopped, entered', path, halted, rolled⟩ := runs
  obtain ⟨-, rfl⟩ := entered.unique entered'
  have why := h request M state entry substate _ call enough small entered hc calls stopped path halted modest
  have same : ended.error = stopped.error := by
    rw [rolled]
    unfold rollbackOnError
    split <;> rfl
  exact ⟨same ▸ why, follows⟩

end AaveV3EthereumVerify.Proofs.Sym
