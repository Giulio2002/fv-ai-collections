import AaveV3EthereumVerify.Proofs.Sym.Check

/-!
# Loops that keep what memory holds (`AaveV3EthereumVerify.Proofs.Sym.Kept`)

A `Place` forgets the memory. A `Point` keeps some of it: it describes the words of the stack at a loop, some facts
about them, and some writes to memory that are still there. Its words may use the words of the stack and more words
that are computed from them, such as the address of a buffer.

A point can also name ranges of memory, such as the elements that the loop has written so far. Their bytes are
unknown at the point, but each arrival says what they are (`SFrame.out`), so that an invariant can speak about them.

Whenever the executor comes to the point, `Point.fits` checks all this again. So the tree from the point may use it, and
it holds in every turn.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Spec

variable {p : Par} {M : Msg} {bound : Nat} {Q : Goal} {log0 : Array Log} {s : SFrame} {e e₀ : Env} {c : Cfg}
  {evm : Frame} {L : Limits} {F : Facts}

/-! ## Words for variables -/

/-- `w` with the word `v i` in the place of variable `i`. -/
def W.put (v : Nat → W) : W → W
  | .lit n => .lit n
  | .var i => v i
  | .env x => .env x
  | .un f a => W.un' f (a.put v)
  | .bin f a b => W.bin' f (a.put v) (b.put v)
  | .cdload a => .cdload (a.put v)
  | .rsize k => .rsize k
  | .rload k a => .rload k (a.put v)
  | .hash1 a => .hash1 (a.put v)
  | .hash2 a b => .hash2 (a.put v) (b.put v)

/-- `w` has only variables below `n`, and no return data. -/
def W.closed (n : Nat) : W → Bool
  | .lit _ | .env _ => true
  | .var i => Nat.blt i n
  | .un _ a | .cdload a | .hash1 a => a.closed n
  | .bin _ a b | .hash2 a b => a.closed n && b.closed n
  | .rsize _ | .rload _ _ => false

theorem W.eval_put {v : Nat → W} {n : Nat} (h : ∀ i < n, e.w i = (v i).eval M e₀) :
    ∀ {w : W}, w.closed n = true → w.eval M e = (w.put v).eval M e₀
  | .lit _, _ => rfl
  | .var i, hc => h i (Nat.le_of_ble_eq_true hc)
  | .env _, _ => rfl
  | .un f a, hc => by
    show f.fn _ = (W.un' f _).eval M e₀
    rw [W.eval_un', eval_put h (w := a) hc]
  | .bin f a b, hc => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
    show f.fn _ _ = (W.bin' f _ _).eval M e₀
    rw [W.eval_bin', eval_put h h1, eval_put h h2]
  | .cdload a, hc => by
    show loadWord _ (a.eval M e).toNat 32 = loadWord _ ((a.put v).eval M e₀).toNat 32
    rw [eval_put h (w := a) hc]
  | .rsize _, hc => nomatch hc
  | .rload _ _, hc => nomatch hc
  | .hash1 a, hc => by
    show keccak (wordBytes (a.eval M e)) = keccak (wordBytes ((a.put v).eval M e₀))
    rw [eval_put h (w := a) hc]
  | .hash2 a b, hc => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
    show keccak (wordBytes (a.eval M e) ++ wordBytes (b.eval M e)) =
      keccak (wordBytes ((a.put v).eval M e₀) ++ wordBytes ((b.put v).eval M e₀))
    rw [eval_put h h1, eval_put h h2]

/-- Only the variables of a closed word matter. -/
theorem W.eval_closed {n : Nat} (h : ∀ i < n, e.w i = e₀.w i) : ∀ {w : W}, w.closed n = true → w.eval M e = w.eval M e₀
  | .lit _, _ => rfl
  | .var i, hc => h i (Nat.le_of_ble_eq_true hc)
  | .env _, _ => rfl
  | .un f a, hc => congrArg f.fn (eval_closed h (w := a) hc)
  | .bin f a b, hc => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
    show f.fn _ _ = f.fn _ _
    rw [eval_closed h h1, eval_closed h h2]
  | .cdload a, hc => congrArg (fun x : U256 => loadWord M.calldata x.toNat 32) (eval_closed h (w := a) hc)
  | .rsize _, hc => nomatch hc
  | .rload _ _, hc => nomatch hc
  | .hash1 a, hc => congrArg (fun x : U256 => keccak (wordBytes x)) (eval_closed h (w := a) hc)
  | .hash2 a b, hc => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
    show keccak (wordBytes _ ++ wordBytes _) = keccak (wordBytes _ ++ wordBytes _)
    rw [eval_closed h h1, eval_closed h h2]

/-- The words have the same value: they are the same, or their difference is the number 0, or they are sums of the same
parts. -/
def W.equal (a b : W) : Bool :=
  a.same b || ((W.sub' a b).same (.lit 0) || match W.gap a b with
    | some d => d.same (.lit 0)
    | none => false)

theorem W.eq_of_equal {a b : W} (h : a.equal b = true) : a.eval M e = b.eval M e := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [W.eq_of_same h]
  rcases Bool.or_eq_true_iff.mp h with h | h
  rotate_left
  · split at h
    · rename_i d hd
      rw [W.eval_gap hd, W.eq_of_same h]
      exact (BitVec.zero_add _).symm
    · cases h
  · have := W.eval_sub' (M := M) (e := e) a b
    rw [W.eq_of_same h] at this
    have zero : a.eval M e - b.eval M e = 0 := this.symm
    have sum := BitVec.sub_add_cancel (a.eval M e) (b.eval M e)
    rw [zero] at sum
    exact sum.symm.trans (BitVec.zero_add _)

/-! ## Writes that are still there -/

/-- What a write puts into memory, with words for the variables. -/
def Chunk.put (v : Nat → W) : Chunk → Chunk
  | .word w => .word (w.put v)
  | .data src a n => .data src (a.put v) (n.put v)
  | .out k n => .out k (n.put v)

/-- Only variables below `n`, and no return data. -/
def Chunk.closed (n : Nat) : Chunk → Bool
  | .word w => w.closed n
  | .data src a k => (match src with | .ret _ => false | _ => true) && (a.closed n && k.closed n)
  | .out _ _ => false

/-- Both writes put the same bytes. -/
def Chunk.equal : Chunk → Chunk → Bool
  | .word a, .word b => a.equal b
  | .data s a n, .data t b m => decide (s = t) && (a.equal b && n.equal m)
  | _, _ => false

theorem Chunk.eq_of_equal {c d : Chunk} (h : c.equal d = true) :
    c.size M e = d.size M e ∧ ∀ j, c.byte M e j = d.byte M e j := by
  unfold Chunk.equal at h
  split at h
  · refine ⟨rfl, fun j => ?_⟩
    show byteAtOrZero (wordBytes _) j = byteAtOrZero (wordBytes _) j
    rw [W.eq_of_equal h]
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h2
    obtain rfl := of_decide_eq_true h1
    refine ⟨?_, fun j => ?_⟩
    · show (W.eval M e _).toNat = (W.eval M e _).toNat
      rw [W.eq_of_equal h3]
    · show byteAtOrZero _ ((W.eval M e _).toNat + j) = byteAtOrZero _ ((W.eval M e _).toNat + j)
      rw [W.eq_of_equal h2]
  · cases h

theorem Chunk.eval_put {v : Nat → W} {n : Nat} (h : ∀ i < n, e.w i = (v i).eval M e₀) {c : Chunk}
    (hc : c.closed n = true) : c.size M e = (c.put v).size M e₀ ∧ ∀ j, c.byte M e j = (c.put v).byte M e₀ j := by
  cases c with
  | word w =>
    refine ⟨rfl, fun j => ?_⟩
    show byteAtOrZero (wordBytes _) j = byteAtOrZero (wordBytes _) j
    rw [W.eval_put h (w := w) hc]
  | data src a k =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h2
    refine ⟨?_, fun j => ?_⟩
    · show (k.eval M e).toNat = ((k.put v).eval M e₀).toNat
      rw [W.eval_put h h3]
    · show byteAtOrZero (src.bytes M e) ((a.eval M e).toNat + j) =
        byteAtOrZero (src.bytes M e₀) (((a.put v).eval M e₀).toNat + j)
      rw [W.eval_put h h2]
      cases src with
      | ret _ => cases h1
      | _ => rfl
  | out _ _ => cases hc

/-- The writes have no byte in common. -/
def apart (L : Limits) (F : Facts) (x y : W × Chunk) : Bool :=
  match x.2.len L F, y.2.len L F with
  | some n, some m => (W.add' x.1 n).le L F y.1 || (W.add' y.1 m).le L F x.1
  | _, _ => false

/-- The write covers byte `i`. -/
def Covered (M : Msg) (e : Env) (i : Nat) (x : W × Chunk) : Prop :=
  (x.1.eval M e).toNat ≤ i ∧ i < (x.1.eval M e).toNat + x.2.size M e

instance (M : Msg) (e : Env) (i : Nat) (x : W × Chunk) : Decidable (Covered M e i x) := instDecidableAnd

theorem apart_sound (hL : L.Hold M e) (hF : F.Hold M e) {S : Nat} (hS : S < 2 ^ 255) {x y : W × Chunk}
    (hx : Mem.Within M e S [x]) (hy : Mem.Within M e S [y]) (h : apart L F x y = true) (i : Nat) :
    Covered M e i x → ¬Covered M e i y := by
  unfold apart at h
  split at h
  · rename_i n m hn hm
    have hn := Chunk.len_sound hL hF hn
    have hm := Chunk.len_sound hL hF hm
    have hx := hx x (List.mem_singleton.mpr rfl)
    have hy := hy y (List.mem_singleton.mpr rfl)
    rintro ⟨h1, h2⟩ ⟨h3, h4⟩
    have hx := hx.resolve_left (by omega)
    have hy := hy.resolve_left (by omega)
    rcases Bool.or_eq_true_iff.mp h with h | h
    · have h := W.le_sound hL hF h
      rw [W.eval_add', toNat_add_of (S := S) (by omega) hS, hn] at h
      omega
    · have h := W.le_sound hL hF h
      rw [W.eval_add', toNat_add_of (S := S) (by omega) hS, hm] at h
      omega
  · cases h

/-- The writes `kept` are in the memory `m`, in this order, and no other write there touches one of them later. -/
def Mem.keeps (L : Limits) (F : Facts) (kept : Mem) : Mem → Bool
  | [] => match kept with
    | [] => true
    | _ => false
  | y :: m => match kept with
    | [] => true
    | x :: rest =>
      bif x.1.equal y.1 && x.2.equal y.2 then Mem.keeps L F rest m
      else kept.all (fun x => apart L F y x) && Mem.keeps L F kept m

theorem Mem.keeps_sound (hL : L.Hold M e) (hF : F.Hold M e) {S : Nat} (hS : S < 2 ^ 255) :
    ∀ {m kept : Mem}, Mem.keeps L F kept m = true → Mem.Within M e S m →
      Mem.Within M e S kept ∧
        ∀ i, (∃ x ∈ kept, Covered M e i x) → Mem.at M e i m = Mem.at M e i kept := by
  intro m
  induction m with
  | nil =>
    intro kept h _
    cases kept with
    | nil => exact ⟨(fun _ h => nomatch h), fun _ ⟨_, h, _⟩ => nomatch h⟩
    | cons _ _ => cases h
  | cons y m ih =>
    intro kept h within
    have hm : Mem.Within M e S m := fun w hw => within w (List.mem_cons_of_mem _ hw)
    have hy : Mem.Within M e S [y] := fun w hw => by
      rw [List.mem_singleton.mp hw]; exact within y List.mem_cons_self
    cases kept with
    | nil => exact ⟨(fun _ h => nomatch h), fun _ ⟨_, h, _⟩ => nomatch h⟩
    | cons x rest =>
      have h : (bif x.1.equal y.1 && x.2.equal y.2 then Mem.keeps L F rest m
        else (x :: rest).all (fun x => apart L F y x) && Mem.keeps L F (x :: rest) m) = true := h
      cases hs : (x.1.equal y.1 && x.2.equal y.2) with
      | true =>
        rw [hs] at h
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hs
        have h1 : x.1.eval M e = y.1.eval M e := W.eq_of_equal h1
        obtain ⟨h2, h3⟩ := Chunk.eq_of_equal (M := M) (e := e) h2
        obtain ⟨now, same⟩ := ih h hm
        refine ⟨fun w hw => ?_, fun i hi => ?_⟩
        · rcases List.mem_cons.mp hw with rfl | hw
          · rw [h1, h2]
            exact within y List.mem_cons_self
          · exact now w hw
        · show Mem.at M e i ((y.1, y.2) :: m) = Mem.at M e i ((x.1, x.2) :: rest)
          rw [Mem.at_cons, Mem.at_cons, h1, h2]
          by_cases cov : (y.1.eval M e).toNat ≤ i ∧ i < (y.1.eval M e).toNat + y.2.size M e
          · rw [ite_eq_left cov, ite_eq_left cov, h3]
          · rw [ite_eq_right cov, ite_eq_right cov]
            refine same i ?_
            obtain ⟨w, hw, hi⟩ := hi
            rcases List.mem_cons.mp hw with rfl | hw
            · exact absurd (by unfold Covered at hi; rwa [h1, h2] at hi) cov
            · exact ⟨w, hw, hi⟩
      | false =>
        rw [hs] at h
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨now, same⟩ := ih h2 hm
        refine ⟨now, fun i hi => ?_⟩
        rw [← same i hi]
        obtain ⟨w, hw, hi⟩ := hi
        have hw' : Mem.Within M e S [w] := fun v hv => by rw [List.mem_singleton.mp hv]; exact now w hw
        show Mem.at M e i ((y.1, y.2) :: m) = _
        rw [Mem.at_cons]
        exact ite_eq_right fun cov =>
          apart_sound hL hF hS hy hw' (List.all_eq_true.mp h1 w hw) i cov hi

/-! ## Addresses are small -/

/-- No write of a word is above `2 ^ 138`, and no part of its address is, if the sum does not overflow. -/
def W.small (L : Limits) (F : Facts) : W → Facts
  | .bin .add a b => (.bin .gt (.bin .add a b) (.lit (2 ^ 138)), false) ::
    bif Nat.blt ((a.range L F).2 + (b.range L F).2) P then a.small L F ++ b.small L F else []
  | w => [(.bin .gt w (.lit (2 ^ 138)), false)]

/-- A word that is at most `n` is not above it. -/
theorem gt_false {w : W} {n : Nat} (hn : n < 2 ^ 256) (h : (w.eval M e).toNat ≤ n) :
    (W.bin .gt w (.lit n)).eval M e ≠ 0 ↔ false = true := by
  rw [← W.true_iff]
  refine ⟨fun h' => absurd h' ?_, fun h => nomatch h⟩
  show ¬(BitVec.ofNat 256 n).toNat < (w.eval M e).toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  omega

theorem W.small_hold (hL : L.Hold M e) (hF : F.Hold M e) :
    ∀ {w : W}, (w.eval M e).toNat ≤ 2 ^ 138 → (w.small L F).Hold M e := by
  have one : ∀ {w : W}, (w.eval M e).toNat ≤ 2 ^ 138 →
      Facts.Hold M e [(.bin .gt w (.lit (2 ^ 138)), false)] := fun h f hf => by
    rw [List.mem_singleton.mp hf]
    exact gt_false (by decide) h
  intro w
  induction w with
  | bin f a b iha ihb =>
    intro h
    cases f with
    | add =>
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact gt_false (by decide) h
      · cases hs : Nat.blt ((a.range L F).2 + (b.range L F).2) P with
        | false => rw [hs] at hf; cases hf
        | true =>
          rw [hs] at hf
          have hs : (a.range L F).2 + (b.range L F).2 < P := Nat.le_of_ble_eq_true hs
          have ha := (W.range_has hL hF a).2
          have hb := (W.range_has hL hF b).2
          have sum : ((W.bin .add a b).eval M e).toNat = (a.eval M e).toNat + (b.eval M e).toNat := by
            show (a.eval M e + b.eval M e).toNat = _
            rw [BitVec.toNat_add]
            exact Nat.mod_eq_of_lt (by unfold P at hs; omega)
          rw [sum] at h
          rcases List.mem_append.mp hf with hf | hf
          · exact iha (by omega) f hf
          · exact ihb (by omega) f hf
    | _ => exact one h
  | lit | var | env | un | cdload | rsize | rload | hash1 | hash2 => exact one

/-- What the writes of words say about their addresses. -/
def Mem.small (L : Limits) (F : Facts) : Mem → Facts
  | [] => []
  | (a, .word _) :: m => a.small L F ++ Mem.small L F m
  | _ :: m => Mem.small L F m

theorem Mem.small_hold (hL : L.Hold M e) (hF : F.Hold M e) {S : Nat} (hS : S ≤ 2 ^ 138) :
    ∀ {m : Mem}, Mem.Within M e S m → (Mem.small L F m).Hold M e
  | [], _ => fun _ h => nomatch h
  | (a, c) :: m, within => by
    have hm : Mem.Within M e S m := fun w hw => within w (List.mem_cons_of_mem _ hw)
    have next := small_hold hL hF hS hm
    cases c with
    | word v =>
      intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · refine W.small_hold hL hF ?_ f hf
        have := (within (a, .word v) List.mem_cons_self).resolve_left (by show ¬32 = 0; decide)
        have : (a.eval M e).toNat + 32 ≤ S := this
        omega
      · exact next f hf
    | data _ _ _ => exact next
    | out _ _ => exact next

theorem Facts.Hold.append {F G : Facts} (hF : F.Hold M e) (hG : G.Hold M e) : Facts.Hold M e (F ++ G) :=
  fun f hf => (List.mem_append.mp hf).elim (hF f) (hG f)

/-! ## Ranges -/

/-- The range with this address and this length is empty, or it ends within a write. -/
def Mem.inside (L : Limits) (F : Facts) (m : Mem) (r : W × W) : Bool :=
  r.2.same (.lit 0) || (r.1.le L F (W.add' r.1 r.2) && m.any fun x => match x.2.len L F with
    | some n => (W.add' r.1 r.2).le L F (W.add' x.1 n) &&
      ((match x.2 with | .word _ => true | _ => false) || r.2.le L F n)
    | none => false)

theorem Mem.inside_sound (hL : L.Hold M e) (hF : F.Hold M e) {S : Nat} (hS : S < 2 ^ 255) {m : Mem}
    (within : Mem.Within M e S m) {r : W × W} (h : m.inside L F r = true) :
    (r.2.eval M e).toNat = 0 ∨ (r.1.eval M e).toNat + (r.2.eval M e).toNat ≤ S := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · left
    rw [W.eq_of_same h]
    rfl
  · obtain ⟨h1, h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨x, hx, h⟩ := List.any_eq_true.mp h
    have hx := within x hx
    have h1 := W.le_sound hL hF h1
    rw [W.eval_add', BitVec.toNat_add] at h1
    have h3 := (r.1.eval M e).isLt
    have h4 := (r.2.eval M e).isLt
    cases hn : x.2.len L F with
    | none => rw [hn] at h; cases h
    | some n =>
      rw [hn] at h
      obtain ⟨h2, h⟩ := Bool.and_eq_true_iff.mp h
      have size := Chunk.len_sound hL hF hn
      rcases hx with hx | hx
      · left
        rcases Bool.or_eq_true_iff.mp h with h | h
        · cases hc : x.2 with
          | word v => rw [hc] at hx; exact absurd hx (by show ¬32 = 0; decide)
          | data _ _ _ => rw [hc] at h; cases h
          | out _ _ => rw [hc] at h; cases h
        · have := W.le_sound hL hF h
          omega
      · right
        have h2 := W.le_sound hL hF h2
        rw [W.eval_add', W.eval_add', BitVec.toNat_add, toNat_add_of (S := S) (by omega) hS, size] at h2
        omega

/-- What the range holds. -/
def Mem.content (L : Limits) (F : Facts) (m : Mem) (r : W × W) : Option (List Piece) := Mem.slice L F m 16 r.1 r.2

/-- The ranges as writes, which hold return data number `k`, `k + 1`, and so on. -/
def held : List (W × W) → Nat → Mem
  | [], _ => []
  | r :: rs, k => (r.1, .data (.ret k) (.lit 0) r.2) :: held rs (k + 1)

/-- In front of a list that describes the memory, the ranges do so too. -/
theorem held_at {memory : ByteArray} {m : Mem} {i : Nat} (rest : byteAtOrZero memory i = Mem.at M e i m) :
    ∀ {rs : List (W × W)} {k : Nat}, (∀ j r, rs[j]? = some r →
      ∀ x < (r.2.eval M e).toNat, byteAtOrZero (e.b (k + j)) x = byteAtOrZero memory ((r.1.eval M e).toNat + x)) →
      byteAtOrZero memory i = Mem.at M e i (held rs k ++ m)
  | [], _, _ => rest
  | r :: rs, k, h => by
    have next := held_at rest (rs := rs) (k := k + 1) fun j r' hr x hx => by
      have := h (j + 1) r' hr x hx
      rwa [show k + (j + 1) = k + 1 + j by omega] at this
    show _ = if (r.1.eval M e).toNat ≤ i ∧ i < (r.1.eval M e).toNat + (r.2.eval M e).toNat then
      byteAtOrZero (e.b k) (0 + (i - (r.1.eval M e).toNat)) else Mem.at M e i (held rs (k + 1) ++ m)
    split
    · have := h 0 r rfl (i - (r.1.eval M e).toNat) (by omega)
      rw [Nat.zero_add, show k = k + 0 from rfl, this]
      congr 1
      omega
    · exact next

theorem mem_held {x : W × Chunk} : ∀ {rs : List (W × W)} {k : Nat}, x ∈ held rs k →
    ∃ r ∈ rs, ∃ k', x = (r.1, .data (.ret k') (.lit 0) r.2)
  | [], _, h => nomatch h
  | r :: rs, k, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨r, List.mem_cons_self, k, rfl⟩
    · obtain ⟨r', h1, h2⟩ := mem_held h
      exact ⟨r', List.mem_cons_of_mem _ h1, h2⟩

/-! ## Points -/

/-- A jump destination at the head of a loop, and what holds there.

With `n` words on the stack, variable `i < n` is word `i` of the stack, and variable `n + j` is `more[j]`, which uses
only the first `n` variables. -/
structure Point where
  pc : Nat
  /-- The words of the stack. Word `i` is `.var i`, or a word that it is equal to. -/
  stack : List W
  more : List W := []
  facts : Facts := []
  /-- Facts that the executor cannot show by itself. They follow from the invariant of the loop. -/
  given : Facts := []
  /-- Ranges of memory, each one with its address and its length. Return data number `2 + j` is what range `j` holds. -/
  ranges : List (W × W) := []
  /-- The writes that memory still holds, the newest first. -/
  cells : Mem := []

namespace Point

/-- The number of the variables, without the gas. -/
def count (h : Point) : Nat := h.stack.length + h.more.length

/-- The words of a point use only its variables. -/
def ok (h : Point) : Bool :=
  (h.stack.all fun w => w.closed h.count) && ((h.more.all fun w => w.closed h.stack.length) &&
    (((h.given ++ h.facts).all fun f => f.1.closed h.count) && ((h.ranges.all fun r => r.1.closed h.count && r.2.closed h.count) &&
      h.cells.all fun x => x.1.closed h.count && x.2.closed h.count)))

/-- The frame just after the jump destination. The last variable is the gas that is left there. -/
def frame (h : Point) : SFrame where
  pc := h.pc + 1
  stack := h.stack
  mem := held h.ranges 2 ++ (h.cells ++ [(.lit 0, .data (.ret 0) (.lit 0) (.rsize 0))])
  nw := h.count + 1
  nb := 2 + h.ranges.length
  ret := some 1
  facts := h.given ++ h.facts
  gasVars := [h.count]
  since := P
  top := 2 ^ 138

/-- The words of the variables of the point, for a frame with the stack `st`. -/
def word (h : Point) (st : List W) (i : Nat) : W :=
  bif Nat.blt i h.stack.length then st.getD i (.lit 0)
  else (h.more.getD (i - h.stack.length) (.lit 0)).put fun j => st.getD j (.lit 0)

/-- A write of the point, for a frame with the stack `st`. -/
def cell (h : Point) (st : List W) (x : W × Chunk) : W × Chunk := (x.1.put (h.word st), x.2.put (h.word st))

/-- A range of the point, for a frame with the stack `st`. -/
def range (h : Point) (st : List W) (r : W × W) : W × W := (r.1.put (h.word st), r.2.put (h.word st))

/-- All of them. -/
def words (h : Point) (st : List W) : List W := (List.range h.count).map (h.word st)

/-- All that `s` knows, with the bounds of the addresses in its memory. -/
def learned (L : Limits) (s : SFrame) : Facts := s.facts ++ Mem.small L s.facts s.mem

def fitsStack (v : Nat → W) : List W → List W → Bool
  | [], [] => true
  | a :: as, b :: bs => (a.put v).equal b && fitsStack v as bs
  | _, _ => false

/-- The frame `s` is at this point, and all that the point says holds there. -/
def fits (L : Limits) (h : Point) (s : SFrame) : Bool :=
  Nat.beq h.pc s.pc && (fitsStack (h.word s.stack) h.stack s.stack &&
    ((h.facts.all fun f => (f.1.put (h.word s.stack)).decide L (learned L s) == some f.2) &&
      ((h.ranges.all fun r => s.mem.inside L (learned L s) (h.range s.stack r) &&
          (s.mem.content L (learned L s) (h.range s.stack r)).isSome) &&
        Mem.keeps L (learned L s) (h.cells.map (h.cell s.stack)) s.mem)))

/-- What the ranges of the point hold in the frame `s`. -/
def outs (L : Limits) (h : Point) (s : SFrame) : List (List Piece) :=
  h.ranges.map fun r => (s.mem.content L (learned L s) (h.range s.stack r)).getD []

theorem length_of_fits {v : Nat → W} : ∀ {as bs : List W}, fitsStack v as bs = true → bs.length = as.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
    obtain ⟨-, h⟩ := Bool.and_eq_true_iff.mp h
    exact congrArg (· + 1) (length_of_fits h)

theorem stack_eval {v : Nat → W} {n : Nat} (he : ∀ i < n, e.w i = (v i).eval M e₀) :
    ∀ {as bs : List W}, fitsStack v as bs = true → (as.all fun w => w.closed n) = true →
      as.map (W.eval M e) = bs.map (W.eval M e₀)
  | [], [], _, _ => rfl
  | a :: as, b :: bs, h, hc => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rw [List.all_cons, Bool.and_eq_true] at hc
    show W.eval M e a :: _ = W.eval M e₀ b :: _
    rw [W.eval_put he hc.1, W.eq_of_equal h1, stack_eval he h2 hc.2]

/-- The values of the variables of a point, taken from a real frame. -/
def value (M : Msg) (h : Point) (evm : Frame) (i : Nat) : U256 :=
  if i < h.stack.length then evm.stack.val[i]?.getD 0
  else if i = h.count then BitVec.ofNat 256 evm.gas
  else (h.more.getD (i - h.stack.length) (.lit 0)).eval M ⟨fun j => evm.stack.val[j]?.getD 0, fun _ => .empty⟩

/-- And its return data: the memory, the real return data, and what the ranges hold. -/
def env (M : Msg) (h : Point) (evm : Frame) : Env where
  w := h.value M evm
  b k := if k = 0 then evm.memory else if k = 1 then evm.returnData else
    match h.ranges[k - 2]? with
    | some r => memoryReadBytes evm.memory (r.1.eval M ⟨h.value M evm, fun _ => .empty⟩).toNat
        (r.2.eval M ⟨h.value M evm, fun _ => .empty⟩).toNat
    | none => .empty

theorem getD_closed {n : Nat} {ws : List W} (h : (ws.all fun w => w.closed n) = true) (i : Nat) :
    (ws.getD i (.lit 0)).closed n = true := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : ws[i]? with
  | none => rfl
  | some w => exact List.all_eq_true.mp h w (List.mem_of_getElem? hi)

/-- The variables of the point have the values of these words in the frame that comes to it. -/
theorem env_word {h : Point} (ok : h.ok = true) {st : List W} (hst : evm.stack.val = st.map (W.eval M e₀)) : ∀ i < h.count, (h.env M evm).w i = (h.word st i).eval M e₀ := by
  intro i hi
  have at_ : ∀ j, evm.stack.val[j]?.getD 0 = (st.getD j (.lit 0)).eval M e₀ := fun j => by
    rw [hst, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases st[j]? <;> rfl
  unfold word
  show h.value M evm i = _
  unfold value
  by_cases hl : i < h.stack.length
  · rw [ite_eq_left hl, show Nat.blt i h.stack.length = true from Nat.ble_eq_true_of_le hl]
    exact at_ i
  · have hb : Nat.blt i h.stack.length = false := by
      cases hb : Nat.blt i h.stack.length with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true hb) hl
    rw [ite_eq_right hl, ite_eq_right (Nat.ne_of_lt hi), hb]
    have more := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).1
    exact W.eval_put (n := h.stack.length) (fun j _ => at_ j) (getD_closed more _)

/-- What the ranges of a point are in the frame that comes to it. -/
theorem env_range {h : Point} (ok : h.ok = true) (sat : Sat p M log0 s e₀ c evm) (size : evm.memory.size < 2 ^ 255)
    (known : Facts.Hold M e₀ (learned p.L s))
    (fit : (h.ranges.all fun r => s.mem.inside p.L (learned p.L s) (h.range s.stack r) &&
      (s.mem.content p.L (learned p.L s) (h.range s.stack r)).isSome) = true) {j : Nat} {r : W × W}
    (hr : h.ranges[j]? = some r) {ps : List Piece}
    (hps : s.mem.content p.L (learned p.L s) (h.range s.stack r) = some ps) :
    let a := ((h.range s.stack r).1.eval M e₀).toNat
    let n := ((h.range s.stack r).2.eval M e₀).toNat
    (n = 0 ∨ a + n ≤ evm.memory.size) ∧ (h.env M (afterDest evm)).b (2 + j) = memoryReadBytes evm.memory a n ∧
      memoryReadBytes evm.memory a n = bytesOf M e₀ ps := by
  have v := sat.val e₀ (.refl sat.hold)
  have mem := List.mem_of_getElem? hr
  have words := env_word (evm := afterDest evm) ok v.stack
  have closed : r.1.closed h.count = true ∧ r.2.closed h.count = true := by
    have ok := ok
    unfold Point.ok at ok
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ok
    exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.2.2.2.1 r mem)
  have inside := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp fit r mem)).1
  have bound := Mem.inside_sound sat.hold known size v.mem.within inside
  refine ⟨bound, ?_, Mem.Is.read v.mem sat.hold known size bound hps⟩
  show (if 2 + j = 0 then _ else if 2 + j = 1 then _ else match h.ranges[2 + j - 2]? with | some r => _ | none => _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left, hr]
  show memoryReadBytes evm.memory _ _ = _
  rw [W.eval_put (e := ⟨h.value M (afterDest evm), fun _ => .empty⟩) (e₀ := e₀) (v := h.word s.stack) words closed.1,
    W.eval_put (e := ⟨h.value M (afterDest evm), fun _ => .empty⟩) (e₀ := e₀) (v := h.word s.stack) words closed.2]
  rfl

/-- A real frame at the jump destination is as the point describes it, one step later. -/
theorem sat {h : Point} (ok : h.ok = true) (code : p.Fits M) (all : 2 ^ 138 ≤ p.L.reply) (fit : h.fits p.L s = true)
    (sat : Sat p M log0 s e₀ c evm)
    (given : ∀ e, (∀ i < h.count, e.w i = (h.env M (afterDest evm)).w i) → h.given.Hold M e) :
    Sat p M log0 h.frame (h.env M (afterDest evm)) c (afterDest evm) := by
  unfold Point.fits at fit
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at fit
  obtain ⟨pc, stack, facts, ranges, cells⟩ := fit
  have pc := Nat.eq_of_beq_eq_true pc
  have v := sat.val e₀ (.refl sat.hold)
  have fix := sat.fix
  have gasP := code.gas
  have paid := fix.fits
  have size : evm.memory.size < 2 ^ 138 := size_lt_of_gas (gas := M.gas) (by omega) gasP
  have ret : evm.returnData.size ≤ p.L.reply := by
    rw [v.ret]
    split
    · exact Nat.zero_le _
    · exact sat.hold.reply _
  have known : Facts.Hold M e₀ (learned p.L s) :=
    v.facts.append (Mem.small_hold sat.hold v.facts (Nat.le_of_lt size) v.mem.within)
  have words := env_word (evm := afterDest evm) ok v.stack
  have ok' := ok
  unfold Point.ok at ok'
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ok'
  obtain ⟨okStack, -, okFacts, okRanges, okCells⟩ := ok'
  have range : ∀ j r, h.ranges[j]? = some r →
      (((h.range s.stack r).2.eval M e₀).toNat = 0 ∨ ((h.range s.stack r).1.eval M e₀).toNat +
        ((h.range s.stack r).2.eval M e₀).toNat ≤ evm.memory.size) ∧ (h.env M (afterDest evm)).b (2 + j) =
        memoryReadBytes evm.memory ((h.range s.stack r).1.eval M e₀).toNat ((h.range s.stack r).2.eval M e₀).toNat :=
    fun j r hr => by
      obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp
        (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ranges r (List.mem_of_getElem? hr))).2
      obtain ⟨h1, h2, -⟩ := env_range ok sat (by omega) known ranges hr hps
      exact ⟨h1, h2⟩
  obtain ⟨within, same⟩ := Mem.keeps_sound sat.hold known (S := evm.memory.size) (by omega) cells v.mem.within
  refine ⟨⟨fix.running, fix.error, fix.output, fix.message, fix.code, fix.jumps, ?_, fix.world, fix.logs, ?_, ?_,
    fun hne => ?_, ?_, fix.depth⟩, ⟨sat.hold.calldata, fun k => ?_, sat.hold.small, sat.hold.smallCalldata⟩,
    fun e he => ?_⟩
  · show evm.pc + 1 = h.pc + 1
    rw [fix.pc, pc]
  · show evm.gas - 1 + memoryGasCost evm.memory.size ≤ M.gas
    omega
  · show M.gas ≤ evm.gas - 1 + memoryGasCost evm.memory.size + p.slack + 0 + P + uses c.done
    omega
  · show M.gas ≤ p.slack + p.lax + 0 + uses c.done.dropLast + 64 * (evm.gas - 1 + memoryGasCost evm.memory.size + P) + 63
    omega
  · exact Nat.le_of_lt size
  · by_cases h0 : k = 0
    · subst h0
      show evm.memory.size ≤ _
      omega
    · by_cases h1 : k = 1
      · subst h1
        exact ret
      · cases hr : h.ranges[k - 2]? with
        | none =>
          show (if k = 0 then _ else if k = 1 then _ else match h.ranges[k - 2]? with | some r => _ | none => _ :
            ByteArray).size ≤ _
          rw [ite_eq_right h0, ite_eq_right h1, hr]
          exact Nat.zero_le _
        | some r =>
          obtain ⟨bound, eq⟩ := range (k - 2) r hr
          rw [show k = 2 + (k - 2) by omega, eq]
          rcases bound with bound | bound
          · exact Nat.le_trans (size_memoryReadBytes_le _ _ _) (by rw [bound]; exact Nat.zero_le _)
          · rw [size_memoryReadBytes bound]
            omega
  · have value : ∀ i < h.count, e.w i = (h.word s.stack i).eval M e₀ := fun i hi =>
      (he.w i (Nat.lt_succ_of_lt hi)).trans (words i hi)
    have hb : e.b 0 = evm.memory := he.b 0 (by show 0 < 2 + h.ranges.length; omega)
    have hs : (W.eval M e (.rsize 0)).toNat = evm.memory.size := by rw [he.hold.rsize, hb]
    -- The writes of the point are those of the frame that came to it.
    have cell : ∀ x ∈ h.cells, (x.1.eval M e = (x.1.put (h.word s.stack)).eval M e₀) ∧
        x.2.size M e = (x.2.put (h.word s.stack)).size M e₀ ∧
        ∀ j, x.2.byte M e j = (x.2.put (h.word s.stack)).byte M e₀ j := fun x hx => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp okCells x hx)
      exact ⟨W.eval_put value h1, Chunk.eval_put value h2⟩
    have buf : ∀ j r, h.ranges[j]? = some r → r.1.eval M e = (h.range s.stack r).1.eval M e₀ ∧
        r.2.eval M e = (h.range s.stack r).2.eval M e₀ ∧ e.b (2 + j) = (h.env M (afterDest evm)).b (2 + j) :=
      fun j r hr => by
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp okRanges r (List.mem_of_getElem? hr))
        have hj : j < h.ranges.length := (List.getElem?_eq_some_iff.mp hr).1
        exact ⟨W.eval_put value h1, W.eval_put value h2, he.b (2 + j) (by show 2 + j < 2 + h.ranges.length; omega)⟩
    refine ⟨?_, ⟨fun i => ?_, fun w hw => ?_, v.mem.words⟩, ?_, fun f hf => ?_, fun i hi => ?_⟩
    · show evm.stack.val = h.stack.map (W.eval M e)
      rw [stack_eval value stack okStack]
      exact v.stack
    · -- Each byte is that of the first write of the point that covers it, or else of the whole memory.
      have base : Mem.at M e i [(W.lit 0, Chunk.data (.ret 0) (.lit 0) (.rsize 0))] = byteAtOrZero evm.memory i := by
        show (if 0 ≤ i ∧ i < 0 + (W.eval M e (.rsize 0)).toNat then byteAtOrZero (e.b 0) (0 + (i - 0)) else 0) = _
        rw [hs, hb, Nat.zero_add, Nat.zero_add, Nat.sub_zero]
        split
        · rfl
        · exact (EthLib.Base.byteAtOrZero_of_size_le (by omega)).symm
      have walk : ∀ l : Mem, (∀ x ∈ l, x ∈ h.cells) →
          ((∃ x ∈ l.map (h.cell s.stack), Covered M e₀ i x) →
            Mem.at M e i (l ++ [(W.lit 0, Chunk.data (.ret 0) (.lit 0) (.rsize 0))]) =
              Mem.at M e₀ i (l.map (h.cell s.stack))) ∧
          ((¬∃ x ∈ l.map (h.cell s.stack), Covered M e₀ i x) →
            Mem.at M e i (l ++ [(W.lit 0, Chunk.data (.ret 0) (.lit 0) (.rsize 0))]) = byteAtOrZero evm.memory i) := by
        intro l
        induction l with
        | nil => exact fun _ => ⟨(fun ⟨_, h, _⟩ => nomatch h), fun _ => base⟩
        | cons x l ih =>
          intro hl
          obtain ⟨h1, h2, h3⟩ := cell x (hl x List.mem_cons_self)
          obtain ⟨ih1, ih2⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
          have here : Mem.at M e i (x :: l ++ [(W.lit 0, Chunk.data (.ret 0) (.lit 0) (.rsize 0))]) =
              if Covered M e₀ i (h.cell s.stack x) then
                (h.cell s.stack x).2.byte M e₀ (i - ((h.cell s.stack x).1.eval M e₀).toNat)
              else Mem.at M e i (l ++ [(W.lit 0, Chunk.data (.ret 0) (.lit 0) (.rsize 0))]) := by
            show (if (x.1.eval M e).toNat ≤ i ∧ i < (x.1.eval M e).toNat + x.2.size M e then _ else _) = _
            rw [h1, h2, h3]
            rfl
          rw [here, List.map_cons]
          by_cases cov : Covered M e₀ i (h.cell s.stack x)
          · refine ⟨fun _ => ?_, fun none => absurd ⟨_, List.mem_cons_self, cov⟩ none⟩
            rw [ite_eq_left cov]
            show _ = Mem.at M e₀ i (((h.cell s.stack x).1, (h.cell s.stack x).2) :: _)
            rw [Mem.at_cons]
            exact (ite_eq_left cov).symm
          · rw [ite_eq_right cov]
            refine ⟨fun ⟨y, hy, hi⟩ => ?_, fun none => ih2 fun ⟨y, hy, hi⟩ => none ⟨y, List.mem_cons_of_mem _ hy, hi⟩⟩
            rcases List.mem_cons.mp hy with rfl | hy
            · exact absurd hi cov
            · rw [ih1 ⟨y, hy, hi⟩]
              show _ = Mem.at M e₀ i (((h.cell s.stack x).1, (h.cell s.stack x).2) :: _)
              rw [Mem.at_cons]
              exact (ite_eq_right cov).symm
      show byteAtOrZero evm.memory i = Mem.at M e i (held h.ranges 2 ++ (h.cells ++ _))
      refine held_at ?_ fun j r hr x hx => ?_
      rotate_left
      · obtain ⟨h1, h2, h3⟩ := buf j r hr
        obtain ⟨bound, eq⟩ := range j r hr
        rw [h2] at hx
        rw [h3, eq, h1, byteAtOrZero_memoryReadBytes (bound.resolve_left (by omega)), ite_eq_left hx]
      obtain ⟨walk1, walk2⟩ := walk h.cells fun _ hx => hx
      by_cases hc : ∃ x ∈ h.cells.map (h.cell s.stack), Covered M e₀ i x
      · rw [walk1 hc, ← same i hc]
        exact v.mem.bytes i
      · exact (walk2 hc).symm
    · show w.2.size M e = 0 ∨ (w.1.eval M e).toNat + w.2.size M e ≤ evm.memory.size
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨r, hr, k, rfl⟩ := mem_held hw
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hr
        obtain ⟨h1, h2, -⟩ := buf j r hj
        show (r.2.eval M e).toNat = 0 ∨ (r.1.eval M e).toNat + (r.2.eval M e).toNat ≤ _
        rw [h1, h2]
        exact (range j r hj).1
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨h1, h2, -⟩ := cell w hw
        rw [h1, h2]
        exact within (h.cell s.stack w) (List.mem_map_of_mem hw)
      · rw [List.mem_singleton.mp hw]
        right
        show 0 + (W.eval M e (.rsize 0)).toNat ≤ evm.memory.size
        omega
    · exact (he.b 1 (by show 1 < 2 + h.ranges.length; omega)).symm
    · rcases List.mem_append.mp hf with hf | hf
      · exact given e (fun i hi => he.w i (Nat.lt_succ_of_lt hi)) f hf
      have hc := List.all_eq_true.mp okFacts f (List.mem_append_right _ hf)
      have hd := List.all_eq_true.mp facts f hf
      rw [W.eval_put value hc]
      exact W.decide_sound sat.hold known (beq_iff_eq.mp hd)
    · rw [List.mem_singleton.mp hi, he.w _ (Nat.lt_succ_self _)]
      show evm.gas - 1 ≤ (if h.count < h.stack.length then _ else if h.count = h.count then BitVec.ofNat 256 (evm.gas - 1)
        else _ : U256).toNat
      rw [ite_eq_right (by unfold count; omega), ite_eq_left rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold P at gasP; omega)]

/-! ## Loops -/

/-- The number of the first point that `s` is at. -/
def number (L : Limits) (s : SFrame) : List Point → Nat → Option (Nat × Point)
  | [], _ => none
  | h :: hs, i => bif h.fits L s then some (i, h) else number L s hs (i + 1)

/-- Where the executor stops, only the number of the point is kept, the words of its variables, and what its ranges hold.
With a `ghost`, the variable of the gas at the last point, it also checks that a gas opcode or a jump destination was paid
since then. -/
def arrive (L : Limits) (hs : List Point) (ghost : Option Nat) (s : SFrame) : Tree :=
  bif (match ghost with
    | none => true
    | some g => s.gasVars.contains g) then
    match number L s hs 0 with
    | some (i, h) => .cut { pc := i, stack := h.words s.stack, out := h.outs L s }
    | none => .stuck s.pc
  else .stuck s.pc

theorem number_spec {L : Limits} {s : SFrame} : ∀ {hs : List Point} {i n : Nat} {h : Point},
    number L s hs i = some (n, h) → i ≤ n ∧ hs[n - i]? = some h ∧ h.fits L s = true
  | h :: hs, i, n, h', hn => by
    unfold number at hn
    cases hf : h.fits L s with
    | true =>
      rw [hf] at hn
      cases hn
      exact ⟨Nat.le_refl _, by rw [Nat.sub_self]; rfl, hf⟩
    | false =>
      rw [hf] at hn
      obtain ⟨h1, h2, h3⟩ := number_spec (hs := hs) (i := i + 1) hn
      refine ⟨by omega, ?_, h3⟩
      rw [show n - i = (n - (i + 1)) + 1 by omega]
      exact h2

/-- All that the code does from a point, up to the next points. -/
def tree (p : Par) (hs : List Point) (n : Nat) (h : Point) : Tree :=
  (explore p (fun s => hs.any fun h => Nat.beq h.pc s.pc) n h.frame).bind (arrive p.L hs (some h.count))

/-- All points are jump destinations, and their words use only their variables. -/
def dests (p : Par) (hs : List Point) : Bool :=
  hs.all fun h => h.ok && (Nat.blt h.pc p.pr.size && Nat.beq (p.pr.byte h.pc) 0x5b)

/-- The values of the variables of a point, without the gas. -/
def vars (h : Point) (e : Env) : List U256 := (List.range h.count).map e.w

/-- What the ranges of a point hold. -/
def blocks (h : Point) (e : Env) : List ByteArray := (List.range h.ranges.length).map fun j => e.b (2 + j)

/-- What the points ask of an invariant `I`, which speaks of their variables, of what their ranges hold, of the gas that is
left, and of the world. Each turn takes some gas. The facts of the point hold. -/
def KeepGas (p : Par) (M : Msg) (Q : Goal) (log0 : Array Log) (hs : List Point) (n : Nat)
    (I : Nat → List U256 → List ByteArray → Nat → Cfg → Prop) : Prop :=
  ∀ i h, hs[i]? = some h → ∀ e c g, p.L.Hold M e → (h.given ++ h.facts).Hold M e → Q.At M c →
    I i (h.vars e) (h.blocks e) g c →
    (tree p hs n h).holds
      (fun s c' => ∀ g' < g, I s.pc (s.stack.map (W.eval M e)) (s.out.map (bytesOf M e)) g' c') Q M log0 e c

theorem vars_eq {h : Point} (ok : h.ok = true) (sat : Sat p M log0 s e₀ c evm)
    (he : ∀ i < h.count, e.w i = (h.env M (afterDest evm)).w i) :
    h.vars e = (h.words s.stack).map (W.eval M e₀) := by
  have words := env_word (evm := afterDest evm) ok (sat.val e₀ (.refl sat.hold)).stack
  unfold vars Point.words
  rw [List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  exact (he i hi).trans (words i hi)

theorem blocks_eq {h : Point} (ok : h.ok = true) (code : p.Fits M) (fit : h.fits p.L s = true)
    (sat : Sat p M log0 s e₀ c evm)
    (he : ∀ j < h.ranges.length, e.b (2 + j) = (h.env M (afterDest evm)).b (2 + j)) :
    h.blocks e = (h.outs p.L s).map (bytesOf M e₀) := by
  unfold Point.fits at fit
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at fit
  have ranges := fit.2.2.2.1
  have v := sat.val e₀ (.refl sat.hold)
  have paid := sat.fix.fits
  have size : evm.memory.size < 2 ^ 138 := size_lt_of_gas (gas := M.gas) (by omega) code.gas
  have known : Facts.Hold M e₀ (learned p.L s) :=
    v.facts.append (Mem.small_hold sat.hold v.facts (Nat.le_of_lt size) v.mem.within)
  unfold blocks outs
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_map]
  by_cases hj : j < h.ranges.length
  · have hr := List.getElem?_eq_getElem hj
    obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ranges _ (List.mem_of_getElem? hr))).2
    obtain ⟨-, h2, h3⟩ := env_range ok sat (by omega) known ranges hr hps
    rw [List.getElem?_range hj, hr, Option.map_some, Option.map_some, Option.map_some, hps, he j hj, h2, h3]
    rfl
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega), List.getElem?_eq_none (by omega)]
    rfl

/-- The invariant gives the facts that the points take from it. -/
def Gives (M : Msg) (hs : List Point) (I : Nat → List U256 → List ByteArray → Nat → Cfg → Prop) : Prop :=
  ∀ i h, hs[i]? = some h → ∀ e blocks g c, I i (h.vars e) blocks g c → h.given.Hold M e

/-- Points that take no facts from the invariant. -/
def plain (hs : List Point) : Bool := hs.all fun h => h.given.isEmpty

theorem gives_of_plain {hs : List Point} (h : plain hs = true) {I : Nat → List U256 → List ByteArray → Nat → Cfg → Prop} :
    Gives M hs I := fun _ _ hi _ _ _ _ _ f hf => by
  have := List.all_eq_true.mp h _ (List.mem_of_getElem? hi)
  rw [List.isEmpty_iff.mp this] at hf
  cases hf

/-- Every run from one of the points meets the goal, if the invariant holds there. -/
theorem covers (code : p.Fits M) (all : 2 ^ 138 ≤ p.L.reply) (big : P ≤ p.B)
    {hs : List Point} {n : Nat} (dests : Point.dests p hs = true)
    {I : Nat → List U256 → List ByteArray → Nat → Cfg → Prop} (gives : Gives M hs I)
    (keep : KeepGas p M Q log0 hs n I) :
    ∀ (g : Nat) {i : Nat} {h : Point} {s : SFrame} {e₀ : Env} {c : Cfg} {evm : Frame}, evm.gas = g →
      hs[i]? = some h → h.fits p.L s = true → Sat p M log0 s e₀ c evm → Q.At M c →
      I i ((h.words s.stack).map (W.eval M e₀)) ((h.outs p.L s).map (bytesOf M e₀)) evm.gas c →
      Covers p M bound Q c.done evm := by
  intro g
  induction g using Nat.strongRecOn with
  | ind g ih =>
  intro i h s e₀ c evm hg hi fit sat sent inv
  have check := List.all_eq_true.mp dests h (List.mem_of_getElem? hi)
  rw [Bool.and_eq_true, Bool.and_eq_true] at check
  obtain ⟨ok, inside, dest⟩ := check
  have pc : h.pc = s.pc := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp fit).1
  have at_ : At p s .jumpdest := by
    refine ⟨pc ▸ Nat.le_of_ble_eq_true inside, ?_⟩
    rw [← pc, Nat.eq_of_beq_eq_true dest]
    rfl
  have hstep := sat.step_eq code at_ (run := jumpdestStep) rfl
  rw [jumpdestStep_eq, charge_next, show GasCosts.OPCODE_JUMPDEST = 1 from rfl] at hstep
  have gasP := code.gas
  have paid := sat.fix.fits
  by_cases less : evm.gas < 1
  · rw [ite_eq_left less] at hstep
    refine Covers.halt sat.fix.running hstep (sent _ sat.fix.world) (.inl (.inl ⟨rfl, ?_, fun _ => ?_⟩)) <;> omega
  · rw [ite_eq_right less] at hstep
    refine Covers.next (after := afterDest evm) sat.fix.running hstep (.inl (.refl _)) (sent _ sat.fix.world) ?_
    have sat' := Point.sat ok code all fit sat fun e he => gives i h hi e _ _ _ (by rw [vars_eq ok sat he]; exact inv)
    refine explore_sound code (fun s => hs.any fun h => Nat.beq h.pc s.pc) n h.frame
      (fun s' e' c' => (arrive p.L hs (some h.count) s').holds
          (fun s c' => ∀ g' < evm.gas, I s.pc (s.stack.map (W.eval M e')) (s.out.map (bytesOf M e')) g' c') Q M log0 e' c' ∧
        (e'.w h.count).toNat = evm.gas - 1) _ c _ sat' sent
      (fun s' e₁ c' evm' sat'' sent' known => ?_) fun e he => ?_
    · obtain ⟨back, value⟩ := known e₁ (.refl sat''.hold)
      have back : (bif s'.gasVars.contains h.count then
          (match number p.L s' hs 0 with
            | some (i, h) => .cut { pc := i, stack := h.words s'.stack, out := h.outs p.L s' }
            | none => .stuck s'.pc)
          else .stuck s'.pc : Tree).holds
            (fun s c' => ∀ g' < evm.gas, I s.pc (s.stack.map (W.eval M e₁)) (s.out.map (bytesOf M e₁)) g' c') Q M
            log0 e₁ c' := back
      cases ghost : s'.gasVars.contains h.count with
      | false => rw [ghost] at back; exact back.elim
      | true =>
        rw [ghost, Bool.cond_true] at back
        split at back
        · rename_i k h' hk
          obtain ⟨-, hh, fit'⟩ := number_spec hk
          have := (sat''.val e₁ (.refl sat''.hold)).gasVars _ (List.contains_iff_mem.mp ghost)
          exact ih evm'.gas (by omega) rfl hh fit' sat'' sent' (back _ (by omega))
        · exact back.elim
    · have value : (e.w h.count).toNat = evm.gas - 1 := by
        rw [he.w _ (Nat.lt_succ_self _)]
        show (if h.count < h.stack.length then _ else if h.count = h.count then BitVec.ofNat 256 (evm.gas - 1)
          else _ : U256).toNat = _
        rw [ite_eq_right (by unfold count; omega), ite_eq_left rfl, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold P at gasP; omega)]
      have vars := vars_eq ok sat fun i hi => he.w i (Nat.lt_succ_of_lt hi)
      have blocks := blocks_eq ok code fit sat fun j hj => he.b (2 + j) (by show 2 + j < 2 + h.ranges.length; omega)
      have facts : (h.given ++ h.facts).Hold M e := (sat'.val e he).facts
      have tree := (Tree.holds_bind _ _ _ _).mp (keep i h hi e c _ he.hold facts sent (by rw [vars, blocks]; exact inv))
      exact tree.mono fun s' c' hs' => ⟨hs', value⟩

/-- Every run from the start meets the goal, when the executor starts with the facts `F0` and stops at the points. -/
theorem good {entry : TransactionState} {entrySubstate : Substate}
    (code : p.Fits M) (holds : p.Holds M) (all : 2 ^ 138 ≤ p.L.reply) (big : P ≤ p.B)
    {hs : List Point} {n m : Nat} (dests : Point.dests p hs = true)
    {I : Nat → List U256 → List ByteArray → Nat → Cfg → Prop} (gives : Gives M hs I)
    (keep : KeepGas p M Q entrySubstate.logs hs n I) {F0 : Facts} (hF : ∀ e, p.L.Hold M e → F0.Hold M e)
    {stops : SFrame → Bool} (sent : Q.At M (.start M entry))
    (tree : ∀ e, p.L.Hold M e → ((explore p stops m { facts := F0 }).bind (arrive p.L hs none)).holds
      (fun s c => ∀ g ≤ M.gas, I s.pc (s.stack.map (W.eval M e)) (s.out.map (bytesOf M e)) g c) Q M entrySubstate.logs e
      (.start M entry))
    {calls : List OutCall} {last : Frame} {runChild : MessageRunner Spec.F Nat M.gas}
    (path : Path runChild (firstFrame M entry entrySubstate) calls last) (real : ∀ oc ∈ calls, RealCall p.L oc) :
    Good p M Q calls last := by
  refine explore_sound code stops m { facts := F0 } (fun s e c => (arrive p.L hs none s).holds
      (fun s c => ∀ g ≤ M.gas, I s.pc (s.stack.map (W.eval M e)) (s.out.map (bytesOf M e)) g c) Q M entrySubstate.logs e c)
    .start (.start M entry) _
    (sat_start holds hF) sent (fun s' e₁ c' evm' sat' sent' known => ?_)
    (fun e he => (Tree.holds_bind _ _ _ _).mp (tree e he.hold)) runChild calls last path real
  have back := known e₁ (.refl sat'.hold)
  unfold arrive at back
  rw [Bool.cond_true] at back
  split at back
  · rename_i k h' hk
    obtain ⟨-, hh, fit'⟩ := number_spec hk
    exact covers code all big dests gives keep _ rfl hh fit' sat' sent' (back _ (by have := sat'.fix.fits; omega))
  · exact back.elim

/-- Every run of the message meets the goal, when the tree of the start and those of the points pass the tests of a
plan. Nothing but the facts of the message is known at the points. -/
theorem good_of_check {S : Setting} {plan : Plan} {entry : TransactionState} {entrySubstate : Substate}
    (code : p.Fits M) (holds : p.Holds M) (all : 2 ^ 138 ≤ p.L.reply) (big : P ≤ p.B)
    {hs : List Point} {n m : Nat} (dests : Point.dests p hs = true) (plain : Point.plain hs = true) {F0 : Facts}
    (hF : ∀ e, p.L.Hold M e → F0.Hold M e) {stops : SFrame → Bool} (fits : plan.Fits S Q M entrySubstate.logs)
    (start : S.start = .of entry M.currentTarget) (inv : S.inv [])
    (sent : ∀ s, (World.of entry M.currentTarget).Is M.currentTarget s → Q.sent [] s)
    (first : ((explore p stops m { facts := F0 }).bind (arrive p.L hs none)).follow p.L plan (fun _ _ => true)
      (.start F0 none) = true)
    (turns : ∀ h ∈ hs, (tree p hs n h).follow p.L plan (fun _ _ => true) { facts := F0 } = true)
    {calls : List OutCall} {last : Frame} {runChild : MessageRunner Spec.F Nat M.gas}
    (path : Path runChild (firstFrame M entry entrySubstate) calls last) (real : ∀ oc ∈ calls, RealCall p.L oc) :
    Good p M Q calls last := by
  refine good (n := n) (m := m) (stops := stops) code holds all big dests (I := fun _ _ _ _ c => S.inv c.done)
    (gives_of_plain plain)
    (fun i h hi e c g hold _ _ inv => ?_) hF sent (fun e hold => ?_) path real
  · refine Tree.holds_of_follow fits hold (fun _ _ _ _ _ inv _ _ => inv) (turns h (List.mem_of_getElem? hi)) ?_ inv
    exact ⟨hF e hold, (fun _ _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun h => nomatch h),
      (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩
  · exact Tree.holds_of_follow fits hold (fun _ _ _ _ _ inv _ _ => inv) first
      (knows_start start (hF e hold) fun _ h => nomatch h) inv

end Point

end AaveV3EthereumVerify.Proofs.Sym
