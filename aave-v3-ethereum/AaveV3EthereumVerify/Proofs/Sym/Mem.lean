import AaveV3EthereumVerify.Proofs.Sym.Facts
import EthLib.Execution.Proofs.Evm.Logic.NatCode
import EthLib.Execution.Proofs.Evm.Logic.Region
import EthLib.Execution.Proofs.Evm.Logic.Known

/-!
# Symbolic memory (`AaveV3EthereumVerify.Proofs.Sym.Mem`)

A memory is the list of its writes, the newest first. A read walks down this list and collects the pieces
that it finds. It gives up when the facts do not show how a write and the range that it reads lie.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address byteAtOrZero eq_of_byteAtOrZero byteAtOrZero_append
  byteAtOrZero_of_size_le)
open EthLib.Execution.Evm
open AaveV3EthereumVerify.Spec

/-- Where copied bytes come from. -/
inductive Src where
  | calldata
  /-- Return data number `k`. -/
  | ret (k : Nat)
  | code
  deriving DecidableEq, Repr

def Src.bytes (M : Msg) (e : Env) : Src → ByteArray
  | .calldata => M.calldata
  | .ret k => e.b k
  | .code => M.code

/-- What one write puts into memory. -/
inductive Chunk where
  /-- The 32 bytes of a word. -/
  | word (v : W)
  /-- `len` bytes of a source from `start`, with zeros past its end. -/
  | data (src : Src) (start len : W)
  /-- The start of return data number `k`, but at most `max` bytes. -/
  | out (k : Nat) (max : W)
  deriving Repr

def Chunk.size (M : Msg) (e : Env) : Chunk → Nat
  | .word _ => 32
  | .data _ _ n => (n.eval M e).toNat
  | .out k n => min (n.eval M e).toNat (e.b k).size

def Chunk.byte (M : Msg) (e : Env) (j : Nat) : Chunk → UInt8
  | .word v => byteAtOrZero (wordBytes (v.eval M e)) j
  | .data src s _ => byteAtOrZero (src.bytes M e) ((s.eval M e).toNat + j)
  | .out k _ => byteAtOrZero (e.b k) j

/-- The writes to memory, the newest first, each one with its address. -/
abbrev Mem := List (W × Chunk)

/-- Byte `i` of the memory. -/
def Mem.at (M : Msg) (e : Env) (i : Nat) : Mem → UInt8
  | [] => 0
  | (a, c) :: m =>
    if (a.eval M e).toNat ≤ i ∧ i < (a.eval M e).toNat + c.size M e then
      c.byte M e (i - (a.eval M e).toNat)
    else Mem.at M e i m

/-- Every write that is not empty lies within the first `size` bytes. -/
def Mem.Within (M : Msg) (e : Env) (size : Nat) (m : Mem) : Prop :=
  ∀ w ∈ m, w.2.size M e = 0 ∨ (w.1.eval M e).toNat + w.2.size M e ≤ size

/-- A piece of bytes that a read finds. -/
inductive Piece where
  /-- The 32 bytes of a word. -/
  | word (v : W)
  /-- `len` bytes of a word from its byte `start`. -/
  | part (v : W) (start len : Nat)
  /-- `len` bytes of a source from `start`, with zeros past its end. -/
  | src (s : Src) (start len : W)
  | zeros (len : W)
  deriving Repr

def Piece.bytes (M : Msg) (e : Env) : Piece → ByteArray
  | .word v => wordBytes (v.eval M e)
  | .part v s n => bufferBytes (wordBytes (v.eval M e)) s n
  | .src s a n => bufferBytes (s.bytes M e) (a.eval M e).toNat (n.eval M e).toNat
  | .zeros n => bufferBytes .empty 0 (n.eval M e).toNat

/-- The bytes of pieces, one after the other. -/
def bytesOf (M : Msg) (e : Env) : List Piece → ByteArray
  | [] => .empty
  | p :: ps => p.bytes M e ++ bytesOf M e ps

variable {M : Msg} {e : Env} {L : Limits} {F : Facts}

/-- The size of a write, when the facts give it. -/
def Chunk.len (L : Limits) (F : Facts) : Chunk → Option W
  | .word _ => some (.lit 32)
  | .data _ _ n => some n
  | .out k n => bif n.le L F (.rsize k) then some n else bif (W.rsize k).le L F n then some (.rsize k)
    else none

theorem Limits.Hold.rsize (hL : L.Hold M e) (k : Nat) :
    ((W.rsize k).eval M e).toNat = (e.b k).size := by
  show (BitVec.ofNat 256 (e.b k).size).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (hL.reply k) hL.small)

theorem Chunk.len_sound (hL : L.Hold M e) (hF : F.Hold M e) {c : Chunk} {n : W}
    (h : c.len L F = some n) : (n.eval M e).toNat = c.size M e := by
  unfold Chunk.len at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · rename_i k n'
    cases h1 : n'.le L F (.rsize k) with
    | true =>
      rw [h1] at h
      cases h
      have := W.le_sound hL hF h1
      rw [hL.rsize] at this
      exact (Nat.min_eq_left this).symm
    | false =>
      rw [h1] at h
      cases h2 : (W.rsize k).le L F n' with
      | true =>
        rw [h2] at h
        cases h
        have := W.le_sound hL hF h2
        rw [hL.rsize] at this ⊢
        exact (Nat.min_eq_right this).symm
      | false => rw [h2] at h; cases h

/-- The bytes `[d, d + n)` of a write. -/
def Chunk.piece (L : Limits) (F : Facts) (d : Nat) (n : W) : Chunk → Option Piece
  | .word v => match n with
    | .lit n => bif Nat.beq d 0 && Nat.beq (n % P) 32 then some (.word v) else some (.part v d (n % P))
    | n => bif v.same (.lit 0) then some (.zeros n) else none
  | .data s a _ =>
    bif Nat.blt ((a.range L F).2 + d) P then some (.src s (W.addK d a) n) else none
  | .out k _ => bif Nat.blt d P then some (.src (.ret k) (.lit d) n) else none

theorem size_wordBytes' (x : U256) : (wordBytes x).size = 32 := size_wordBytes x

/-- The bytes of the word 0. -/
theorem byteAtOrZero_zeroWord (j : Nat) : byteAtOrZero (wordBytes ((W.lit 0).eval M e)) j = 0 := by
  show byteAtOrZero (wordBytes 0) j = 0
  by_cases hj : j < 32
  · have key : ∀ j < 32, byteAtOrZero (wordBytes 0) j = 0 := by decide
    exact key j hj
  · exact byteAtOrZero_of_size_le (by rw [size_wordBytes]; omega)

theorem Chunk.piece_sound (hL : L.Hold M e) (hF : F.Hold M e) {c : Chunk} {d : Nat} {n : W} {p : Piece}
    (h : c.piece L F d n = some p) : (p.bytes M e).size = (n.eval M e).toNat ∧
      ∀ j < (n.eval M e).toNat, byteAtOrZero (p.bytes M e) j = c.byte M e (d + j) := by
  unfold Chunk.piece at h
  split at h
  · split at h
    · rename_i v n'
      have hn : ((W.lit n').eval M e).toNat = n' % P := by simp [P]
      rw [hn]
      cases h1 : (Nat.beq d 0 && Nat.beq (n' % P) 32) with
      | true =>
        rw [h1] at h
        cases h
        obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h1
        rw [Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3]
        exact ⟨size_wordBytes _, fun j _ => by rw [Nat.zero_add]; rfl⟩
      | false =>
        rw [h1] at h
        cases h
        refine ⟨size_bufferBytes .., fun j hj => ?_⟩
        show byteAtOrZero (bufferBytes _ _ _) j = _
        rw [byteAtOrZero_bufferBytes, ite_eq_left hj]
        rfl
    · rename_i v _ _
      cases h1 : v.same (.lit 0) with
      | false => rw [h1] at h; cases h
      | true =>
        rw [h1] at h
        cases h
        refine ⟨size_bufferBytes .., fun j hj => ?_⟩
        show byteAtOrZero (bufferBytes _ _ _) j = byteAtOrZero (wordBytes (v.eval M e)) _
        rw [byteAtOrZero_bufferBytes, ite_eq_left hj, W.eq_of_same h1]
        exact (byteAtOrZero_zeroWord _).symm
  · rename_i s a _
    cases h1 : Nat.blt ((a.range L F).2 + d) P with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      cases h
      have h2 : (a.range L F).2 + d < P := Nat.le_of_ble_eq_true h1
      have h3 := (W.range_has hL hF a).2
      have h4 : ((W.addK d a).eval M e).toNat = (a.eval M e).toNat + d := by
        rw [W.eval_addK, BitVec.toNat_add, BitVec.toNat_ofNat]
        show (d % P + _) % P = _
        rw [Nat.mod_eq_of_lt (a := d) (Nat.lt_of_le_of_lt (Nat.le_add_left ..) h2),
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_comm _ _ ▸ Nat.add_le_add_right h3 d) h2),
          Nat.add_comm]
      refine ⟨size_bufferBytes .., fun j hj => ?_⟩
      show byteAtOrZero (bufferBytes _ _ _) j = _
      rw [byteAtOrZero_bufferBytes, ite_eq_left hj, h4, Nat.add_assoc]
      rfl
  · rename_i k _
    cases h1 : Nat.blt d P with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      cases h
      have h2 : d < P := Nat.le_of_ble_eq_true h1
      refine ⟨size_bufferBytes .., fun j hj => ?_⟩
      show byteAtOrZero (bufferBytes _ (BitVec.ofNat 256 d).toNat _) j = _
      rw [byteAtOrZero_bufferBytes, ite_eq_left hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
      rfl

/-- The word says that `top` is not above `border` if `x < y`, which is a fact. -/
def W.caps (F : Facts) (top border w : W) : Bool :=
  match w with
  | .bin .and (.bin .lt x y) (.bin .gt u v) =>
    (F.find (.bin .lt x y) == some true) && (u.same top && v.same border)
  | _ => false

theorem W.caps_sound (hF : F.Hold M e) {top border w : W} (h : W.caps F top border w = true) (zero : w.eval M e = 0) :
    (top.eval M e).toNat ≤ (border.eval M e).toNat := by
  unfold W.caps at h
  split at h
  · rename_i x y u v
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h2
    have lt : (x.eval M e).toNat < (y.eval M e).toNat :=
      (W.true_iff (.bin .lt x y)).mpr ((Facts.find_sound hF (beq_iff_eq.mp h1)).mpr rfl)
    rw [← W.eq_of_same h2, ← W.eq_of_same h3]
    refine Nat.le_of_not_lt fun gt => ?_
    have zero : (if (x.eval M e).toNat < (y.eval M e).toNat then (1 : U256) else 0) &&&
      (if (v.eval M e).toNat < (u.eval M e).toNat then (1 : U256) else 0) = 0 := zero
    rw [ite_eq_left lt, ite_eq_left gt] at zero
    exact absurd zero (by decide)
  · cases h

/-- The facts say that `[p, p + lim)` lies within `[a, a + n)`, in just these words. -/
def W.inRange (F : Facts) (p lim a n : W) : Bool :=
  (F.find (.bin .lt p a) == some false) && F.any fun f => !f.2 && W.caps F (W.add' p lim) (W.add' a n) f.1

theorem W.inRange_sound (hF : F.Hold M e) {p lim a n : W} (h : W.inRange F p lim a n = true) :
    (a.eval M e).toNat ≤ (p.eval M e).toNat ∧
      (p.eval M e + lim.eval M e).toNat ≤ (a.eval M e + n.eval M e).toNat := by
  obtain ⟨before, after⟩ := Bool.and_eq_true_iff.mp h
  have before := mt (Facts.find_sound hF (beq_iff_eq.mp before)).mp (fun h => nomatch h)
  have before := mt (W.true_iff (.bin .lt p a)).mp before
  refine ⟨Nat.le_of_not_lt before, ?_⟩
  obtain ⟨⟨w, b⟩, hf, test⟩ := List.any_eq_true.mp after
  cases b with
  | true => cases test
  | false =>
    have zero : w.eval M e = 0 := Classical.not_not.mp (mt (hF _ hf).mp (fun h => nomatch h))
    have := W.caps_sound hF test zero
    rwa [W.eval_add', W.eval_add'] at this

/-- The `n` bytes of copied data from byte `d` on. -/
def Chunk.from (d n : W) : Chunk → Option Piece
  | .data s a _ => bif a.same (.lit 0) then some (.src s d n) else none
  | _ => none

theorem Chunk.from_sound {c : Chunk} {d n : W} {q : Piece} (h : c.from d n = some q) :
    (q.bytes M e).size = (n.eval M e).toNat ∧
      ∀ j < (n.eval M e).toNat, byteAtOrZero (q.bytes M e) j = c.byte M e ((d.eval M e).toNat + j) := by
  unfold Chunk.from at h
  split at h
  · rename_i s a _
    cases h1 : a.same (.lit 0) with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      cases h
      refine ⟨size_bufferBytes .., fun j hj => ?_⟩
      show byteAtOrZero (bufferBytes _ _ _) j = byteAtOrZero _ ((a.eval M e).toNat + _)
      rw [byteAtOrZero_bufferBytes, ite_eq_left hj, W.eq_of_same h1]
      show _ = byteAtOrZero _ (0 + _)
      rw [Nat.zero_add]
  · cases h

/-- The bytes at `p`, up to the next border but at most `lim`, and how many there are. -/
def Mem.take (L : Limits) (F : Facts) (p : W) : Mem → W → Option (Piece × W)
  | [], lim => some (.zeros lim, lim)
  | (a, c) :: m, lim =>
    match W.sub' p a with
    | .lit d =>
      bif Nat.blt (d % P) (2 ^ 255) then
        -- The write starts `d` bytes before `p`.
        match c.len L F with
        | none => none
        | some n =>
          bif n.le L F (.lit d) then Mem.take L F p m lim
          else bif (W.lit d).le L F n then
            let rest := W.sub' n (.lit d)
            bif lim.le L F rest then (c.piece L F (d % P) lim).map (·, lim)
            else bif rest.le L F lim then (c.piece L F (d % P) rest).map (·, rest)
            else none
          else none
      else
        -- The write starts after `p`.
        bif lim.le L F (.lit (P - d % P)) then Mem.take L F p m lim
        else bif (W.lit (P - d % P)).le L F lim then Mem.take L F p m (.lit (P - d % P))
        else none
    | _ =>
      bif (W.add' p lim).le L F a then Mem.take L F p m lim
      else match c.len L F with
        | none => none
        | some n => bif (W.add' a n).le L F p then Mem.take L F p m lim
          -- The write starts within the range.
          else bif p.le L F a && a.le L F (W.add' p lim) then Mem.take L F p m (W.sub' a p)
          else bif W.inRange F p lim a n then (c.from (W.sub' p a) lim).map (·, lim) else none

theorem Mem.at_cons (a : W) (c : Chunk) (m : Mem) (i : Nat) : Mem.at M e i ((a, c) :: m) =
    if (a.eval M e).toNat ≤ i ∧ i < (a.eval M e).toNat + c.size M e then
      c.byte M e (i - (a.eval M e).toNat)
    else Mem.at M e i m := rfl

theorem Mem.at_cons_of_apart {a : W} {c : Chunk} {m : Mem} {i : Nat}
    (h : c.size M e = 0 ∨ i < (a.eval M e).toNat ∨ (a.eval M e).toNat + c.size M e ≤ i) :
    Mem.at M e i ((a, c) :: m) = Mem.at M e i m := by
  rw [Mem.at_cons]
  refine ite_eq_right ?_
  omega

theorem toNat_add_of {x y : U256} {S : Nat} (h : x.toNat + y.toNat ≤ S) (hS : S < 2 ^ 255) :
    (x + y).toNat = x.toNat + y.toNat := by
  have : x.toNat + y.toNat < 2 ^ 256 := by omega
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt this

theorem Mem.take_sound (hL : L.Hold M e) (hF : F.Hold M e) {S : Nat} (hS : S < 2 ^ 255) {p : W} :
    ∀ {m : Mem} {lim : W} {q : Piece} {t : W}, Mem.Within M e S m →
      ((lim.eval M e).toNat = 0 ∨ (p.eval M e).toNat + (lim.eval M e).toNat ≤ S) →
      Mem.take L F p m lim = some (q, t) →
      (t.eval M e).toNat ≤ (lim.eval M e).toNat ∧ (q.bytes M e).size = (t.eval M e).toNat ∧
        ∀ j < (t.eval M e).toNat,
          byteAtOrZero (q.bytes M e) j = Mem.at M e ((p.eval M e).toNat + j) m := by
  intro m
  induction m with
  | nil =>
    intro lim q t _ _ h
    cases h
    refine ⟨Nat.le_refl _, size_bufferBytes .., fun j hj => ?_⟩
    show byteAtOrZero (bufferBytes _ _ _) j = 0
    rw [byteAtOrZero_bufferBytes, ite_eq_left hj]
    rfl
  | cons w m ih =>
    obtain ⟨a, c⟩ := w
    intro lim q t hm hp h
    have hm' : Mem.Within M e S m := fun w hw => hm w (List.mem_cons_of_mem _ hw)
    have hc : c.size M e = 0 ∨ (a.eval M e).toNat + c.size M e ≤ S := hm (a, c) List.mem_cons_self
    have hPlim := (lim.eval M e).isLt
    have hPp := (p.eval M e).isLt
    have hPa := (a.eval M e).isLt
    -- The write does not touch the range, so the read goes on below it.
    have skip : ∀ {lim' : W}, (lim'.eval M e).toNat ≤ (lim.eval M e).toNat →
        (∀ j < (lim'.eval M e).toNat, c.size M e = 0 ∨
          (p.eval M e).toNat + j < (a.eval M e).toNat ∨
          (a.eval M e).toNat + c.size M e ≤ (p.eval M e).toNat + j) →
        Mem.take L F p m lim' = some (q, t) →
        (t.eval M e).toNat ≤ (lim.eval M e).toNat ∧ (q.bytes M e).size = (t.eval M e).toNat ∧
        ∀ j < (t.eval M e).toNat,
          byteAtOrZero (q.bytes M e) j = Mem.at M e ((p.eval M e).toNat + j) ((a, c) :: m) := by
      intro lim' hle apart h
      obtain ⟨h1, h2, h3⟩ := ih hm' (by omega) h
      refine ⟨by omega, h2, fun j hj => ?_⟩
      rw [h3 j hj, Mem.at_cons_of_apart (apart j (by omega))]
    unfold Mem.take at h
    split at h
    · rename_i d hd
      have hsub : p.eval M e = a.eval M e + BitVec.ofNat 256 d := by
        have := W.eval_sub' (M := M) (e := e) p a
        rw [hd] at this
        rw [show BitVec.ofNat 256 d = p.eval M e - a.eval M e from this]
        rw [BitVec.add_comm, BitVec.sub_add_cancel]
      have hd' : ((W.lit d).eval M e).toNat = d % P := by simp [P]
      have hdP : d % P < P := Nat.mod_lt _ (by unfold P; omega)
      have hpN : (p.eval M e).toNat = ((a.eval M e).toNat + d % P) % P := by
        rw [hsub, BitVec.toNat_add, BitVec.toNat_ofNat]
      cases h1 : Nat.blt (d % P) (2 ^ 255) with
      | true =>
        have h1' : d % P < 2 ^ 255 := Nat.le_of_ble_eq_true h1
        rw [h1] at h
        simp only [Bool.cond_true] at h
        split at h
        · cases h
        · rename_i n hn
          have hsz := Chunk.len_sound hL hF hn
          -- Unless the write is empty, `p` is `d` bytes past its start.
          have hpos : c.size M e ≠ 0 → (p.eval M e).toNat = (a.eval M e).toNat + d % P := by
            intro hz
            rw [hpN]
            exact Nat.mod_eq_of_lt (by unfold P at *; omega)
          cases h2 : n.le L F (.lit d) with
          | true =>
            rw [h2] at h
            have h2' := W.le_sound hL hF h2
            rw [hsz, hd'] at h2'
            exact skip (Nat.le_refl _) (fun j _ => by omega) h
          | false =>
            rw [h2] at h
            simp only [Bool.cond_false] at h
            cases h3 : (W.lit d).le L F n with
            | false => rw [h3] at h; cases h
            | true =>
              rw [h3] at h
              have h3' := W.le_sound hL hF h3
              rw [hsz, hd'] at h3'
              have hrest : ((W.sub' n (.lit d)).eval M e).toNat = c.size M e - d % P := by
                have hnP := (n.eval M e).isLt
                rw [W.eval_sub', BitVec.toNat_sub, hd', hsz]
                rw [hsz] at hnP
                unfold P at *
                omega
              -- Bytes `[d, d + k)` of the write, for `k` at most what is left of it.
              have found : ∀ {k : W}, (k.eval M e).toNat ≤ (lim.eval M e).toNat →
                  (k.eval M e).toNat ≤ c.size M e - d % P →
                  (c.piece L F (d % P) k).map (·, k) = some (q, t) →
                  (t.eval M e).toNat ≤ (lim.eval M e).toNat ∧
                  (q.bytes M e).size = (t.eval M e).toNat ∧
                  ∀ j < (t.eval M e).toNat, byteAtOrZero (q.bytes M e) j =
                    Mem.at M e ((p.eval M e).toNat + j) ((a, c) :: m) := by
                intro k hk1 hk2 h
                obtain ⟨q', hq', h⟩ := Option.map_eq_some_iff.mp h
                cases h
                obtain ⟨hs, hb⟩ := Chunk.piece_sound hL hF hq'
                refine ⟨hk1, hs, fun j hj => ?_⟩
                have hp' := hpos (by omega)
                rw [hb j hj]
                rw [Mem.at_cons, ite_eq_left (by omega)]
                congr 1
                omega
              simp only [Bool.cond_true] at h
              cases h4 : lim.le L F (W.sub' n (.lit d)) with
              | true =>
                rw [h4] at h
                have h4' := W.le_sound hL hF h4
                rw [hrest] at h4'
                exact found (Nat.le_refl _) h4' h
              | false =>
                rw [h4] at h
                simp only [Bool.cond_false] at h
                cases h5 : (W.sub' n (.lit d)).le L F lim with
                | false => rw [h5] at h; cases h
                | true =>
                  rw [h5] at h
                  have h5' := W.le_sound hL hF h5
                  exact found h5' (Nat.le_of_eq hrest) h
      | false =>
        have h1' : 2 ^ 255 ≤ d % P := by
          rcases Nat.lt_or_ge (d % P) (2 ^ 255) with h | h
          · have : Nat.blt (d % P) (2 ^ 255) = true := Nat.ble_eq_true_of_le h
            rw [this] at h1; cases h1
          · exact h
        rw [h1] at h
        simp only [Bool.cond_false] at h
        have hk : ((W.lit (P - d % P)).eval M e).toNat = P - d % P := by
          rw [W.eval_lit, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by unfold P at *; omega)
        cases h2 : lim.le L F (.lit (P - d % P)) with
        | true =>
          rw [h2] at h
          have h2' := W.le_sound hL hF h2
          rw [hk] at h2'
          exact skip (Nat.le_refl _) (fun j hj => by unfold P at *; omega) h
        | false =>
          rw [h2] at h
          simp only [Bool.cond_false] at h
          cases h3 : (W.lit (P - d % P)).le L F lim with
          | false => rw [h3] at h; cases h
          | true =>
            rw [h3] at h
            have h3' := W.le_sound hL hF h3
            exact skip h3' (fun j hj => by rw [hk] at hj h3'; unfold P at *; omega) h
    · cases h1 : (W.add' p lim).le L F a with
      | true =>
        rw [h1] at h
        have h1' := W.le_sound hL hF h1
        rw [W.eval_add'] at h1'
        refine skip (Nat.le_refl _) (fun j hj => ?_) h
        rw [toNat_add_of (S := S) (by omega) hS] at h1'
        omega
      | false =>
        rw [h1] at h
        simp only [Bool.cond_false] at h
        split at h
        · cases h
        · rename_i n hn
          have hsz := Chunk.len_sound hL hF hn
          cases h2 : (W.add' a n).le L F p with
          | false =>
            rw [h2] at h
            simp only [Bool.cond_false] at h
            cases h3 : (p.le L F a && a.le L F (W.add' p lim)) with
            | false =>
              rw [h3] at h
              simp only [Bool.cond_false] at h
              cases h4 : W.inRange F p lim a n with
              | false => rw [h4] at h; cases h
              | true =>
                rw [h4] at h
                obtain ⟨q', hq, h⟩ := Option.map_eq_some_iff.mp h
                cases h
                obtain ⟨low, high⟩ := W.inRange_sound hF h4
                obtain ⟨hs, hb⟩ := Chunk.from_sound (M := M) (e := e) hq
                refine ⟨Nat.le_refl _, hs, fun j hj => ?_⟩
                have diff : ((W.sub' p a).eval M e).toNat = (p.eval M e).toNat - (a.eval M e).toNat := by
                  rw [W.eval_sub', BitVec.toNat_sub]
                  omega
                have hp := hp.resolve_left (by omega)
                rw [toNat_add_of (S := S) hp hS] at high
                have size : (a.eval M e + n.eval M e).toNat = (a.eval M e).toNat + c.size M e := by
                  rcases hc with hc | hc
                  · rw [BitVec.toNat_add, hsz, hc, Nat.add_zero]
                    exact Nat.mod_eq_of_lt hPa
                  · rw [toNat_add_of (S := S) (by rw [hsz]; exact hc) hS, hsz]
                rw [hb j hj, diff, Mem.at_cons, ite_eq_left (by omega)]
                congr 1
                omega
            | true =>
              rw [h3] at h
              obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp h3
              have h3 := W.le_sound hL hF h3
              have h4 := W.le_sound hL hF h4
              rw [W.eval_add'] at h4
              have sum : (p.eval M e + lim.eval M e).toNat = (p.eval M e).toNat + (lim.eval M e).toNat := by
                rcases hp with hp | hp
                · rw [BitVec.toNat_add, hp, Nat.add_zero]
                  exact Nat.mod_eq_of_lt hPp
                · exact toNat_add_of (S := S) hp hS
              have rest : ((W.sub' a p).eval M e).toNat = (a.eval M e).toNat - (p.eval M e).toNat := by
                rw [W.eval_sub', BitVec.toNat_sub]
                omega
              rw [sum] at h4
              exact skip (by omega) (fun j hj => by omega) h
          | true =>
            rw [h2] at h
            have h2' := W.le_sound hL hF h2
            rw [W.eval_add'] at h2'
            refine skip (Nat.le_refl _) (fun j hj => ?_) h
            rcases hc with hc | hc
            · exact .inl hc
            · rw [toNat_add_of (S := S) (by omega) hS, hsz] at h2'
              omega

/-! ## Reads -/

/-- The pieces of the `n` bytes from `p`, at most `fuel` of them. -/
def Mem.slice (L : Limits) (F : Facts) (m : Mem) : Nat → W → W → Option (List Piece)
  | 0, _, n => bif n.same (.lit 0) then some [] else none
  | fuel + 1, p, n =>
    bif n.same (.lit 0) then some [] else
      match Mem.take L F p m n with
      | some (q, t) => (Mem.slice L F m fuel (W.add' p t) (W.sub' n t)).map (q :: ·)
      | none => none

theorem Mem.slice_sound (hL : L.Hold M e) (hF : F.Hold M e) {S : Nat} (hS : S < 2 ^ 255) {m : Mem}
    (hm : Mem.Within M e S m) : ∀ {fuel : Nat} {p n : W} {ps : List Piece},
      ((n.eval M e).toNat = 0 ∨ (p.eval M e).toNat + (n.eval M e).toNat ≤ S) →
      Mem.slice L F m fuel p n = some ps →
      (bytesOf M e ps).size = (n.eval M e).toNat ∧ ∀ j < (n.eval M e).toNat,
        byteAtOrZero (bytesOf M e ps) j = Mem.at M e ((p.eval M e).toNat + j) m := by
  have empty : ∀ {p n : W}, n.same (.lit 0) = true →
      (bytesOf M e []).size = (n.eval M e).toNat ∧ ∀ j < (n.eval M e).toNat,
        byteAtOrZero (bytesOf M e []) j = Mem.at M e ((p.eval M e).toNat + j) m := by
    intro p n h
    rw [W.eq_of_same h]
    exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  intro fuel
  induction fuel with
  | zero =>
    intro p n ps _ h
    unfold Mem.slice at h
    cases h1 : n.same (.lit 0) with
    | true => rw [h1] at h; cases h; exact empty h1
    | false => rw [h1] at h; cases h
  | succ fuel ih =>
    intro p n ps hp h
    unfold Mem.slice at h
    cases h1 : n.same (.lit 0) with
    | true => rw [h1] at h; cases h; exact empty h1
    | false =>
      rw [h1] at h
      simp only [Bool.cond_false] at h
      split at h
      · rename_i q t hq
        obtain ⟨ps', hps, h⟩ := Option.map_eq_some_iff.mp h
        cases h
        obtain ⟨hle, hsz, hby⟩ := Mem.take_sound hL hF hS hm hp hq
        have hn := (n.eval M e).isLt
        have hsub : ((W.sub' n t).eval M e).toNat = (n.eval M e).toNat - (t.eval M e).toNat := by
          rw [W.eval_sub', BitVec.toNat_sub]
          omega
        have hadd : (n.eval M e).toNat ≠ 0 →
            ((W.add' p t).eval M e).toNat = (p.eval M e).toNat + (t.eval M e).toNat := by
          intro h0
          rw [W.eval_add']
          exact toNat_add_of (S := S) (by omega) hS
        obtain ⟨hsz', hby'⟩ := ih (p := W.add' p t) (n := W.sub' n t) (by
          rcases Nat.eq_zero_or_pos (n.eval M e).toNat with h0 | h0
          · left; omega
          · rw [hsub, hadd (by omega)]; omega) hps
        have hs : (bytesOf M e (q :: ps')).size = (n.eval M e).toNat := by
          show (q.bytes M e ++ bytesOf M e ps').size = _
          rw [ByteArray.size_append, hsz, hsz', hsub]
          omega
        refine ⟨hs, fun j hj => ?_⟩
        show byteAtOrZero (q.bytes M e ++ bytesOf M e ps') j = _
        rw [byteAtOrZero_append]
        by_cases hjt : j < (t.eval M e).toNat
        · rw [ite_eq_left (by omega)]
          exact hby j hjt
        · rw [ite_eq_right (by omega), hsz, hby' _ (by omega), hadd (by omega)]
          congr 1
          omega
      · cases h

/-- The pieces that a read finds before it gives up, and the range that is left. -/
def Mem.known (L : Limits) (F : Facts) (m : Mem) : Nat → W → W → List Piece × (W × W)
  | 0, p, n => ([], (p, n))
  | fuel + 1, p, n =>
    bif n.same (.lit 0) then ([], (p, n)) else
      match Mem.take L F p m n with
      | some (q, t) =>
        let r := Mem.known L F m fuel (W.add' p t) (W.sub' n t)
        (q :: r.1, r.2)
      | none => ([], (p, n))

theorem Mem.known_sound (hL : L.Hold M e) (hF : F.Hold M e) {S : Nat} (hS : S < 2 ^ 255) {m : Mem}
    (hm : Mem.Within M e S m) : ∀ {fuel : Nat} {p n : W},
      ((n.eval M e).toNat = 0 ∨ (p.eval M e).toNat + (n.eval M e).toNat ≤ S) →
      let r := Mem.known L F m fuel p n
      (bytesOf M e r.1).size + (r.2.2.eval M e).toNat = (n.eval M e).toNat ∧
        ((p.eval M e).toNat + (n.eval M e).toNat ≤ S →
          (r.2.1.eval M e).toNat = (p.eval M e).toNat + (bytesOf M e r.1).size) ∧
        ∀ j < (bytesOf M e r.1).size,
          byteAtOrZero (bytesOf M e r.1) j = Mem.at M e ((p.eval M e).toNat + j) m := by
  have nothing : ∀ {p n : W},
      (bytesOf M e []).size + (n.eval M e).toNat = (n.eval M e).toNat ∧
        ((p.eval M e).toNat + (n.eval M e).toNat ≤ S →
          (p.eval M e).toNat = (p.eval M e).toNat + (bytesOf M e []).size) ∧
        ∀ j < (bytesOf M e []).size, byteAtOrZero (bytesOf M e []) j = Mem.at M e ((p.eval M e).toNat + j) m :=
    fun {p n} => ⟨Nat.zero_add _, fun _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  intro fuel
  induction fuel with
  | zero => intro p n _; exact nothing
  | succ fuel ih =>
    intro p n hp
    unfold Mem.known
    cases h1 : n.same (.lit 0) with
    | true => exact nothing
    | false =>
      simp only [Bool.cond_false]
      cases hq : Mem.take L F p m n with
      | none => exact nothing
      | some qt =>
        obtain ⟨q, t⟩ := qt
        obtain ⟨hle, hsz, hby⟩ := Mem.take_sound hL hF hS hm hp hq
        have hn := (n.eval M e).isLt
        have hsub : ((W.sub' n t).eval M e).toNat = (n.eval M e).toNat - (t.eval M e).toNat := by
          rw [W.eval_sub', BitVec.toNat_sub]
          omega
        have hadd : (p.eval M e).toNat + (n.eval M e).toNat ≤ S →
            ((W.add' p t).eval M e).toNat = (p.eval M e).toNat + (t.eval M e).toNat := by
          intro h0
          rw [W.eval_add']
          exact toNat_add_of (S := S) (by omega) hS
        have next := ih (p := W.add' p t) (n := W.sub' n t) (by
          rcases hp with h0 | h0
          · left; omega
          · rw [hsub, hadd h0]; omega)
        simp only at next ⊢
        generalize Mem.known L F m fuel (W.add' p t) (W.sub' n t) = r at next ⊢
        obtain ⟨h2, h3, h4⟩ := next
        have size : (bytesOf M e (q :: r.1)).size = (t.eval M e).toNat + (bytesOf M e r.1).size := by
          show (q.bytes M e ++ bytesOf M e r.1).size = _
          rw [ByteArray.size_append, hsz]
        refine ⟨by rw [size]; omega, fun h0 => ?_, fun j hj => ?_⟩
        · rw [h3 (by rw [hsub, hadd h0]; omega), hadd h0, size]
          omega
        · show byteAtOrZero (q.bytes M e ++ bytesOf M e r.1) j = _
          rw [byteAtOrZero_append]
          rw [size] at hj
          by_cases hjt : j < (t.eval M e).toNat
          · rw [ite_eq_left (by omega)]
            exact hby j hjt
          · rw [ite_eq_right (by omega), hsz, h4 _ (by omega), hadd (by omega)]
            congr 1
            omega

/-- All the bytes that are read: those that the executor knows, and the others. -/
theorem Mem.Is.readKnown {m : Mem} {memory : ByteArray} (bytes : ∀ i, byteAtOrZero memory i = Mem.at M e i m)
    (within : Mem.Within M e memory.size m) (hL : L.Hold M e) (hF : F.Hold M e)
    (hS : memory.size < 2 ^ 255) {fuel : Nat} {p n : W}
    (hp : (n.eval M e).toNat = 0 ∨ (p.eval M e).toNat + (n.eval M e).toNat ≤ memory.size) :
    let r := Mem.known L F m fuel p n
    (r.2.2.eval M e).toNat ≤ (n.eval M e).toNat ∧
      ((r.2.2.eval M e).toNat = 0 ∨ (r.2.1.eval M e).toNat + (r.2.2.eval M e).toNat ≤ memory.size) ∧
      memoryReadBytes memory (p.eval M e).toNat (n.eval M e).toNat =
        bytesOf M e r.1 ++ bufferBytes memory (r.2.1.eval M e).toNat (r.2.2.eval M e).toNat := by
  obtain ⟨h1, h2, h3⟩ := Mem.known_sound hL hF hS within hp (fuel := fuel)
  simp only at h1 h2 h3 ⊢
  generalize Mem.known L F m fuel p n = r at h1 h2 h3 ⊢
  rcases Nat.eq_zero_or_pos (n.eval M e).toNat with h0 | h0
  · refine ⟨by omega, .inl (by omega), ?_⟩
    have e1 : bytesOf M e r.1 = ByteArray.empty := ByteArray.size_eq_zero_iff.mp (by omega)
    have e2 : (r.2.2.eval M e).toNat = 0 := by omega
    rw [h0, e1, e2, ByteArray.empty_append]
    exact (ByteArray.size_eq_zero_iff.mp (size_bufferBytes memory _ 0)).symm
  · have hp := hp.resolve_left (by omega)
    have h2 := h2 hp
    refine ⟨by omega, .inr (by omega), ?_⟩
    apply eq_of_byteAtOrZero
    · rw [size_memoryReadBytes hp, ByteArray.size_append, size_bufferBytes]
      omega
    · intro i
      rw [byteAtOrZero_memoryReadBytes hp, byteAtOrZero_append]
      by_cases h4 : i < (bytesOf M e r.1).size
      · rw [ite_eq_left (by omega), ite_eq_left h4, h3 i h4, bytes]
      · rw [ite_eq_right h4, byteAtOrZero_bufferBytes, h2]
        by_cases h5 : i < (n.eval M e).toNat
        · rw [ite_eq_left h5, ite_eq_left (by omega)]
          congr 1
          omega
        · rw [ite_eq_right h5, ite_eq_right (by omega)]

/-- A code as one number, with its size, and the bitmap of its jump destinations. -/
structure Prog where
  n : Nat
  size : Nat
  dests : Nat

/-- The program is the code. -/
structure Prog.Is (pr : Prog) (code : ByteArray) : Prop where
  eq : code = Logic.NatCode.ofNat pr.n pr.size
  dests : ∀ d, pr.dests.testBit d = true →
    isValidJumpDest (validJumpDestinations code) d = true

/-- The `k` bytes of code from `a`, as a number. -/
def Prog.read (pr : Prog) (a k : Nat) : Nat := pr.n >>> (8 * (pr.size - (a + k))) % 256 ^ k

theorem Prog.Is.pushData {pr : Prog} {code : ByteArray} (h : pr.Is code) {pc k : Nat}
    (hk : pc + k < pr.size) : pushData code pc k = BitVec.ofNat 256 (pr.read (pc + 1) k) := by
  rw [h.eq, Logic.NatCode.pushData_ofNat _ _ _ _ hk]
  unfold Prog.read
  congr 4
  omega

theorem Prog.Is.loadWord {pr : Prog} {code : ByteArray} (h : pr.Is code) {a : Nat}
    (h0 : 0 < a) (hk : a + 32 ≤ pr.size) :
    loadWord code a 32 = BitVec.ofNat 256 (pr.read a 32) := by
  have := h.pushData (pc := a - 1) (k := 32) (by omega)
  rw [show a - 1 + 1 = a by omega] at this
  rw [← this]
  unfold EthLib.Execution.Evm.loadWord EthLib.Execution.Evm.pushData
  rw [show a - 1 + 1 = a by omega]

/-- The word that a piece of 32 bytes is. -/
def Piece.word? (pr : Prog) : Piece → Option W
  | .word v => some v
  | .part .. => none
  | .src .calldata a n => bif n.same (.lit 32) then some (.cdload a) else none
  | .src (.ret k) a n => bif n.same (.lit 32) then some (.rload k a) else none
  | .src .code (.lit a) n =>
    bif n.same (.lit 32) && Nat.blt 0 a && Nat.ble (a + 32) pr.size && Nat.blt a P then
      some (.lit (pr.read a 32)) else none
  | .src .code _ _ => none
  | .zeros n => bif n.same (.lit 32) then some (.lit 0) else none

/-- The word of memory at `p`. -/
def Mem.load (L : Limits) (F : Facts) (pr : Prog) (m : Mem) (p : W) : Option W :=
  match Mem.take L F p m (.lit 32) with
  | some (q, _) => q.word? pr
  | none => none

theorem loadWord_eq (data : ByteArray) (a : Nat) :
    loadWord (bufferBytes data a 32) 0 32 = loadWord data a 32 := by
  unfold loadWord
  congr 2
  rw [bufferRead_eq, bufferRead_eq]
  refine List.map_congr_left fun i hi => ?_
  rw [Nat.zero_add, byteAtOrZero_bufferBytes, ite_eq_left (List.mem_range.mp hi)]

theorem loadWord_zeros : loadWord (bufferBytes .empty 0 32) 0 32 = 0 := by
  rw [loadWord_eq]
  decide

theorem Piece.word?_sound {pr : Prog} (hpr : pr.Is M.code) {q : Piece} {v : W}
    (h : q.word? pr = some v) : (q.bytes M e).size = 32 ∧
      loadWord (q.bytes M e) 0 32 = v.eval M e := by
  unfold Piece.word? at h
  split at h
  · cases h
    refine ⟨size_wordBytes _, ?_⟩
    exact Logic.loadWord_wordBytes _
  · cases h
  · rename_i a n
    cases h1 : n.same (.lit 32) with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h; cases h
      rw [W.eq_of_same h1]
      exact ⟨size_bufferBytes .., loadWord_eq ..⟩
  · rename_i a n
    cases h1 : n.same (.lit 32) with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h; cases h
      rw [W.eq_of_same h1]
      exact ⟨size_bufferBytes .., loadWord_eq ..⟩
  · rename_i a n
    cases h1 : (n.same (.lit 32) && Nat.blt 0 a && Nat.ble (a + 32) pr.size && Nat.blt a P) with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h; cases h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h1
      obtain ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h1
      obtain ⟨h1, h4⟩ := Bool.and_eq_true_iff.mp h1
      have h2 : a < P := Nat.le_of_ble_eq_true h2
      rw [W.eq_of_same h1]
      refine ⟨size_bufferBytes .., (loadWord_eq ..).trans ?_⟩
      have h5 : ((W.lit a).eval M e).toNat = a := by
        rw [W.eval_lit, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt h2
      rw [h5]
      exact hpr.loadWord (Nat.le_of_ble_eq_true h4) (Nat.le_of_ble_eq_true h3)
  · cases h
  · rename_i n
    cases h1 : n.same (.lit 32) with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h; cases h
      rw [W.eq_of_same h1]
      exact ⟨size_bufferBytes .., loadWord_zeros⟩

/-! ## The memory of a frame -/

/-- `memory` holds what `m` says. -/
structure Mem.Is (M : Msg) (e : Env) (m : Mem) (memory : ByteArray) : Prop where
  bytes : ∀ i, byteAtOrZero memory i = Mem.at M e i m
  within : Mem.Within M e memory.size m
  words : memory.size % 32 = 0

variable {m : Mem} {memory : ByteArray}

theorem Mem.Is.empty : Mem.Is M e [] .empty :=
  ⟨fun _ => rfl, (fun _ h => nomatch h), rfl⟩

theorem Mem.Is.read (h : Mem.Is M e m memory) (hL : L.Hold M e) (hF : F.Hold M e)
    (hS : memory.size < 2 ^ 255) {fuel : Nat} {p n : W} {ps : List Piece}
    (hp : (n.eval M e).toNat = 0 ∨ (p.eval M e).toNat + (n.eval M e).toNat ≤ memory.size)
    (hs : Mem.slice L F m fuel p n = some ps) :
    memoryReadBytes memory (p.eval M e).toNat (n.eval M e).toNat = bytesOf M e ps := by
  obtain ⟨h1, h2⟩ := Mem.slice_sound hL hF hS h.within hp hs
  rcases Nat.eq_zero_or_pos (n.eval M e).toNat with h0 | h0
  · rw [h0] at h1 ⊢
    rw [ByteArray.size_eq_zero_iff.mp h1]
    rfl
  · have hp' : (p.eval M e).toNat + (n.eval M e).toNat ≤ memory.size := by omega
    apply eq_of_byteAtOrZero
    · rw [size_memoryReadBytes hp', h1]
    · intro i
      rw [byteAtOrZero_memoryReadBytes hp']
      split
      · rename_i hi
        rw [h2 i hi, h.bytes]
      · rename_i hi
        exact (byteAtOrZero_of_size_le (by omega)).symm

theorem Mem.Is.load (h : Mem.Is M e m memory) (hL : L.Hold M e) (hF : F.Hold M e)
    {pr : Prog} (hpr : pr.Is M.code) (hS : memory.size < 2 ^ 255) {p v : W}
    (hp : (p.eval M e).toNat + 32 ≤ memory.size) (hs : Mem.load L F pr m p = some v) :
    loadWord (memoryReadBytes memory (p.eval M e).toNat 32) 0 32 = v.eval M e := by
  unfold Mem.load at hs
  split at hs
  · rename_i q t hq
    have h32 : ((W.lit 32).eval M e).toNat = 32 := rfl
    obtain ⟨h1, h2, h3⟩ := Mem.take_sound hL hF hS h.within (.inr (by rw [h32]; exact hp)) hq
    obtain ⟨h4, h5⟩ := Piece.word?_sound hpr hs
    rw [← h5]
    congr 1
    apply eq_of_byteAtOrZero
    · rw [size_memoryReadBytes hp, h4]
    · intro i
      rw [byteAtOrZero_memoryReadBytes hp]
      split
      · rename_i hi
        rw [h3 i (by omega), h.bytes]
      · rename_i hi
        exact (byteAtOrZero_of_size_le (by omega)).symm
  · cases hs

theorem Mem.Is.extend (h : Mem.Is M e m memory) (ranges : List (U256 × U256)) :
    Mem.Is M e m (memoryExtend memory (extendMemory memory.size ranges).expandBy) where
  bytes i := by rw [byteAtOrZero_memoryExtend, h.bytes]
  within w hw := by
    have := h.within w hw
    rw [size_memoryExtend]
    omega
  words := size_memoryExtend_mod h.words ranges

/-- A write of a chunk. -/
theorem Mem.Is.write (h : Mem.Is M e m memory) {a : W} {c : Chunk} {value : ByteArray}
    (hs : value.size = c.size M e) (hb : ∀ j < c.size M e, byteAtOrZero value j = c.byte M e j)
    (hf : c.size M e = 0 ∨ (a.eval M e).toNat + c.size M e ≤ memory.size) :
    Mem.Is M e ((a, c) :: m) (memoryWrite memory (a.eval M e).toNat value) := by
  have size : (memoryWrite memory (a.eval M e).toNat value).size = memory.size :=
    size_memoryWrite_of_fit (by omega)
  refine ⟨fun i => ?_, fun w hw => ?_, by rw [size]; exact h.words⟩
  · rcases hf with h0 | hf
    · rw [Mem.at_cons_of_apart (.inl h0), ← h.bytes]
      unfold memoryWrite
      rw [ite_eq_left (by omega)]
    · rw [byteAtOrZero_memoryWrite (by omega), Mem.at_cons, hs]
      split
      · rw [hb _ (by omega)]
      · exact h.bytes i
  · rw [size]
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hf
    · exact h.within w hw

/-- The writes without an older word at `p`. -/
def Mem.forget (p : W) : Mem → Mem
  | [] => []
  | (a, .word v) :: m => bif a.same p then m else (a, .word v) :: Mem.forget p m
  | w :: m => w :: Mem.forget p m

theorem Mem.at_forget (p : W) (i : Nat)
    (hi : i < (p.eval M e).toNat ∨ (p.eval M e).toNat + 32 ≤ i) :
    ∀ m : Mem, Mem.at M e i (Mem.forget p m) = Mem.at M e i m
  | [] => rfl
  | (a, .word v) :: m => by
    unfold Mem.forget
    cases h : a.same p with
    | true =>
      rw [← W.eq_of_same h] at hi
      exact (Mem.at_cons_of_apart (c := .word v) (.inr hi)).symm
    | false =>
      show Mem.at M e i ((a, .word v) :: Mem.forget p m) = _
      rw [Mem.at_cons, Mem.at_cons, Mem.at_forget p i hi m]
  | (a, .data s x n) :: m => by
    show Mem.at M e i ((a, .data s x n) :: Mem.forget p m) = _
    rw [Mem.at_cons, Mem.at_cons, Mem.at_forget p i hi m]
  | (a, .out k n) :: m => by
    show Mem.at M e i ((a, .out k n) :: Mem.forget p m) = _
    rw [Mem.at_cons, Mem.at_cons, Mem.at_forget p i hi m]

theorem Mem.mem_forget {p : W} : ∀ {m : Mem} {w : W × Chunk}, w ∈ Mem.forget p m → w ∈ m
  | (a, .word v) :: m, w, h => by
    unfold Mem.forget at h
    cases h1 : a.same p with
    | true => rw [h1] at h; exact List.mem_cons_of_mem _ h
    | false =>
      rw [h1] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (Mem.mem_forget h)
  | (a, .data s x n) :: m, w, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (Mem.mem_forget h)
  | (a, .out k n) :: m, w, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (Mem.mem_forget h)

/-- A write of a word, which replaces an older word at the same place. -/
theorem Mem.Is.store (h : Mem.Is M e m memory) {a v : W}
    (hf : (a.eval M e).toNat + 32 ≤ memory.size) :
    Mem.Is M e ((a, .word v) :: Mem.forget a m)
      (memoryWrite memory (a.eval M e).toNat (wordBytes (v.eval M e))) := by
  have hw := h.write (a := a) (c := .word v) (value := wordBytes (v.eval M e)) (size_wordBytes _)
    (fun _ _ => rfl) (.inr hf)
  refine ⟨fun i => ?_, fun w hw' => ?_, hw.words⟩
  · rw [hw.bytes, Mem.at_cons, Mem.at_cons]
    split
    · rfl
    · rename_i hi
      refine (Mem.at_forget a i ?_ m).symm
      have : Chunk.size M e (.word v) = 32 := rfl
      omega
  · rcases List.mem_cons.mp hw' with rfl | hw'
    · exact hw.within _ List.mem_cons_self
    · exact hw.within _ (List.mem_cons_of_mem _ (Mem.mem_forget hw'))

end AaveV3EthereumVerify.Proofs.Sym
