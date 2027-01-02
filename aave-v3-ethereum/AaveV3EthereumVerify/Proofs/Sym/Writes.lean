import AaveV3EthereumVerify.Proofs.Sym.Heads
import AaveV3EthereumVerify.Proofs.Sym.Encode

/-!
# Writes to memory, as numbers and bytes (`AaveV3EthereumVerify.Proofs.Sym.Writes`)

Where the executor stops, it says what it wrote to memory, as words with variables (`Mem`). `Mem.Are` gives these writes
their values: an address, and the bytes there. Then the rules of `Writes.Has` say what the memory holds afterwards, and only
arithmetic is left: a read either finds the newest write, or passes it, or it finds what the memory held before.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (U256 byteAtOrZero)
open EthLib.Execution.Evm
open AaveV3EthereumVerify.Spec

variable {M : Msg} {e : Env} {m : Mem} {memory : ByteArray} {S a p : Nat} {b bs : ByteArray} {x y : W}

/-- Writes to memory, the newest first: where they start, and their bytes. -/
abbrev Writes := List (Nat × ByteArray)

namespace Writes

variable {ws : Writes}

/-- The byte at `i` after these writes to an empty memory. -/
def at_ : Writes → Nat → UInt8
  | [], _ => 0
  | (p, b) :: ws, i => if p ≤ i ∧ i < p + b.size then byteAtOrZero b (i - p) else at_ ws i

/-- These writes make this memory. -/
structure Make (ws : Writes) (memory : ByteArray) : Prop where
  bytes : ∀ i, byteAtOrZero memory i = ws.at_ i
  within : ∀ w ∈ ws, w.2.size = 0 ∨ w.1 + w.2.size ≤ memory.size

/-- After these writes, a memory of the size `S` holds `bs` from `a` on. -/
structure Has (S : Nat) (ws : Writes) (a : Nat) (bs : ByteArray) : Prop where
  fits : bs.size = 0 ∨ a + bs.size ≤ S
  bytes : ∀ j < bs.size, ws.at_ (a + j) = byteAtOrZero bs j

theorem Make.holding (make : ws.Make memory) (h : Has memory.size ws a bs) : Holding memory a bs :=
  ⟨h.fits, fun j hj => (make.bytes _).trans (h.bytes j hj)⟩

/-- Each write is inside the memory. -/
theorem Make.fits (make : ws.Make memory) (mem : (p, b) ∈ ws) : b.size = 0 ∨ p + b.size ≤ memory.size := make.within _ mem

/-- The newest write. -/
theorem Has.hit (within : b.size = 0 ∨ p + b.size ≤ S) : Has S ((p, b) :: ws) p b := by
  refine ⟨within, fun j hj => ?_⟩
  show (if p ≤ p + j ∧ p + j < p + b.size then byteAtOrZero b (p + j - p) else _) = _
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- A write somewhere else. -/
theorem Has.skip (apart : a + bs.size ≤ p ∨ p + b.size ≤ a) (h : Has S ws a bs) : Has S ((p, b) :: ws) a bs := by
  refine ⟨h.fits, fun j hj => ?_⟩
  show (if p ≤ a + j ∧ a + j < p + b.size then byteAtOrZero b (a + j - p) else at_ ws (a + j)) = _
  rw [ite_eq_right (by omega)]
  exact h.bytes j hj

/-- No write at all. -/
theorem Has.nothing (fits : a + 32 ≤ S) : Has S [] a (wordBytes 0) := by
  refine ⟨.inr (by rw [size_wordBytes]; exact fits), fun j _ => ?_⟩
  show (0 : UInt8) = _
  have zeros : ∀ i < 32, byteAtOrZero (wordBytes 0) i = 0 := by decide
  by_cases h : j < 32
  · exact (zeros j h).symm
  · exact (EthLib.Base.byteAtOrZero_of_size_le (by rw [size_wordBytes]; omega)).symm

/-- Writes that leave the memory as it was: first this memory itself, and then what it holds anyway. -/
inductive Old (memory : ByteArray) : Writes → Prop
  | base : Old memory [(0, memory)]
  | cell {ws : Writes} {p : Nat} {b : ByteArray} (holds : Holding memory p b) (rest : Old memory ws) :
      Old memory ((p, b) :: ws)

theorem Old.bytes (h : Old memory ws) : ∀ i, ws.at_ i = byteAtOrZero memory i := by
  induction h with
  | base =>
    intro i
    show (if 0 ≤ i ∧ i < 0 + memory.size then byteAtOrZero memory (i - 0) else 0) = _
    split
    · rfl
    · exact (EthLib.Base.byteAtOrZero_of_size_le (by omega)).symm
  | @cell ws p b holds _ ih =>
    intro i
    show (if p ≤ i ∧ i < p + b.size then byteAtOrZero b (i - p) else at_ ws i) = _
    split
    · rw [← holds.bytes _ (by omega)]
      congr 1
      omega
    · exact ih i

/-- What the memory held before. -/
theorem Has.old (h : Old memory ws) (grown : memory.size ≤ S) (holds : Holding memory a bs) : Has S ws a bs :=
  ⟨holds.fits.imp id fun h => Nat.le_trans h grown, fun j hj => (h.bytes _).trans (holds.bytes j hj)⟩

end Writes

/-! ## From words to numbers -/

/-- The writes of `m`, with the values of the variables. -/
inductive Mem.Are (M : Msg) (e : Env) : Mem → Writes → Prop
  | nil : Are M e [] []
  | cons {x : W} {k : Chunk} {p : Nat} {b : ByteArray} {m : Mem} {ws : Writes} (at_ : (x.eval M e).toNat = p)
      (bytes : k.all M e = b) (rest : Are M e m ws) : Are M e ((x, k) :: m) ((p, b) :: ws)

theorem Mem.Are.bytes {ws : Writes} (h : Mem.Are M e m ws) : ∀ i, Mem.at M e i m = ws.at_ i := by
  induction h with
  | nil => exact fun _ => rfl
  | @cons x k p b m ws at_ bytes _ ih =>
    intro i
    subst at_ bytes
    rw [Mem.at_cons]
    show _ = (if (x.eval M e).toNat ≤ i ∧ i < (x.eval M e).toNat + (k.all M e).size then
      byteAtOrZero (k.all M e) (i - (x.eval M e).toNat) else ws.at_ i)
    rw [Chunk.size_all]
    split
    · exact (Chunk.byte_all (by omega)).symm
    · exact ih i

theorem Mem.Are.within {ws : Writes} (h : Mem.Are M e m ws) (fits : Mem.Within M e S m) :
    ∀ w ∈ ws, w.2.size = 0 ∨ w.1 + w.2.size ≤ S := by
  induction h with
  | nil => exact fun _ h => nomatch h
  | cons at_ bytes _ ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · have := fits _ List.mem_cons_self
      subst at_ bytes
      rwa [Chunk.size_all]
    · exact ih (fun w hw => fits w (List.mem_cons_of_mem _ hw)) w hw

theorem Mem.Is.make {ws : Writes} (is : Mem.Is M e m memory) (are : Mem.Are M e m ws) : ws.Make memory :=
  ⟨fun i => (is.bytes i).trans (are.bytes i), are.within is.within⟩

/-! ## Values of words that are numbers -/

theorem word_toNat {n : Nat} (h : n < 2 ^ 256) : (natWord n).toNat = n := by
  show (BitVec.ofNat 256 n).toNat = n
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

theorem eval_lit {n : Nat} : (W.lit n).eval M e = natWord n := rfl

theorem eval_add {i j : Nat} (hx : x.eval M e = natWord i) (hy : y.eval M e = natWord j) :
    (W.bin .add x y).eval M e = natWord (i + j) := by
  show x.eval M e + y.eval M e = _
  rw [hx, hy]
  exact (BitVec.ofNat_add ..).symm

theorem eval_mul {i j : Nat} (hx : x.eval M e = natWord i) (hy : y.eval M e = natWord j) :
    (W.bin .mul x y).eval M e = natWord (i * j) := by
  show x.eval M e * y.eval M e = _
  rw [hx, hy]
  exact (BitVec.ofNat_mul ..).symm

theorem eval_rsize {k : Nat} : (W.rsize k).eval M e = natWord (e.b k).size := rfl

/-- The same number, written in another way. -/
theorem eval_as {i j : Nat} (h : x.eval M e = natWord i) (same : i = j) : x.eval M e = natWord j := same ▸ h

theorem toNat_as {i j : Nat} (h : x.eval M e = natWord i) (same : i = j) (small : j < 2 ^ 256) :
    (x.eval M e).toNat = j := by
  rw [h, same]
  exact word_toNat small

theorem chunk_word {v : U256} (h : x.eval M e = v) : (Chunk.word x).all M e = wordBytes v := by rw [← h]; rfl

theorem chunk_reply {k : Nat} (small : (e.b k).size < 2 ^ 256) (h : e.b k = b) :
    (Chunk.data (.ret k) (.lit 0) (.rsize k)).all M e = b := by
  show bufferBytes (e.b k) 0 (natWord (e.b k).size).toNat = _
  rw [word_toNat small, h]
  exact bufferBytes_all b

/-- Finds the number that a word of sums and products stands for, from the values of its parts. -/
syntax "value" : tactic
macro_rules
  | `(tactic| value) => `(tactic| first
      | assumption
      | exact eval_lit
      | (apply eval_add <;> value)
      | (apply eval_mul <;> value)
      | exact eval_rsize)

/-- Finds an element of a list that is written out. -/
syntax "inside" : tactic
macro_rules
  | `(tactic| inside) => `(tactic| first
      | exact List.mem_cons_self
      | (apply List.mem_cons_of_mem; inside))

end AaveV3EthereumVerify.Proofs.Sym
