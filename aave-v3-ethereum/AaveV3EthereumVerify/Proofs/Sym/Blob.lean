import AaveV3EthereumVerify.Proofs.Sym.Explore

/-!
# Byte strings as numbers (`AaveV3EthereumVerify.Proofs.Sym.Blob`)

A `Blob` is a byte string that the kernel computes with: the big-endian number of its bytes, and its size.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (U256 byteAtOrZero byteAtOrZero_append eq_of_byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open AaveV3EthereumVerify.Spec

/-- Bytes, as a number and a size. -/
structure Blob where
  n : Nat
  size : Nat
  deriving DecidableEq, Repr

namespace Blob

def bytes (b : Blob) : ByteArray := NatCode.ofNat b.n b.size

theorem size_bytes (b : Blob) : b.bytes.size = b.size := NatCode.size_ofNat ..

theorem byte_bytes (b : Blob) (i : Nat) :
    byteAtOrZero b.bytes i = if i < b.size then UInt8.ofNat (b.n / 256 ^ (b.size - 1 - i)) else 0 := by
  rw [bytes, NatCode.byteAtOrZero_ofNat, NatCode.natByte, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem ofNat_congr {a b : Nat} (h : a % 256 = b % 256) : UInt8.ofNat a = UInt8.ofNat b :=
  UInt8.toNat_inj.mp (by simpa using h)

/-- A byte of a number depends only on the bytes up to it. -/
theorem digit_mod (n : Nat) {i k : Nat} (h : i < k) : n % 256 ^ k / 256 ^ i % 256 = n / 256 ^ i % 256 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = i + (j + 1) := ⟨k - i - 1, by omega⟩
  rw [Nat.pow_add, Nat.mod_mul_right_div_self, Nat.pow_succ', Nat.mod_mul_right_mod]

def empty : Blob := ⟨0, 0⟩

theorem bytes_empty : empty.bytes = .empty := by decide

/-- One after the other. -/
def append (a b : Blob) : Blob := ⟨a.n * 256 ^ b.size + b.n % 256 ^ b.size, a.size + b.size⟩

theorem bytes_append (a b : Blob) : (a.append b).bytes = a.bytes ++ b.bytes := by
  refine eq_of_byteAtOrZero (by rw [ByteArray.size_append, size_bytes, size_bytes, size_bytes]; rfl) fun i => ?_
  rw [byteAtOrZero_append, size_bytes, byte_bytes, byte_bytes, byte_bytes]
  have pos : 0 < 256 ^ b.size := Nat.pow_pos (by decide)
  by_cases h1 : i < a.size
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (show i < (a.append b).size from Nat.lt_of_lt_of_le h1 (Nat.le_add_right ..))]
    show UInt8.ofNat ((a.n * 256 ^ b.size + b.n % 256 ^ b.size) / 256 ^ (a.size + b.size - 1 - i)) = _
    rw [show a.size + b.size - 1 - i = b.size + (a.size - 1 - i) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      Nat.mul_comm, Nat.mul_add_div pos, Nat.div_eq_of_lt (Nat.mod_lt _ pos), Nat.add_zero]
  · rw [ite_eq_right h1]
    by_cases h2 : i < a.size + b.size
    · rw [ite_eq_left (show i < (a.append b).size from h2), ite_eq_left (show i - a.size < b.size by omega)]
      show UInt8.ofNat ((a.n * 256 ^ b.size + b.n % 256 ^ b.size) / 256 ^ (a.size + b.size - 1 - i)) = _
      rw [show a.size + b.size - 1 - i = b.size - 1 - (i - a.size) by omega]
      refine ofNat_congr ?_
      have less : b.size - 1 - (i - a.size) < b.size := by omega
      rw [← digit_mod _ less, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod, digit_mod _ less]
    · rw [ite_eq_right (show ¬i < (a.append b).size from h2), ite_eq_right (show ¬i - a.size < b.size by omega)]

/-- The `len` bytes from `start`, with zeros past the end. -/
def cut (b : Blob) (start len : Nat) : Blob :=
  ⟨b.n % 256 ^ b.size * 256 ^ (start + len) / 256 ^ b.size % 256 ^ len, len⟩

theorem bytes_cut (b : Blob) (start len : Nat) : (b.cut start len).bytes = bufferBytes b.bytes start len := by
  refine eq_of_byteAtOrZero (by rw [size_bytes, size_bufferBytes]; rfl) fun i => ?_
  rw [byteAtOrZero_bufferBytes, byte_bytes, byte_bytes]
  have pos : ∀ k, 0 < 256 ^ k := fun k => Nat.pow_pos (by decide)
  by_cases h1 : i < len
  swap
  · rw [ite_eq_right (show ¬i < (b.cut start len).size from h1), ite_eq_right h1]
  rw [ite_eq_left (show i < (b.cut start len).size from h1), ite_eq_left h1]
  show UInt8.ofNat (b.n % 256 ^ b.size * 256 ^ (start + len) / 256 ^ b.size % 256 ^ len / 256 ^ (len - 1 - i)) = _
  by_cases h2 : start + i < b.size
  · rw [ite_eq_left h2]
    refine ofNat_congr ?_
    rw [digit_mod _ (by omega), Nat.div_div_eq_div_mul, ← Nat.pow_add,
      show b.size + (len - 1 - i) = (b.size - 1 - (start + i)) + (start + len) by omega,
      Nat.pow_add 256 (b.size - 1 - (start + i)), Nat.mul_div_mul_right _ _ (pos _), digit_mod _ (by omega)]
  · rw [ite_eq_right h2]
    refine ofNat_congr (b := 0) ?_
    rw [digit_mod _ (by omega), Nat.div_div_eq_div_mul, ← Nat.pow_add,
      show start + len = (start + i + 1 - b.size - 1 + 1) + (b.size + (len - 1 - i)) by omega, Nat.pow_add,
      ← Nat.mul_assoc, Nat.mul_div_cancel _ (pos _), Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]

/-- The 32 bytes of a word. -/
def word (n : Nat) : Blob := ⟨n, 32⟩

theorem bytes_word (n : Nat) : (word n).bytes = wordBytes (BitVec.ofNat 256 n) := by
  refine eq_of_byteAtOrZero (by rw [size_bytes, size_wordBytes]; rfl) fun i => ?_
  rw [byte_bytes]
  by_cases h : i < 32
  · rw [ite_eq_left (show i < (word n).size from h), byteAtOrZero_wordBytes _ h, BitVec.toNat_ofNat]
    refine ofNat_congr ?_
    rw [show 2 ^ 256 = 256 ^ 32 by decide, digit_mod _ (by omega)]
    rfl
  · rw [ite_eq_right (show ¬i < (word n).size from h),
      EthLib.Base.byteAtOrZero_of_size_le (by rw [size_wordBytes]; omega)]

/-- The word at `a` of some bytes. -/
theorem loadWord_bytes (b : Blob) (a : Nat) : loadWord b.bytes a 32 = BitVec.ofNat 256 (b.cut a 32).n := by
  have h : wordBytes (loadWord b.bytes a 32) = wordBytes (BitVec.ofNat 256 (b.cut a 32).n) := by
    rw [wordBytes_loadWord_eq_bufferBytes, ← bytes_cut, ← bytes_word]
    rfl
  have := congrArg (loadWord · 0 32) h
  simpa only [loadWord_wordBytes] using this

end Blob
end AaveV3EthereumVerify.Proofs.Sym
