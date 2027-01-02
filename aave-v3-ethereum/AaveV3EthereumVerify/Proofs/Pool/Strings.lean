import AaveV3EthereumVerify.Proofs.Pool.Cells
import AaveV3EthereumVerify.Proofs.Pool.FlashSimple

/-!
# Strings in storage (`AaveV3EthereumVerify.Proofs.Pool.Strings`)

Three functions read the label of an eMode category. They find its length with the same code (`0x4c81`), which checks the
layout of Solidity, and then copy its words to memory. `World.HoldsString` says what the storage holds. Here are the rules
for the length, for the words, and for the free pointer behind the copy.
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Base (U256 Address toAddressMasked byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Proofs.Sym

variable {K : SFrame → Cfg → Prop} {static : Prop} {M : Msg} {state : TransactionState} {substate : Substate}
  {whole : Script} {e : Env} {c : Cfg} {text : ByteArray} {memory : ByteArray}

/-! ## The length -/

abbrev half (v : W) : W := .bin .shr (.lit 1) v

abbrev odd (v : W) : W := .bin .and v (.lit 1)

/-- The panic for a slot that holds no string. -/
abbrev noString : Tree := .revert [head 0x4e487b71, .word (.lit 0x22)]

/-- The length of the string in storage whose slot holds `v`. -/
def lengthOf (v : W) (next : W → Tree) : Tree :=
  .branch (odd v) (.branch (.bin .sub (odd v) (.bin .lt (half v) (.lit 0x20))) (next (half v)) noString) <|
  .branch (.bin .sub (odd v) (.bin .lt (low' (half v) 0x7f) (.lit 0x20))) (next (low' (half v) 0x7f)) noString

/-- The last byte of the first word of a short string is zero. -/
theorem short_word (h : text.size < 32) : (loadWord text 0 32).toNat % 256 = 0 := by
  have last := EthLib.Execution.Evm.byteAtOrZero_wordBytes (loadWord text 0 32) (i := 31) (by decide)
  rw [Logic.wordBytes_loadWord_eq_bufferBytes, byteAtOrZero_bufferBytes, ite_eq_left (by decide),
    EthLib.Base.byteAtOrZero_of_size_le (by omega), Nat.sub_self, Nat.pow_zero, Nat.div_one] at last
  have := congrArg UInt8.toNat last
  rw [UInt8.toNat_ofNat'] at this
  exact this.symm

theorem stringWord_short (h : text.size < 32) :
    (stringWord text).toNat = (loadWord text 0 32).toNat / 256 * 256 + 2 * text.size := by
  have zero := short_word h
  unfold stringWord
  rw [ite_eq_left h, BitVec.toNat_or, toNat_natWord (by omega)]
  have sum := Nat.two_pow_add_eq_or_of_lt (i := 8) (b := 2 * text.size) (by omega) ((loadWord text 0 32).toNat / 256)
  have whole : 2 ^ 8 * ((loadWord text 0 32).toNat / 256) = (loadWord text 0 32).toNat := by omega
  rw [whole] at sum
  omega

theorem stringWord_long (h : 32 ≤ text.size) (small : text.size < 2 ^ 254) :
    (stringWord text).toNat = 2 * text.size + 1 := by
  unfold stringWord
  rw [ite_eq_right (by omega)]
  exact word_toNat (by omega)

theorem half_toNat (v : W) : ((half v).eval M e).toNat = (v.eval M e).toNat / 2 := by
  show (v.eval M e >>> (BitVec.ofNat 256 1).toNat).toNat = _
  rw [ofNat_toNat (by decide), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem odd_toNat (v : W) : ((odd v).eval M e).toNat = (v.eval M e).toNat % 2 := by
  show (v.eval M e &&& BitVec.ofNat 256 1).toNat = _
  rw [BitVec.toNat_and, ofNat_toNat (by decide), Nat.and_one_is_mod]

theorem seven_toNat (v : W) : ((low' v 0x7f).eval M e).toNat = (v.eval M e).toNat % 128 := by
  show (v.eval M e &&& BitVec.ofNat 256 0x7f).toNat = _
  rw [BitVec.toNat_and, ofNat_toNat (by decide)]
  exact Nat.and_two_pow_sub_one_eq_mod _ 7

/-- The check of the layout: the flag says whether the length is at least 32. -/
theorem check_ne {v n : W} (h : ((odd v).eval M e).toNat = 1 ∧ 32 ≤ (n.eval M e).toNat ∨
    ((odd v).eval M e).toNat = 0 ∧ (n.eval M e).toNat < 32) :
    (W.bin .sub (odd v) (.bin .lt n (.lit 0x20))).True M e := by
  refine (W.true_iff _).mpr fun zero => ?_
  have zero : (odd v).eval M e - (if (n.eval M e).toNat < (BitVec.ofNat 256 0x20).toNat then 1 else 0) = 0 := zero
  have := congrArg BitVec.toNat zero
  rw [BitVec.toNat_sub, ofNat_toNat (by decide)] at this
  rcases h with ⟨one, long⟩ | ⟨none, short⟩
  · rw [ite_eq_right (by omega), one] at this
    exact absurd this (by decide)
  · rw [ite_eq_left short, none] at this
    exact absurd this (by decide)

/-- Where a string is, the code finds its length. -/
theorem lengthOf_holds {Q : Goal} {log0 : Array Log} {v : W} {next : W → Tree} (h : v.eval M e = stringWord text)
    (small : text.size < 2 ^ 254)
    (go : ∀ n : W, n.eval M e = natWord text.size → (next n).holds K Q M log0 e c) :
    (lengthOf v next).holds K Q M log0 e c := by
  have o := odd_toNat (M := M) (e := e) v
  have hf := half_toNat (M := M) (e := e) v
  have sv := seven_toNat (M := M) (e := e) (half v)
  rw [h] at o hf
  rw [hf] at sv
  by_cases short : text.size < 32
  · rw [stringWord_short short] at o hf sv
    have o : ((odd v).eval M e).toNat = 0 := by omega
    have sv : ((low' (half v) 0x7f).eval M e).toNat = text.size := by omega
    have zero : (odd v).eval M e = 0 := BitVec.eq_of_toNat_eq o
    exact ⟨fun yes => absurd zero ((W.true_iff _).mp yes), fun _ =>
      ⟨fun _ => go _ (BitVec.eq_of_toNat_eq (sv.trans (word_toNat (by omega)).symm)),
        fun no => absurd (check_ne (.inr ⟨o, by omega⟩)) no⟩⟩
  · rw [stringWord_long (by omega) small] at o hf sv
    have o : ((odd v).eval M e).toNat = 1 := by omega
    have hf : ((half v).eval M e).toNat = text.size := by omega
    refine ⟨fun _ => ⟨fun _ => go _ (BitVec.eq_of_toNat_eq (hf.trans (word_toNat (by omega)).symm)),
      fun no => absurd (check_ne (.inl ⟨o, by omega⟩)) no⟩, fun no => absurd ((W.true_iff _).mpr fun zero => ?_) no⟩
    rw [zero] at o
    exact absurd o (by decide)

theorem does_length {s : Script} {v : W} {next : W → Tree} (h : v.eval M e = stringWord text) (small : text.size < 2 ^ 254)
    (go : ∀ n : W, n.eval M e = natWord text.size → Does K static M state substate whole e (next n) c s) :
    Does K static M state substate whole e (lengthOf v next) c s :=
  fun left => lengthOf_holds h small fun n hn => go n hn left

/-! ## The bytes -/

/-- The first `i` words of the text, with zeros after its end. -/
abbrev firstWords (text : ByteArray) (i : Nat) : ByteArray := bufferBytes text 0 (32 * i)

/-- One more word. -/
theorem firstWords_next (text : ByteArray) (i : Nat) :
    firstWords text (i + 1) = firstWords text i ++ wordBytes (loadWord text (32 * i) 32) := by
  rw [Logic.wordBytes_loadWord_eq_bufferBytes]
  refine EthLib.Base.eq_of_byteAtOrZero ?_ fun j => ?_
  · rw [ByteArray.size_append, size_bufferBytes, size_bufferBytes, size_bufferBytes]
    omega
  · rw [EthLib.Base.byteAtOrZero_append, size_bufferBytes, byteAtOrZero_bufferBytes, byteAtOrZero_bufferBytes,
      byteAtOrZero_bufferBytes, Nat.zero_add]
    by_cases h : j < 32 * i
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, show 32 * i + (j - 32 * i) = j by omega]
      by_cases h' : j < 32 * (i + 1)
      · rw [ite_eq_left h', ite_eq_left (by omega)]
      · rw [ite_eq_right h', ite_eq_right (by omega)]

theorem holding_first {a : Nat} : Holding memory a (firstWords text 0) :=
  ⟨.inl (size_bufferBytes ..), fun j hj => absurd hj (by rw [size_bufferBytes]; exact Nat.not_lt_zero j)⟩

/-- All words are there, and so is the text. -/
theorem holding_text {a i : Nat} (holds : Holding memory a (firstWords text i)) (all : text.size ≤ 32 * i) :
    Holding memory a text := by
  refine ⟨?_, fun j hj => ?_⟩
  · have := holds.fits
    rw [size_bufferBytes] at this
    omega
  · rw [holds.bytes j (by rw [size_bufferBytes]; omega), byteAtOrZero_bufferBytes, ite_eq_left (by omega), Nat.zero_add]

/-- The word of a short text, without its length. -/
abbrev upper (v : W) : W := .bin .mul (.bin .div v (.lit 0x100)) (.lit 0x100)

theorem upper_toNat (v : W) : ((upper v).eval M e).toNat = (v.eval M e).toNat / 256 * 256 := by
  have small := (v.eval M e).isLt
  show (EthLib.Execution.Evm.div (v.eval M e) (BitVec.ofNat 256 0x100) * BitVec.ofNat 256 0x100).toNat = _
  rw [show EthLib.Execution.Evm.div (v.eval M e) (BitVec.ofNat 256 0x100) =
    BitVec.ofNat 256 ((v.eval M e).toNat / (BitVec.ofNat 256 0x100).toNat) from ite_eq_right (by decide),
    show (BitVec.ofNat 256 0x100 : U256).toNat = 256 from rfl, BitVec.toNat_mul, ofNat_toNat (by omega),
    show (BitVec.ofNat 256 0x100 : U256).toNat = 256 from rfl]
  exact Nat.mod_eq_of_lt (by omega)

/-- It holds the text. -/
theorem holding_short {a : Nat} {v : W} (h : v.eval M e = stringWord text) (short : text.size < 32)
    (holds : Holding memory a (wordBytes ((upper v).eval M e))) : Holding memory a text := by
  refine ⟨?_, fun j hj => ?_⟩
  · have := holds.fits
    rw [size_wordBytes] at this
    omega
  · rw [holds.bytes j (by rw [size_wordBytes]; omega), EthLib.Execution.Evm.byteAtOrZero_wordBytes _ (by omega), upper_toNat, h,
      stringWord_short short]
    have word : byteAtOrZero (wordBytes (loadWord text 0 32)) j = byteAtOrZero text j := by
      rw [Logic.wordBytes_loadWord_eq_bufferBytes, byteAtOrZero_bufferBytes, ite_eq_left (by omega), Nat.zero_add]
    rw [← word, EthLib.Execution.Evm.byteAtOrZero_wordBytes _ (by omega)]
    congr 1
    rw [show 31 - j = 1 + (30 - j) by omega, Nat.pow_add, Nat.pow_one, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    congr 1
    omega

/-- The bytes that a copy of `n` bytes takes up. -/
abbrev room (n : Nat) : Nat := (n + 31) / 32 * 32

theorem room_range (n : Nat) : n ≤ room n ∧ room n ≤ n + 31 := by
  show n ≤ (n + 31) / 32 * 32 ∧ (n + 31) / 32 * 32 ≤ n + 31
  omega

theorem eval_room {n : W} {k : Nat} (h : n.eval M e = natWord k) (small : k < 2 ^ 255) :
    (W.bin .mul (.bin .div (plus 0x1f n) (.lit 0x20)) (.lit 0x20)).eval M e = natWord (room k) := by
  have sum : (plus 0x1f n).eval M e = natWord (0x1f + k) := eval_add eval_lit h
  have quotient : (W.bin .div (plus 0x1f n) (.lit 0x20)).eval M e = natWord ((k + 31) / 32) := by
    show EthLib.Execution.Evm.div ((plus 0x1f n).eval M e) (BitVec.ofNat 256 0x20) = _
    rw [show EthLib.Execution.Evm.div ((plus 0x1f n).eval M e) (BitVec.ofNat 256 0x20) =
      BitVec.ofNat 256 (((plus 0x1f n).eval M e).toNat / (BitVec.ofNat 256 0x20).toNat) from ite_eq_right (by decide), sum,
      word_toNat (by omega), ofNat_toNat (by decide), Nat.add_comm]
    rfl
  exact eval_mul quotient eval_lit

/-- The bytes of a text in the output: the text, and zeros up to a whole number of words. -/
theorem text_tail {k : Nat} (h : e.b k = text) (small : text.size < 2 ^ 255) :
    bytesOf M e [.src (.ret k) (.lit 0) (.rsize k), .zeros (.bin .sub (.bin .and (plus 0x1f (.rsize k)) (.lit
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) (.rsize k))] = padded text := by
  have hn : ((W.rsize k).eval M e).toNat = text.size := by
    show (natWord (e.b k).size).toNat = _
    rw [h]
    exact word_toNat (by omega)
  have up := W.ceiled_spec (M := M) (e := e) (w := .bin .and (plus 0x1f (.rsize k)) (.lit
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) (n := .rsize k) rfl (by rw [hn]; unfold P; omega)
  rw [hn] at up
  have rest : ((W.bin .sub (.bin .and (plus 0x1f (.rsize k)) (.lit
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) (.rsize k)).eval M e).toNat =
      (text.size + 31) / 32 * 32 - text.size := by
    show (W.eval M e (.bin .and _ _) - (W.rsize k).eval M e).toNat = _
    rw [BitVec.toNat_sub, up, hn]
    omega
  show bufferBytes (e.b k) (BitVec.ofNat 256 0).toNat _ ++ (bufferBytes .empty 0 _ ++ ByteArray.empty) = bufferBytes text 0 _
  rw [hn, rest, h, ByteArray.append_empty, ofNat_toNat (by decide)]
  refine EthLib.Base.eq_of_byteAtOrZero ?_ fun i => ?_
  · rw [ByteArray.size_append, size_bufferBytes, size_bufferBytes, size_bufferBytes]
    omega
  · rw [EthLib.Base.byteAtOrZero_append, byteAtOrZero_bufferBytes, byteAtOrZero_bufferBytes, byteAtOrZero_bufferBytes,
      size_bufferBytes, Nat.zero_add, Nat.zero_add]
    by_cases h : i < text.size
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, EthLib.Base.byteAtOrZero_of_size_le (by omega : text.size ≤ i)]
      split <;> split <;> rfl

end AaveV3EthereumVerify.Proofs.Pool
