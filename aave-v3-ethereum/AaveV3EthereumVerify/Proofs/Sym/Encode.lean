import AaveV3EthereumVerify.Proofs.Sym.Check
import AaveV3EthereumVerify.Proofs.Sym.Same
import AaveV3EthereumVerify.Spec.Abi

/-!
# Encoded calls (`AaveV3EthereumVerify.Proofs.Sym.Encode`)

What the pieces of an input mean in the contract ABI: its selector, its words, and all of it as `encodeCall`. And
what an answer to a question says, once the path has checked it.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address toAddressMasked byteAtOrZero ByteOrder.toBE ByteOrder.ofBE)
open EthLib.Execution.Evm
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec

variable {M : Msg} {e : Env}

/-! ## Selectors -/

theorem size_selectorBytes (n : Nat) : (selectorBytes n).size = 4 := by
  simp [selectorBytes, ← ByteArray.size_data]

theorem byteAtOrZero_selectorBytes (n : Nat) {i : Nat} (hi : i < 4) :
    byteAtOrZero (selectorBytes n) i = UInt8.ofNat (n / 256 ^ (3 - i)) := by
  rw [EthLib.Base.byteAtOrZero_eq_getD]
  show (ByteOrder.toBE 4 n).toArray.getD i 0 = _
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hi), Option.getD_some,
    Vector.getElem_toArray, EthLib.Base.ByteOrder.getElem_toBE hi]
  exact UInt8.ofNat_mod_size

/-- The first four bytes of a word that holds a selector at its left. -/
theorem bytes_head {n : Nat} (h : n < 2 ^ 32) :
    (Piece.part (.lit (n * 2 ^ 224)) 0 4).bytes M e = selectorBytes n := by
  refine EthLib.Base.eq_of_byteAtOrZero ((size_bufferBytes ..).trans (size_selectorBytes n).symm) fun i => ?_
  show byteAtOrZero (bufferBytes (wordBytes (BitVec.ofNat 256 (n * 2 ^ 224))) 0 4) i = _
  rw [byteAtOrZero_bufferBytes]
  by_cases hi : i < 4
  · rw [ite_eq_left hi, Nat.zero_add, byteAtOrZero_wordBytes _ (by omega), byteAtOrZero_selectorBytes _ hi,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    congr 1
    rw [show 31 - i = 28 + (3 - i) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      show 256 ^ 28 = 2 ^ 224 by decide, Nat.mul_div_cancel _ (by decide)]
  · rw [ite_eq_right hi, EthLib.Base.byteAtOrZero_of_size_le (by rw [size_selectorBytes]; omega)]

/-- The selector of a call is the one that it starts with. -/
theorem calldataSelector_append {n : Nat} (h : n < 2 ^ 32) (b : ByteArray) :
    (calldataSelector (selectorBytes n ++ b)).toNat = n := by
  show (BitVec.ofNat 256 (ByteOrder.ofBE (bufferRead (selectorBytes n ++ b) 0 32)) >>> (224 % 2 ^ 256)).toNat = n
  rw [show (32 : Nat) = 4 + 28 from rfl, bufferRead_add, EthLib.Base.ByteOrder.ofBE_append]
  have first : bufferRead (selectorBytes n ++ b) 0 4 = (ByteOrder.toBE 4 n).toList := by
    rw [bufferRead_eq]
    refine List.ext_getElem (by simp) fun i h1 _ => ?_
    have hi : i < 4 := by simpa using h1
    rw [List.getElem_map, List.getElem_range, Nat.zero_add, EthLib.Base.byteAtOrZero_append, size_selectorBytes,
      ite_eq_left hi, byteAtOrZero_selectorBytes _ hi, Vector.getElem_toList, EthLib.Base.ByteOrder.getElem_toBE hi]
    exact UInt8.ofNat_mod_size.symm
  rw [first, EthLib.Base.ByteOrder.ofBE_toBE_of_lt (by omega), bufferRead_length]
  have rest : ByteOrder.ofBE (bufferRead (selectorBytes n ++ b) (0 + 4) 28) < 256 ^ 28 := by
    have := EthLib.Base.ByteOrder.ofBE_toBE 28 (ByteOrder.ofBE (bufferRead (selectorBytes n ++ b) (0 + 4) 28))
    rw [EthLib.Base.ByteOrder.toList_toBE_ofBE_of_length (bufferRead_length ..)] at this
    rw [this]
    exact Nat.mod_lt _ (by decide)
  generalize ByteOrder.ofBE (bufferRead (selectorBytes n ++ b) (0 + 4) 28) = r at rest
  rw [show (256 : Nat) ^ 28 = 2 ^ 224 by decide] at rest ⊢
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, show 224 % 2 ^ 256 = 224 by decide]
  omega

/-! ## Words -/

/-- The bytes of words, one after the other. -/
def joined : List U256 → ByteArray
  | [] => .empty
  | v :: vs => wordBytes v ++ joined vs

theorem encodeArgs_words (vs : List U256) : encodeArgs (words vs) = joined vs := by
  have tails : ∀ vs : List U256, Abi.tails (words vs) = .empty := fun vs => by
    induction vs with
    | nil => rfl
    | cons v vs ih => exact ih
  have heads : ∀ (vs : List U256) (offset : Nat), Abi.heads offset (words vs) = joined vs := fun vs => by
    induction vs with
    | nil => intro _; rfl
    | cons v vs ih => intro offset; exact congrArg (wordBytes v ++ ·) (ih offset)
  show Abi.heads _ (words vs) ++ Abi.tails (words vs) = _
  rw [tails, heads, ByteArray.append_empty]

theorem bytesOf_words (ws : List W) : bytesOf M e (ws.map .word) = joined (ws.map (W.eval M e)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => exact congrArg (wordBytes (w.eval M e) ++ ·) ih

/-- The input of a call with one-word arguments. -/
theorem bytesOf_call {n : Nat} (h : n < 2 ^ 32) (ws : List W) :
    bytesOf M e (.part (.lit (n * 2 ^ 224)) 0 4 :: ws.map .word) =
      encodeCall n (words (ws.map (W.eval M e))) := by
  show Piece.bytes M e _ ++ bytesOf M e _ = _
  rw [bytes_head h, bytesOf_words, encodeCall, encodeArgs_words]

/-- The word at place `n` of an input, when all before it are words. -/
def wordAt : List Piece → Nat → Option W
  | .word v :: _, 0 => some v
  | .word _ :: ps, i + 1 => wordAt ps i
  | _, _ => none

theorem loadWord_at {a b : ByteArray} {v : U256} {n : Nat} (h : a.size = n) :
    loadWord (a ++ (wordBytes v ++ b)) n 32 = v := by
  refine Eq.trans ?_ (Logic.loadWord_wordBytes v)
  refine congrArg (fun l => BitVec.ofNat 256 (ByteOrder.ofBE l)) ?_
  rw [bufferRead_eq, bufferRead_eq]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  rw [EthLib.Base.byteAtOrZero_append, ite_eq_right (by omega), EthLib.Base.byteAtOrZero_append, size_wordBytes,
    ite_eq_left (by omega), show n + i - a.size = 0 + i by omega]

theorem wordAt_sound : ∀ {ps : List Piece} {i : Nat} {v : W}, wordAt ps i = some v →
    ∃ a b, bytesOf M e ps = a ++ (wordBytes (v.eval M e) ++ b) ∧ a.size = 32 * i
  | .word v :: ps, 0, _, h => by
    cases h
    exact ⟨.empty, bytesOf M e ps, (ByteArray.empty_append).symm, rfl⟩
  | .word w :: ps, i + 1, v, h => by
    obtain ⟨a, b, h1, h2⟩ := wordAt_sound (ps := ps) (i := i) h
    refine ⟨wordBytes (w.eval M e) ++ a, b, ?_, ?_⟩
    · show wordBytes (w.eval M e) ++ bytesOf M e ps = _
      rw [h1, ByteArray.append_assoc]
    · rw [ByteArray.size_append, size_wordBytes, h2]
      omega

/-- A word of the input of a call. -/
theorem calldataWord_of {n : Nat} {ps : List Piece} {i : Nat} {v : W} (h : wordAt ps i = some v) :
    calldataWord (bytesOf M e (.part (.lit n) 0 4 :: ps)) i = v.eval M e := by
  obtain ⟨a, b, h1, h2⟩ := wordAt_sound (M := M) (e := e) h
  show loadWord (bufferBytes (wordBytes _) 0 4 ++ bytesOf M e ps) (4 + 32 * i) 32 = _
  rw [h1, ← ByteArray.append_assoc]
  exact loadWord_at (by rw [ByteArray.size_append, size_bufferBytes, h2])

/-! ## Answers -/

/-- The number of the reply of `dest` to the question `input`, when the path has checked that the call succeeded and
that the reply has a whole word. -/
def Know.answer (k : Know) (dest : W) (input : List Piece) : Option Nat :=
  k.asks.findSome? fun a =>
    bif decide (a.kind = .staticcall) && (a.dest.same dest && (listSame Piece.same a.input input &&
      ((k.facts.find (.var a.flag) == some true) &&
        (k.facts.find (.bin .slt (.rsize a.reply) (.lit 0x20)) == some false))))
    then some a.reply else none

variable {S : Setting} {k : Know} {c : Cfg}

theorem size_of_not_short {data : ByteArray}
    (h : ¬(W.bin .slt (.rsize 0) (.lit 0x20)).eval M ⟨e.w, fun _ => data⟩ ≠ 0) : 32 ≤ data.size := by
  have h : ¬EthLib.Base.U256.toSigned (BitVec.ofNat 256 data.size) <
      EthLib.Base.U256.toSigned (BitVec.ofNat 256 0x20) := fun lt => h ((W.true_iff _).mp lt)
  rw [toSigned_of_lt (x := BitVec.ofNat 256 0x20) (by decide)] at h
  have mod : (BitVec.ofNat 256 data.size).toNat ≤ data.size := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_le _ _
  rcases Nat.lt_or_ge (BitVec.ofNat 256 data.size).toNat (2 ^ 255) with small | large
  · rw [toSigned_of_lt small] at h
    have : (BitVec.ofNat 256 0x20 : U256).toNat = 32 := by decide
    omega
  · omega

theorem Knows.answer (known : Knows S M k e c) {dest : W} {input : List Piece} {j : Nat}
    (h : k.answer dest input = some j) :
    ∃ oc ∈ c.done, oc.Sends M .staticcall (toAddressMasked (dest.eval M e)) (bytesOf M e input) ∧
      (oc.reply M.currentTarget).asWord = some ((W.rload j (.lit 0)).eval M e) := by
  obtain ⟨a, ha, h⟩ := List.exists_of_findSome?_eq_some h
  rw [Bool.cond_eq_ite] at h
  split at h
  · rename_i test
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at test
    obtain ⟨kind, dst, inp, flag, size⟩ := test
    obtain ⟨oc, mem, is⟩ := known.asks a ha ((Facts.find_sound known.facts flag).mpr rfl)
    have ok : oc.ended.error.isNone = true := by
      have := (Facts.find_sound known.facts flag).mpr rfl
      cases h : oc.ended.error.isNone with
      | true => rfl
      | false => exact absurd (is.flag.trans (by rw [h]; rfl)) this
    have long : 32 ≤ oc.ended.output.size := by
      refine size_of_not_short (M := M) (e := e) fun h => ?_
      rw [← is.reply] at h
      exact nomatch (Facts.find_sound known.facts size).mp h
    refine ⟨oc, mem, ?_, ?_⟩
    · rw [← W.eq_of_same dst, ← eq_of_listSame Piece.eq_of_same inp, ← kind]
      exact is.sends
    · show (if oc.ended.error.isNone = true ∧ 32 ≤ oc.ended.output.size then some (loadWord oc.ended.output 0 32)
        else none) = some (loadWord (e.b a.reply) 0 32)
      rw [ite_eq_left ⟨ok, long⟩, is.reply]
  · cases h

end AaveV3EthereumVerify.Proofs.Sym
