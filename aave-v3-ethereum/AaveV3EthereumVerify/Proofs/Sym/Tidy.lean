import AaveV3EthereumVerify.Proofs.Sym.Encode

/-!
# Words without needless masks (`AaveV3EthereumVerify.Proofs.Sym.Tidy`)

The compiler masks an address again each time that it uses it. `W.tidy` drops a mask where the facts of the path say
that it changes nothing, so the words of a call can be compared with the words that the specification names.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (U256 Address)
open EthLib.Execution.Evm
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec

variable {M : Msg} {e : Env} {F : Facts}

/-- The word is at most `n` in every run. -/
def W.atMost (n : Nat) : W → Bool
  | .lit m => Nat.ble (m % P) n
  | .env .caller | .env .address => Nat.ble (2 ^ 160 - 1) n
  | .bin .and _ (.lit m) => Nat.ble (m % P) n
  | .un .iszero _ | .bin .eq _ _ | .bin .lt _ _ | .bin .gt _ _ | .bin .slt _ _ => Nat.ble 1 n
  | _ => false

theorem W.atMost_sound {n : Nat} {a : W} (h : a.atMost n = true) : (a.eval M e).toNat ≤ n := by
  have bit : ∀ {p : Prop} [Decidable p], Nat.ble 1 n = true → (if p then (1 : U256) else 0).toNat ≤ n := by
    intro p _ h
    have := Nat.le_of_ble_eq_true h
    split
    · exact this
    · exact Nat.zero_le _
  unfold W.atMost at h
  split at h
  · rw [W.eval_lit, BitVec.toNat_ofNat]
    exact Nat.le_of_ble_eq_true h
  · exact Nat.le_trans (toNat_toU256_lt _) (Nat.le_of_ble_eq_true h)
  · exact Nat.le_trans (toNat_toU256_lt _) (Nat.le_of_ble_eq_true h)
  · rename_i a m
    show (a.eval M e &&& BitVec.ofNat 256 m).toNat ≤ n
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    exact Nat.le_trans Nat.and_le_right (Nat.le_of_ble_eq_true h)
  · exact bit h
  · exact bit h
  · exact bit h
  · exact bit h
  · exact bit h
  · cases h

/-- The mask `n` changes nothing in the word `a`: `n` is `2 ^ k - 1`, and `a` is never larger, or the path has
checked it. -/
def W.within (F : Facts) (a : W) (n : Nat) : Bool :=
  (Nat.blt n P && Nat.beq (2 ^ Nat.log2 (n + 1)) (n + 1)) &&
    (a.atMost n || F.find (.bin .eq a (.bin .and a (.lit n))) == some true)

theorem W.within_sound (hF : F.Hold M e) {a : W} {n : Nat} (h : a.within F n = true) :
    a.eval M e &&& BitVec.ofNat 256 n = a.eval M e := by
  unfold W.within at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rcases Bool.or_eq_true_iff.mp h3 with h3 | h3
  · have small : (a.eval M e).toNat < n + 1 := Nat.lt_succ_of_le (W.atMost_sound h3)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.le_of_ble_eq_true h1)]
    rw [← Nat.eq_of_beq_eq_true h2] at small
    rw [show n = 2 ^ Nat.log2 (n + 1) - 1 by rw [Nat.eq_of_beq_eq_true h2]; rfl]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow small
  · exact ((W.true_iff _).mpr ((Facts.find_sound hF (beq_iff_eq.mp h3)).mpr rfl)).symm

/-- The word is 0 or 1 in every run, or the path has checked it. -/
def W.isBit (F : Facts) (a : W) : Bool :=
  a.atMost 1 || F.find (.bin .eq a (.un .iszero (.un .iszero a))) == some true

theorem isZero_isZero {x : U256} (h : x.toNat ≤ 1) : isZero (isZero x) = x := by
  have : x = 0 ∨ x = 1 := by
    rcases Nat.lt_or_ge x.toNat 1 with h' | h'
    · exact .inl (BitVec.eq_of_toNat_eq (by simpa using Nat.lt_one_iff.mp h'))
    · exact .inr (BitVec.eq_of_toNat_eq (Nat.le_antisymm h h'))
  rcases this with rfl | rfl <;> decide

theorem W.isBit_sound (hF : F.Hold M e) {a : W} (h : a.isBit F = true) :
    isZero (isZero (a.eval M e)) = a.eval M e := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact isZero_isZero (W.atMost_sound h)
  · exact ((W.true_iff _).mpr ((Facts.find_sound hF (beq_iff_eq.mp h)).mpr rfl)).symm

/-- The word `a`, already tidy, under the mask `n`. -/
def W.masked (F : Facts) (n : Nat) (a : W) : W := bif a.within F n then a else .bin .and a (.lit n)

theorem W.masked_eval (hF : F.Hold M e) (n : Nat) (a : W) :
    (a.masked F n).eval M e = a.eval M e &&& BitVec.ofNat 256 n := by
  unfold W.masked
  cases h : a.within F n with
  | true => exact (W.within_sound hF h).symm
  | false => rfl

/-- A function of a tidy word. -/
def W.tidyUn (F : Facts) : Un → W → W
  | .iszero, .un .iszero a => bif a.isBit F then a else .un .iszero (.un .iszero a)
  | f, a => .un f a

/-- A function of two tidy words. -/
def W.tidyBin (F : Facts) : Bin → W → W → W
  | .and, .lit n, a => a.masked F n
  | .and, a, .lit n => a.masked F n
  | .div, a, .bin .exp (.lit _) (.lit 0) => a
  | f, a, b => .bin f a b

/-- The same word, without masks and double negations that change nothing. -/
def W.tidy (F : Facts) : W → W
  | .bin f a b => W.tidyBin F f (a.tidy F) (b.tidy F)
  | .un f a => W.tidyUn F f (a.tidy F)
  | .cdload a => .cdload (a.tidy F)
  | .rload k a => .rload k (a.tidy F)
  | .hash1 a => .hash1 (a.tidy F)
  | .hash2 a b => .hash2 (a.tidy F) (b.tidy F)
  | w => w

theorem W.tidyUn_eval (hF : F.Hold M e) (f : Un) (a : W) : (W.tidyUn F f a).eval M e = f.fn (a.eval M e) := by
  unfold W.tidyUn
  split
  · rename_i a
    cases h : a.isBit F with
    | true => exact (W.isBit_sound hF h).symm
    | false => rfl
  · rfl

/-- The compiler divides by a power of 256, also where the power is 1. -/
theorem div_one (x : U256) (n : Nat) :
    EthLib.Execution.Evm.div x (EthLib.Execution.Evm.exp (BitVec.ofNat 256 n) (BitVec.ofNat 256 0)) = x := by
  have one : EthLib.Execution.Evm.exp (BitVec.ofNat 256 n) (BitVec.ofNat 256 0) = 1 := by
    unfold EthLib.Execution.Evm.exp
    rw [Nat.powMod_def, show (BitVec.ofNat 256 0 : U256).toNat = 0 from rfl, Nat.pow_zero]
    rfl
  rw [one]
  unfold EthLib.Execution.Evm.div
  simp

theorem W.tidyBin_eval (hF : F.Hold M e) (f : Bin) (a b : W) :
    (W.tidyBin F f a b).eval M e = f.fn (a.eval M e) (b.eval M e) := by
  unfold W.tidyBin
  split
  · exact (W.masked_eval hF _ _).trans (BitVec.and_comm _ _)
  · exact W.masked_eval hF _ _
  · exact (div_one _ _).symm
  · rfl

theorem W.tidy_eval (hF : F.Hold M e) (w : W) : (w.tidy F).eval M e = w.eval M e := by
  induction w with
  | bin f a b iha ihb => exact (W.tidyBin_eval hF ..).trans (by rw [iha, ihb]; rfl)
  | un f a ih => exact (W.tidyUn_eval hF ..).trans (by rw [ih]; rfl)
  | cdload a ih => exact congrArg (fun x : U256 => loadWord M.calldata x.toNat 32) ih
  | rload k a ih => exact congrArg (fun x : U256 => loadWord (e.b k) x.toNat 32) ih
  | hash1 a ih => exact congrArg (fun x => keccak (wordBytes x)) ih
  | hash2 a b iha ihb =>
    show keccak (wordBytes _ ++ wordBytes _) = keccak (wordBytes _ ++ wordBytes _)
    rw [iha, ihb]
  | _ => rfl

/-- The two words are the same once they are tidy. -/
def W.like (F : Facts) (a b : W) : Bool := (a.tidy F).same (b.tidy F)

theorem W.like_sound (hF : F.Hold M e) {a b : W} (h : a.like F b = true) : a.eval M e = b.eval M e := by
  rw [← W.tidy_eval hF a, ← W.tidy_eval hF b, W.eq_of_same h]

/-! ## Inputs of calls -/

/-- The same piece, with a tidy word. -/
def Piece.tidy (F : Facts) : Piece → Piece
  | .word w => .word (w.tidy F)
  | p => p

theorem bytesOf_tidy (hF : F.Hold M e) : ∀ ps : List Piece, bytesOf M e (ps.map (Piece.tidy F)) = bytesOf M e ps
  | [] => rfl
  | p :: ps => by
    show (p.tidy F).bytes M e ++ bytesOf M e (ps.map (Piece.tidy F)) = p.bytes M e ++ bytesOf M e ps
    rw [bytesOf_tidy hF ps]
    cases p with
    | word w => exact congrArg (fun x => wordBytes x ++ _) (W.tidy_eval hF w)
    | _ => rfl

/-- Once tidy, the input is the selector `n` and then the words `want`. -/
def sameInput (F : Facts) (n : Nat) (want : List W) (input : List Piece) : Bool :=
  Nat.blt n (2 ^ 32) && listSame Piece.same (input.map (Piece.tidy F)) (.part (.lit (n * 2 ^ 224)) 0 4 :: want.map .word)

theorem sameInput_sound (hF : F.Hold M e) {n : Nat} {want : List W} {input : List Piece} {values : List U256}
    (h : sameInput F n want input = true) (are : want.map (W.eval M e) = values) :
    bytesOf M e input = encodeCall n (words values) := by
  rw [sameInput, Bool.and_eq_true] at h
  rw [← bytesOf_tidy hF, eq_of_listSame Piece.eq_of_same h.2, bytesOf_call (Nat.le_of_ble_eq_true h.1), are]

end AaveV3EthereumVerify.Proofs.Sym
