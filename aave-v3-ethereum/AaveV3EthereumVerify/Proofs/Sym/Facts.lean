import AaveV3EthereumVerify.Proofs.Sym.Word
import EthLib.Base.Proofs.Address

/-!
# What a path knows about its words (`AaveV3EthereumVerify.Proofs.Sym.Facts`)

`Facts` are the branch conditions that a path has passed. `W.range` bounds a word from below and from above
under these facts, and `W.decide` decides a branch condition where the facts do.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address toAddressMasked)
open EthLib.Execution.Evm
open AaveV3EthereumVerify.Spec

/-- The largest sizes of the calldata and of the return data that the path may meet. -/
structure Limits where
  calldata : Nat
  reply : Nat
  /-- If it is some number, a callee replies with no more bytes than that. `reply` is for all unknown bytes, also for those
  of the memory. -/
  callee : Option Nat := none

/-- The limits hold of a run. -/
structure Limits.Hold (L : Limits) (M : Msg) (e : Env) : Prop where
  calldata : M.calldata.size ≤ L.calldata
  reply : ∀ k, (e.b k).size ≤ L.reply
  small : L.reply < P
  smallCalldata : L.calldata < P

/-- Branch conditions, each one with whether it is met. -/
abbrev Facts := List (W × Bool)

/-- A condition is met when its word is not zero. -/
def Facts.Hold (M : Msg) (e : Env) (F : Facts) : Prop :=
  ∀ f ∈ F, f.1.eval M e ≠ 0 ↔ f.2 = true

/-- Bounds of a word. -/
abbrev Range := Nat × Nat

def Range.Has (r : Range) (x : U256) : Prop := r.1 ≤ x.toNat ∧ x.toNat ≤ r.2

/-- The bounds that every word meets. -/
def full : Range := (0, P - 1)

theorem full_has (x : U256) : full.Has x := by
  have := x.isLt
  constructor <;> simp only [full, P] <;> omega

/-- Two bounds at once. -/
def Range.meet (r s : Range) : Range := (max r.1 s.1, min r.2 s.2)

theorem Range.Has.meet {r s : Range} {x : U256} (hr : r.Has x) (hs : s.Has x) : (r.meet s).Has x := by
  unfold Range.Has Range.meet at *
  dsimp only
  omega

/-- What one condition says about the word `w`. -/
def factRange (w c : W) (b : Bool) : Range :=
  match c with
  | .bin .gt x (.lit n) =>
    bif x.same w then bif b then (n % P + 1, P - 1) else (0, n % P) else full
  | .bin .lt x (.lit n) =>
    bif x.same w then bif b then (0, n % P - 1) else (n % P, P - 1) else full
  | .bin .gt (.lit n) x =>
    bif x.same w then bif b then (0, n % P - 1) else (n % P, P - 1) else full
  | .bin .lt (.lit n) x =>
    bif x.same w then bif b then (n % P + 1, P - 1) else (0, n % P) else full
  | .bin .slt x (.lit n) =>
    bif x.same w then bif b then full else
      bif Nat.blt (n % P) (2 ^ 255) then (n % P, 2 ^ 255 - 1) else full
    else full
  | .bin .eq x (.lit n) =>
    bif x.same w then bif b then (n % P, n % P) else full else full
  | .bin .eq (.lit n) x =>
    bif x.same w then bif b then (n % P, n % P) else full else full
  | c => bif c.same w then bif b then (1, P - 1) else (0, 0) else full

theorem ne_zero_ite {p : Prop} [Decidable p] : (if p then (1 : U256) else 0) ≠ 0 ↔ p := by
  split <;> simp_all

theorem toSigned_of_lt {x : U256} (h : x.toNat < 2 ^ 255) :
    EthLib.Base.U256.toSigned x = x.toNat := by
  simp [EthLib.Base.U256.toSigned, h]

theorem toSigned_neg_of_le {x : U256} (h : 2 ^ 255 ≤ x.toNat) :
    EthLib.Base.U256.toSigned x < 0 := by
  have := x.isLt
  simp only [EthLib.Base.U256.toSigned]
  split <;> omega

variable {M : Msg} {e : Env} {L : Limits} {F : Facts}

/-- The word of a comparison is not zero exactly when the comparison holds. -/
theorem one_or_zero {p : Prop} [Decidable p] {b : Bool}
    (h : (if p then (1 : U256) else 0) ≠ 0 ↔ b = true) : p ↔ b = true := by
  by_cases hp : p <;> simp_all

theorem factRange_has {w c : W} {b : Bool} (h : c.eval M e ≠ 0 ↔ b = true) :
    (factRange w c b).Has (w.eval M e) := by
  have hw := (w.eval M e).isLt
  unfold factRange
  split
  case h_8 =>
    cases hs : W.same _ w with
    | false => exact full_has _
    | true =>
      have hx := W.eq_of_same hs
      subst hx
      cases b with
      | true =>
        have hz : (W.eval M e c).toNat ≠ 0 := fun h0 =>
          (h.mpr rfl) (BitVec.eq_of_toNat_eq (by simpa using h0))
        show 1 ≤ _ ∧ _ ≤ P - 1
        unfold P
        omega
      | false =>
        have hz : W.eval M e c = 0 := Classical.not_not.mp fun h0 => nomatch h.mp h0
        rw [hz]
        exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  case h_5 x n =>
    cases hs : W.same _ w with
    | false => exact full_has _
    | true =>
      have hx := W.eq_of_same hs
      subst hx
      cases b with
      | true => exact full_has _
      | false =>
        show Range.Has (bif Nat.blt (n % P) (2 ^ 255) then (n % P, 2 ^ 255 - 1) else full) _
        cases hn : Nat.blt (n % P) (2 ^ 255) with
        | false => exact full_has _
        | true =>
          have hn' : n % P < 2 ^ 255 := Nat.le_of_ble_eq_true hn
          have hv : (BitVec.ofNat 256 n).toNat = n % P := by simp [P]
          replace h := (one_or_zero h).not.mpr Bool.false_ne_true
          rw [W.eval_lit, toSigned_of_lt (x := BitVec.ofNat 256 n) (by omega), hv] at h
          show n % P ≤ _ ∧ _ ≤ 2 ^ 255 - 1
          by_cases hneg : 2 ^ 255 ≤ (x.eval M e).toNat
          · have := toSigned_neg_of_le hneg
            omega
          · rw [toSigned_of_lt (by omega)] at h
            omega
  case h_6 x n =>
    cases hs : W.same _ w with
    | false => exact full_has _
    | true =>
      have hx := W.eq_of_same hs
      subst hx
      cases b with
      | false => exact full_has _
      | true =>
        have := congrArg BitVec.toNat ((one_or_zero h).mpr rfl)
        simp only [W.eval_lit, BitVec.toNat_ofNat] at this
        show n % P ≤ _ ∧ _ ≤ n % P
        unfold P
        omega
  case h_7 n x _ =>
    cases hs : W.same _ w with
    | false => exact full_has _
    | true =>
      have hx := W.eq_of_same hs
      subst hx
      cases b with
      | false => exact full_has _
      | true =>
        have := congrArg BitVec.toNat ((one_or_zero h).mpr rfl)
        simp only [W.eval_lit, BitVec.toNat_ofNat] at this
        show n % P ≤ _ ∧ _ ≤ n % P
        unfold P
        omega
  all_goals
    cases hs : W.same _ w with
    | false => exact full_has _
    | true =>
      have hx := W.eq_of_same hs
      subst hx
      replace h := one_or_zero h
      simp only [W.eval_lit, BitVec.toNat_ofNat] at h
      cases b
      all_goals
        simp only [Bool.false_eq_true, iff_false, iff_true] at h
        simp only [Bool.cond_true, Bool.cond_false, Range.Has, P]
        omega

/-- What all conditions together say about the word `w`. -/
def factsRange (w : W) : Facts → Range → Range
  | [], r => r
  | (c, b) :: F, r => factsRange w F (r.meet (factRange w c b))

theorem factsRange_has {w : W} : ∀ {F : Facts} {r : Range}, F.Hold M e → r.Has (w.eval M e) →
    (factsRange w F r).Has (w.eval M e)
  | [], _, _, hr => hr
  | (c, b) :: F, r, h, hr => by
    unfold factsRange
    exact factsRange_has (F := F) (fun f hf => h f (List.mem_cons_of_mem _ hf))
      (hr.meet (factRange_has (h (c, b) List.mem_cons_self)))

/-- A mask that keeps the bits from `j` up rounds down to a multiple of `2 ^ j`. -/
theorem and_mask {x n j : Nat} (hx : x < P) (hn : n < P) (hj : 2 ^ j = P - n) :
    x &&& n = x - x % 2 ^ j := by
  have hle : j ≤ 256 := by
    rcases Nat.lt_or_ge 256 j with h | h
    · have := Nat.pow_lt_pow_right (a := 2) (by omega) h
      unfold P at *
      omega
    · exact h
  have hP : 2 ^ (j + (256 - j)) = P := by
    unfold P
    congr 1
    omega
  have hsplit : n = 2 ^ j * (2 ^ (256 - j) - 1) := by
    rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add, hP]
    omega
  have hdiv : x &&& n = 2 ^ j * (x / 2 ^ j) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, hsplit, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul,
      Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
    by_cases hi : j ≤ i
    · by_cases h2 : i - j < 256 - j
      · simp [hi, h2, Nat.sub_add_cancel hi]
      · have : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
          (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [this, hi, Nat.sub_add_cancel hi]
    · simp [hi]
  rw [hdiv]
  have := Nat.div_add_mod x (2 ^ j)
  omega

/-- The bounds of `x` and-ed with the mask `n`. -/
def maskRange (r : Range) (n : Nat) : Range :=
  bif Nat.beq (2 ^ Nat.log2 (P - n)) (P - n) then (r.1 - (P - n - 1), min r.2 n) else (0, min r.2 n)

theorem maskRange_has {r : Range} {x : U256} {n : Nat} (hn : n < P) (hr : r.Has x) :
    (maskRange r n).Has (x &&& BitVec.ofNat 256 n) := by
  have hv : (x &&& BitVec.ofNat 256 n).toNat = x.toNat &&& n := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have h1 : x.toNat &&& n ≤ x.toNat := Nat.and_le_left
  have h2 : x.toNat &&& n ≤ n := Nat.and_le_right
  unfold maskRange
  cases hb : Nat.beq (2 ^ Nat.log2 (P - n)) (P - n) with
  | false =>
    simp only [Bool.cond_false, Range.Has, hv] at *
    omega
  | true =>
    have h3 := and_mask x.isLt hn (Nat.eq_of_beq_eq_true hb)
    have h4 : x.toNat % 2 ^ Nat.log2 (P - n) < P - n :=
      Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.eq_of_beq_eq_true hb)
    simp only [Bool.cond_true, Range.Has, hv] at *
    omega

def addRange (r s : Range) : Range :=
  bif Nat.blt (r.2 + s.2) P then (r.1 + s.1, r.2 + s.2)
  else bif Nat.ble P (r.1 + s.1) then (r.1 + s.1 - P, r.2 + s.2 - P) else full

theorem addRange_has {r s : Range} {x y : U256} (hr : r.Has x) (hs : s.Has y) :
    (addRange r s).Has (x + y) := by
  have hv : (x + y).toNat = (x.toNat + y.toNat) % P := BitVec.toNat_add ..
  have hx := x.isLt
  have hy := y.isLt
  unfold addRange
  cases h1 : Nat.blt (r.2 + s.2) P with
  | true =>
    have h1' : r.2 + s.2 < P := Nat.le_of_ble_eq_true h1
    simp only [Bool.cond_true, Range.Has, hv, P] at *
    omega
  | false =>
    cases h2 : Nat.ble P (r.1 + s.1) with
    | true =>
      have h2' : P ≤ r.1 + s.1 := Nat.le_of_ble_eq_true h2
      simp only [Bool.cond_true, Bool.cond_false, Range.Has, hv, P] at *
      omega
    | false => exact full_has _

def subRange (r s : Range) : Range :=
  bif Nat.ble s.2 r.1 then (r.1 - s.2, r.2 - s.1) else full

theorem subRange_has {r s : Range} {x y : U256} (hr : r.Has x) (hs : s.Has y) :
    (subRange r s).Has (x - y) := by
  have hv : (x - y).toNat = (P - y.toNat + x.toNat) % P := BitVec.toNat_sub ..
  have hx := x.isLt
  have hy := y.isLt
  unfold subRange
  cases h1 : Nat.ble s.2 r.1 with
  | true =>
    have h1' : s.2 ≤ r.1 := Nat.le_of_ble_eq_true h1
    simp only [Bool.cond_true, Range.Has, hv, P] at *
    omega
  | false => exact full_has _

def mulRange (r s : Range) : Range :=
  bif Nat.blt (r.2 * s.2) P then (r.1 * s.1, r.2 * s.2) else full

theorem mulRange_has {r s : Range} {x y : U256} (hr : r.Has x) (hs : s.Has y) :
    (mulRange r s).Has (x * y) := by
  have hv : (x * y).toNat = (x.toNat * y.toNat) % P := BitVec.toNat_mul ..
  unfold mulRange
  cases h1 : Nat.blt (r.2 * s.2) P with
  | true =>
    have h1' : r.2 * s.2 < P := Nat.le_of_ble_eq_true h1
    have h2 := Nat.mul_le_mul hr.2 hs.2
    have h3 := Nat.mul_le_mul hr.1 hs.1
    simp only [Bool.cond_true, Range.Has, hv]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h2 h1')]
    exact ⟨h3, h2⟩
  | false => exact full_has _

def divRange (r : Range) (n : Nat) : Range :=
  bif Nat.beq n 0 then full else (r.1 / n, r.2 / n)

theorem divRange_has {r : Range} {x : U256} {n : Nat} (hn : n < P) (hr : r.Has x) :
    (divRange r n).Has (div x (BitVec.ofNat 256 n)) := by
  unfold divRange
  cases h1 : Nat.beq n 0 with
  | true => exact full_has _
  | false =>
    have h0 : n ≠ 0 := fun h => by rw [h] at h1; cases h1
    have hv : (BitVec.ofNat 256 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    have hne : BitVec.ofNat 256 n ≠ 0 := fun h => h0 (by rw [← hv, h]; rfl)
    have hd : (div x (BitVec.ofNat 256 n)).toNat = x.toNat / n := by
      unfold div
      rw [ite_eq_right hne, BitVec.toNat_ofNat, hv]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) x.isLt)
    simp only [Bool.cond_false, Range.Has, hd]
    exact ⟨Nat.div_le_div_right hr.1, Nat.div_le_div_right hr.2⟩


def shrRange (n : Nat) (r : Range) : Range :=
  bif Nat.blt n 256 then (r.1 / 2 ^ n, r.2 / 2 ^ n) else (0, 0)

theorem shrRange_has {r : Range} {x : U256} {n : Nat} (hn : n < P) (hr : r.Has x) :
    (shrRange n r).Has (bitwiseShr (BitVec.ofNat 256 n) x) := by
  have hv : (BitVec.ofNat 256 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  unfold shrRange bitwiseShr
  rw [hv]
  cases h1 : Nat.blt n 256 with
  | true =>
    have h1' : n < 256 := Nat.le_of_ble_eq_true h1
    simp only [Bool.cond_true, h1', ite_true, Range.Has, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    exact ⟨Nat.div_le_div_right hr.1, Nat.div_le_div_right hr.2⟩
  | false =>
    have h1' : ¬n < 256 := fun h => by
      have h2 : Nat.blt n 256 = true := Nat.ble_eq_true_of_le h
      rw [h2] at h1; cases h1
    simp only [Bool.cond_false, h1', ite_false]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩

def shlRange (n : Nat) (r : Range) : Range :=
  bif Nat.blt n 256 then bif Nat.blt (r.2 * 2 ^ n) P then (r.1 * 2 ^ n, r.2 * 2 ^ n) else full
  else (0, 0)

theorem shlRange_has {r : Range} {x : U256} {n : Nat} (hn : n < P) (hr : r.Has x) :
    (shlRange n r).Has (bitwiseShl (BitVec.ofNat 256 n) x) := by
  have hv : (BitVec.ofNat 256 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  unfold shlRange bitwiseShl
  rw [hv]
  cases h1 : Nat.blt n 256 with
  | true =>
    have h1' : n < 256 := Nat.le_of_ble_eq_true h1
    cases h2 : Nat.blt (r.2 * 2 ^ n) P with
    | true =>
      have h2' : r.2 * 2 ^ n < P := Nat.le_of_ble_eq_true h2
      have h3 := Nat.mul_le_mul_right (2 ^ n) hr.1
      have h4 := Nat.mul_le_mul_right (2 ^ n) hr.2
      simp only [Bool.cond_true, h1', ite_true, Range.Has, BitVec.toNat_shiftLeft,
        Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h4 h2')]
      exact ⟨h3, h4⟩
    | false => simp only [Bool.cond_true, Bool.cond_false]; exact full_has _
  | false =>
    have h1' : ¬n < 256 := fun h => by
      have h2 : Nat.blt n 256 = true := Nat.ble_eq_true_of_le h
      rw [h2] at h1; cases h1
    simp only [Bool.cond_false, h1', ite_false]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- The word `n`, when `w` is `n` rounded up to a multiple of 32. -/
def W.ceiled : W → Option W
  | .bin .and (.bin .add (.lit a) n) (.lit m) => bif Nat.beq a 31 && Nat.beq m (P - 32) then some n else none
  | .bin .mul (.bin .div (.bin .add (.lit b) n) (.lit c)) (.lit a) =>
    bif Nat.beq a 32 && (Nat.beq b 31 && Nat.beq c 32) then some n else none
  | .bin .mul (.lit a) (.bin .div (.bin .add (.lit b) n) (.lit c)) =>
    bif Nat.beq a 32 && (Nat.beq b 31 && Nat.beq c 32) then some n else none
  | _ => none

theorem W.ceiled_spec {w n : W} (h : w.ceiled = some n) (small : (n.eval M e).toNat + 31 < P) :
    (w.eval M e).toNat = ((n.eval M e).toNat + 31) / 32 * 32 := by
  have sum : (BitVec.ofNat 256 31 + n.eval M e).toNat = (n.eval M e).toNat + 31 := by
    rw [BitVec.toNat_add, show (BitVec.ofNat 256 31).toNat = 31 from rfl, Nat.add_comm]
    exact Nat.mod_eq_of_lt small
  have product : (div (BitVec.ofNat 256 31 + n.eval M e) (BitVec.ofNat 256 32) * BitVec.ofNat 256 32).toNat =
      ((n.eval M e).toNat + 31) / 32 * 32 := by
    have hd : (div (BitVec.ofNat 256 31 + n.eval M e) (BitVec.ofNat 256 32)).toNat =
        ((n.eval M e).toNat + 31) / 32 := by
      unfold div
      rw [ite_eq_right (by decide), BitVec.toNat_ofNat, sum, show (BitVec.ofNat 256 32).toNat = 32 from rfl]
      exact Nat.mod_eq_of_lt (by unfold P at small; omega)
    rw [BitVec.toNat_mul, hd, show (BitVec.ofNat 256 32).toNat = 32 from rfl]
    exact Nat.mod_eq_of_lt (by unfold P at small; omega)
  unfold W.ceiled at h
  split at h
  · rename_i a n' m
    cases hc : (Nat.beq a 31 && Nat.beq m (P - 32)) with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc] at h
      cases h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2]
      show (bitwiseAnd (BitVec.ofNat 256 31 + n.eval M e) (BitVec.ofNat 256 (P - 32))).toNat = _
      unfold bitwiseAnd
      rw [BitVec.toNat_and, sum, show (BitVec.ofNat 256 (P - 32)).toNat = P - 32 by decide,
        and_mask (j := 5) small (by decide) (by decide)]
      omega
  · rename_i b n' c a
    cases hc : (Nat.beq a 32 && (Nat.beq b 31 && Nat.beq c 32)) with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc] at h
      cases h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h2
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3]
      exact product
  · rename_i a b n' c
    cases hc : (Nat.beq a 32 && (Nat.beq b 31 && Nat.beq c 32)) with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc] at h
      cases h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h2
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3]
      show (BitVec.ofNat 256 32 * div (BitVec.ofNat 256 31 + n.eval M e) (BitVec.ofNat 256 32)).toNat = _
      rw [BitVec.mul_comm]
      exact product
  · cases h

/-- Bounds of `a - b`. Less than 32 is added when `b` is rounded up. -/
def restRange (a b : W) (r s : Range) : Range :=
  match a.ceiled with
  | some n => bif n.same b && Nat.blt (s.2 + 31) P then (0, 31) else subRange r s
  | none => subRange r s

theorem restRange_has {a b : W} {r s : Range} (hr : r.Has (a.eval M e)) (hs : s.Has (b.eval M e)) :
    (restRange a b r s).Has (a.eval M e - b.eval M e) := by
  unfold restRange
  split
  · rename_i n hn
    cases hc : (n.same b && Nat.blt (s.2 + 31) P) with
    | false => exact subRange_has hr hs
    | true =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
      have h2 : s.2 + 31 < P := Nat.le_of_ble_eq_true h2
      have h3 := hs.2
      have h4 := W.ceiled_spec (M := M) (e := e) hn (by rw [W.eq_of_same h1]; omega)
      rw [W.eq_of_same h1] at h4
      have h5 : (a.eval M e - b.eval M e).toNat = (a.eval M e).toNat - (b.eval M e).toNat := by
        have := (a.eval M e).isLt
        rw [BitVec.toNat_sub]
        unfold P at *
        omega
      show 0 ≤ _ ∧ _ ≤ 31
      rw [h5, h4]
      omega
  · exact subRange_has hr hs

theorem toNat_toU256_lt (a : Address) : a.toU256.toNat ≤ 2 ^ 160 - 1 := by
  have h := EthLib.Base.Address.toNat_toU256_lt a
  omega

/-- Bounds of a word. -/
def W.range (L : Limits) (F : Facts) (w : W) : Range :=
  factsRange w F <| match w with
  | .lit n => (n % P, n % P)
  | .env .address | .env .caller => (0, 2 ^ 160 - 1)
  | .env .calldatasize => (0, L.calldata)
  | .rsize _ => (0, L.reply)
  | .un .iszero _ => (0, 1)
  | .bin .lt _ _ | .bin .gt _ _ | .bin .slt _ _ | .bin .sgt _ _ | .bin .eq _ _ => (0, 1)
  | .bin .add a b => addRange (a.range L F) (b.range L F)
  | .bin .sub a b => restRange a b (a.range L F) (b.range L F)
  | .bin .mul a b => mulRange (a.range L F) (b.range L F)
  | .bin .div a (.lit n) => divRange (a.range L F) (n % P)
  | .bin .and a (.lit n) => maskRange (a.range L F) (n % P)
  | .bin .and (.lit n) a => maskRange (a.range L F) (n % P)
  | .bin .shr (.lit n) a => shrRange (n % P) (a.range L F)
  | .bin .shl (.lit n) a => shlRange (n % P) (a.range L F)
  | _ => full

theorem flag_has {p : Prop} [Decidable p] : Range.Has (0, 1) (if p then (1 : U256) else 0) := by
  split <;> constructor <;> decide

theorem W.range_has (hL : L.Hold M e) (hF : F.Hold M e) (w : W) :
    (w.range L F).Has (w.eval M e) := by
  induction w with
  | lit n =>
    unfold W.range
    refine factsRange_has hF ?_
    simp only [W.eval_lit, Range.Has, BitVec.toNat_ofNat, P]
    omega
  | var i => unfold W.range; exact factsRange_has hF (full_has _)
  | env x =>
    unfold W.range
    refine factsRange_has hF ?_
    cases x with
    | address => exact ⟨Nat.zero_le _, toNat_toU256_lt _⟩
    | caller => exact ⟨Nat.zero_le _, toNat_toU256_lt _⟩
    | callvalue => exact full_has _
    | timestamp => exact full_has _
    | calldatasize =>
      refine ⟨Nat.zero_le _, ?_⟩
      show (BitVec.ofNat 256 M.calldata.size).toNat ≤ L.calldata
      rw [BitVec.toNat_ofNat]
      exact Nat.le_trans (Nat.mod_le ..) hL.calldata
  | un f a ih =>
    unfold W.range
    refine factsRange_has hF ?_
    cases f with
    | iszero => exact flag_has
    | not => exact full_has _
  | rsize k =>
    unfold W.range
    refine factsRange_has hF ?_
    refine ⟨Nat.zero_le _, ?_⟩
    show (BitVec.ofNat 256 (e.b k).size).toNat ≤ L.reply
    rw [BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.mod_le ..) (hL.reply k)
  | cdload | rload | hash1 | hash2 => unfold W.range; exact factsRange_has hF (full_has _)
  | bin f a b iha ihb =>
    have hm : ∀ n, n % P < P := fun n => Nat.mod_lt _ (by unfold P; omega)
    unfold W.range
    refine factsRange_has hF ?_
    split
    all_goals try rename_i heq; cases heq
    all_goals first
      | exact full_has _
      | exact flag_has
      | exact addRange_has iha ihb
      | exact restRange_has iha ihb
      | exact mulRange_has iha ihb
      | (simp only [W.eval_bin, W.eval_lit]; rw [← ofNat_mod_P]
         first
           | exact divRange_has (hm _) iha
           | exact maskRange_has (hm _) iha
           | (simp only [Bin.fn, bitwiseAnd]; rw [BitVec.and_comm]; exact maskRange_has (hm _) ihb)
           | exact shrRange_has (hm _) ihb
           | exact shlRange_has (hm _) ihb)


/-! ## Conditions -/

/-- A condition without its negations, and whether an even number of them went away. -/
def W.strip : W → Bool → W × Bool
  | .un .iszero a, b => a.strip (!b)
  | w, b => (w, b)

theorem isZero_ne_zero (x : U256) : isZero x ≠ 0 ↔ x = 0 := by
  unfold isZero
  exact ne_zero_ite

theorem W.strip_eval : ∀ (w : W) (b : Bool),
    ((w.strip b).1.eval M e ≠ 0 ↔ (w.strip b).2 = true) ↔ (w.eval M e ≠ 0 ↔ b = true) := by
  intro w
  induction w with
  | un f a ih =>
    intro b
    cases f with
    | not => exact Iff.rfl
    | iszero =>
      unfold W.strip
      rw [ih]
      show _ ↔ (isZero (a.eval M e) ≠ 0 ↔ b = true)
      rw [isZero_ne_zero]
      by_cases h : a.eval M e = 0 <;> cases b <;> simp [h]
  | _ => intro b; exact Iff.rfl

/-- A number `d` with `b = a + d`, when `a` is a part of `b` but for a number. -/
def W.gap (a b : W) : Option W :=
  match W.minus b a with
  | some d => some d
  | none => match a with
    | .bin .add (.lit m) y => match W.less b y with
      | some r => some (W.addK ((P - m % P) % P) r)
      | none => none
    | _ => W.less b a

theorem W.eval_gap {a b d : W} (h : W.gap a b = some d) : b.eval M e = d.eval M e + a.eval M e := by
  unfold W.gap at h
  split at h
  · rename_i d' hd
    cases h
    exact W.eval_minus hd
  · split at h
    · rename_i m y _
      split at h
      · rename_i r hr
        cases h
        rw [W.eval_addK, ofNat_neg, W.eval_less hr]
        show _ = -BitVec.ofNat 256 m + r.eval M e + (BitVec.ofNat 256 m + y.eval M e)
        generalize BitVec.ofNat 256 m = u
        generalize W.eval M e r = v
        generalize W.eval M e y = w
        rw [BitVec.add_comm (-u) v, BitVec.add_assoc, ← BitVec.add_assoc (-u), BitVec.add_left_neg, BitVec.zero_add]
      · cases h
    · exact W.eval_less h

/-- Whether `a ≤ b` follows from bounds, or from a bound of their difference. -/
def W.near (L : Limits) (F : Facts) (a b : W) : Bool :=
  Nat.ble (a.range L F).2 (b.range L F).1 ||
    match W.gap a b with
    | some d => Nat.blt ((a.range L F).2 + (d.range L F).2) P
    | none => false

theorem W.near_sound (hL : L.Hold M e) (hF : F.Hold M e) {a b : W} (h : a.near L F b = true) :
    (a.eval M e).toNat ≤ (b.eval M e).toNat := by
  unfold W.near at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact Nat.le_trans (W.range_has hL hF a).2
      (Nat.le_trans (Nat.le_of_ble_eq_true h) (W.range_has hL hF b).1)
  · split at h
    · rename_i d hd
      have h1 := (W.range_has hL hF a).2
      have h2 := (W.range_has hL hF d).2
      have h3 : (a.range L F).2 + (d.range L F).2 < P := Nat.le_of_ble_eq_true h
      rw [W.eval_gap hd, BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
        (Nat.add_comm _ _ ▸ Nat.add_le_add h1 h2) h3)]
      exact Nat.le_add_left _ _
    · cases h

/-- `w` as it was before it was rounded up. -/
def W.raw (w : W) : W :=
  match w.ceiled with
  | some n => n
  | none => w

/-- If `w` is rounded up, then that did not overflow. -/
def W.rounds (L : Limits) (F : Facts) (w : W) : Bool :=
  match w.ceiled with
  | some n => Nat.blt ((n.range L F).2 + 31) P
  | none => true

theorem W.raw_le (hL : L.Hold M e) (hF : F.Hold M e) {w : W} (h : w.rounds L F = true) :
    (w.raw.eval M e).toNat ≤ (w.eval M e).toNat := by
  unfold W.rounds at h
  unfold W.raw
  cases hc : w.ceiled with
  | none => exact Nat.le_refl _
  | some n =>
    rw [hc] at h
    have h : (n.range L F).2 + 31 < P := Nat.le_of_ble_eq_true h
    have h1 := (W.range_has hL hF n).2
    rw [W.ceiled_spec hc (by omega)]
    show (n.eval M e).toNat ≤ _
    omega

/-- No part of the sum `w` overflows. -/
def W.sums (L : Limits) (F : Facts) : W → Bool
  | .bin .add a b => a.sums L F && (b.sums L F && Nat.blt ((a.range L F).2 + (b.range L F).2) P)
  | w => w.rounds L F

/-- The sum `w` with the parts that were rounded up as they were before, except for the parts of `keep`. -/
def W.floor (keep : W) : W → W
  | .bin .add a b => W.add' (W.floor keep a) (W.floor keep b)
  | w => match W.minus keep w with
    | some _ => w
    | none => w.raw

theorem W.floor_le (hL : L.Hold M e) (hF : F.Hold M e) {keep w : W} : w.sums L F = true →
    ((W.floor keep w).eval M e).toNat ≤ (w.eval M e).toNat := by
  have one : ∀ {w : W}, w.rounds L F = true →
      ((match W.minus keep w with | some _ => w | none => w.raw : W).eval M e).toNat ≤ (w.eval M e).toNat := by
    intro w h
    split
    · exact Nat.le_refl _
    · exact W.raw_le hL hF h
  induction w with
  | bin f a b iha ihb =>
    intro h
    cases f with
    | add =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h2
      have h3 : (a.range L F).2 + (b.range L F).2 < P := Nat.le_of_ble_eq_true h3
      have ha := (W.range_has hL hF a).2
      have hb := (W.range_has hL hF b).2
      have h1 := iha h1
      have h2 := ihb h2
      show ((W.add' (W.floor keep a) (W.floor keep b)).eval M e).toNat ≤ (a.eval M e + b.eval M e).toNat
      rw [W.eval_add', BitVec.toNat_add, BitVec.toNat_add]
      unfold P at h3
      omega
    | _ => exact one h
  | lit | var | env | un | cdload | rsize | rload | hash1 | hash2 => exact one

/-- Whether `a ≤ b` holds for certain. -/
def W.le (L : Limits) (F : Facts) (a b : W) : Bool :=
  a.same b || (a.near L F b || (!((W.floor a b).same b) && (b.sums L F && a.near L F (W.floor a b))))

theorem W.le_sound (hL : L.Hold M e) (hF : F.Hold M e) {a b : W} (h : a.le L F b = true) :
    (a.eval M e).toNat ≤ (b.eval M e).toNat := by
  unfold W.le at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [W.eq_of_same h]
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · exact W.near_sound hL hF h
    · obtain ⟨-, h⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      exact Nat.le_trans (W.near_sound hL hF h2) (W.floor_le hL hF h1)

/-- Whether `a < b` holds for certain. -/
def W.lt (L : Limits) (F : Facts) (a b : W) : Bool :=
  Nat.blt (a.range L F).2 (b.range L F).1 ||
    match W.minus b a with
    | some d => Nat.blt 0 (d.range L F).1 && Nat.blt ((a.range L F).2 + (d.range L F).2) P
    | none => false

theorem W.lt_sound (hL : L.Hold M e) (hF : F.Hold M e) {a b : W} (h : a.lt L F b = true) :
    (a.eval M e).toNat < (b.eval M e).toNat := by
  unfold W.lt at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact Nat.lt_of_le_of_lt (W.range_has hL hF a).2
      (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true h) (W.range_has hL hF b).1)
  · split at h
    · rename_i d hd
      obtain ⟨h0, h⟩ := Bool.and_eq_true_iff.mp h
      have h1 := (W.range_has hL hF a).2
      have h2 := (W.range_has hL hF d).2
      have h4 : 0 < (d.eval M e).toNat :=
        Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true h0) (W.range_has hL hF d).1
      have h3 : (a.range L F).2 + (d.range L F).2 < P := Nat.le_of_ble_eq_true h
      rw [W.eval_minus hd, BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
        (Nat.add_comm _ _ ▸ Nat.add_le_add h1 h2) h3)]
      omega
    · cases h

/-- Whether a condition is a fact already. -/
def Facts.find (w : W) : Facts → Option Bool
  | [] => none
  | (c, b) :: F => bif c.same w then some b else Facts.find w F

theorem Facts.find_sound {w : W} : ∀ {F : Facts} {b : Bool}, F.Hold M e → F.find w = some b →
    (w.eval M e ≠ 0 ↔ b = true)
  | (c, b') :: F, b, hF, h => by
    unfold Facts.find at h
    cases hs : c.same w with
    | true =>
      rw [hs] at h
      cases h
      rw [← W.eq_of_same hs]
      exact hF (c, b') List.mem_cons_self
    | false =>
      rw [hs] at h
      exact Facts.find_sound (F := F) (fun f hf => hF f (List.mem_cons_of_mem _ hf)) h

/-- A condition without outer negations, when the facts decide it. -/
def W.core (L : Limits) (F : Facts) (w : W) : Option Bool :=
  match F.find w with
  | some b => some b
  | none =>
    let r := w.range L F
    bif Nat.blt 0 r.1 then some true else bif Nat.beq r.2 0 then some false else
      match w with
      | .bin .lt a b => bif a.lt L F b then some true else bif b.le L F a then some false else none
      | .bin .gt a b => bif b.lt L F a then some true else bif a.le L F b then some false else none
      | .bin .slt a b =>
        bif Nat.blt (a.range L F).2 (2 ^ 255) && Nat.blt (b.range L F).2 (2 ^ 255) then
          bif a.lt L F b then some true else bif b.le L F a then some false else none
        else none
      | .bin .eq a b =>
        bif a.same b then some true else
          bif a.lt L F b || b.lt L F a then some false else none
      | _ => none

theorem W.core_sound (hL : L.Hold M e) (hF : F.Hold M e) {w : W} {b : Bool}
    (h : w.core L F = some b) : w.eval M e ≠ 0 ↔ b = true := by
  have hr := W.range_has hL hF w
  unfold W.core at h
  split at h
  · rename_i b' hb'
    cases h
    exact Facts.find_sound hF hb'
  · dsimp only at h
    cases h1 : Nat.blt 0 (w.range L F).1 with
    | true =>
      rw [h1] at h
      cases h
      have h1' : 0 < (w.range L F).1 := Nat.le_of_ble_eq_true h1
      have hlow := hr.1
      refine ⟨fun _ => rfl, fun _ h0 => ?_⟩
      rw [h0] at hlow
      exact absurd hlow (Nat.not_le.mpr h1')
    | false =>
      rw [h1] at h
      cases h2 : Nat.beq (w.range L F).2 0 with
      | true =>
        rw [h2] at h
        cases h
        have h2' := Nat.eq_of_beq_eq_true h2
        have hhigh := hr.2
        rw [h2'] at hhigh
        exact ⟨fun h0 => absurd (BitVec.eq_of_toNat_eq (Nat.le_zero.mp hhigh)) h0,
          fun h => nomatch h⟩
      | false =>
        rw [h2] at h
        simp only [Bool.cond_false] at h
        -- One comparison, from what is known about its two sides.
        have key : ∀ {p : Prop} [Decidable p] {t f : Bool}, (t = true → p) → (f = true → ¬p) →
            (bif t then some true else bif f then some false else none) = some b →
            ((if p then (1 : U256) else 0) ≠ 0 ↔ b = true) := by
          intro p _ t f ht hf h
          rw [ne_zero_ite]
          cases t with
          | true => cases h; exact ⟨fun _ => rfl, fun _ => ht rfl⟩
          | false =>
            cases f with
            | true => cases h; exact ⟨fun hp => absurd hp (hf rfl), fun h => nomatch h⟩
            | false => cases h
        split at h
        · exact key (W.lt_sound hL hF) (fun h => Nat.not_lt.mpr (W.le_sound hL hF h)) h
        · exact key (W.lt_sound hL hF) (fun h => Nat.not_lt.mpr (W.le_sound hL hF h)) h
        · rename_i a c _
          cases h3 : (Nat.blt (a.range L F).2 (2 ^ 255) && Nat.blt (c.range L F).2 (2 ^ 255)) with
          | false => rw [h3] at h; cases h
          | true =>
            rw [h3] at h
            obtain ⟨ha, hc⟩ := Bool.and_eq_true_iff.mp h3
            have ha' : (a.eval M e).toNat < 2 ^ 255 :=
              Nat.lt_of_le_of_lt (W.range_has hL hF a).2 (Nat.le_of_ble_eq_true ha)
            have hc' : (c.eval M e).toNat < 2 ^ 255 :=
              Nat.lt_of_le_of_lt (W.range_has hL hF c).2 (Nat.le_of_ble_eq_true hc)
            refine key (fun h => ?_) (fun h => ?_) h
            · have := W.lt_sound hL hF h
              rw [toSigned_of_lt ha', toSigned_of_lt hc']
              omega
            · have := W.le_sound hL hF h
              rw [toSigned_of_lt ha', toSigned_of_lt hc']
              omega
        · refine key (fun h => ?_) (fun h => ?_) h
          · rw [W.eq_of_same h]
          · intro heq
            rcases Bool.or_eq_true_iff.mp h with h | h
            · have := W.lt_sound hL hF h
              rw [heq] at this
              exact Nat.lt_irrefl _ this
            · have := W.lt_sound hL hF h
              rw [heq] at this
              exact Nat.lt_irrefl _ this
        · cases h

/-- A condition, when the facts decide it. -/
def W.decide (L : Limits) (F : Facts) (w : W) : Option Bool :=
  match w.strip true with
  | (v, pos) => match v.core L F with
    | some b => some (bif pos then b else !b)
    | none => none

theorem W.decide_sound (hL : L.Hold M e) (hF : F.Hold M e) {w : W} {b : Bool}
    (h : w.decide L F = some b) : w.eval M e ≠ 0 ↔ b = true := by
  have hs := W.strip_eval (M := M) (e := e) w true
  unfold W.decide at h
  revert h hs
  rcases w.strip true with ⟨v, pos⟩
  intro h hs
  dsimp only at hs h
  cases hc : v.core L F with
  | none => rw [hc] at h; cases h
  | some b' =>
    rw [hc] at h
    cases h
    have := W.core_sound hL hF hc
    cases pos <;> cases b' <;> simp_all

/-- What a condition says, in words. -/
def W.True (M : Msg) (e : Env) : W → Prop
  | .bin .lt a b => (a.eval M e).toNat < (b.eval M e).toNat
  | .bin .gt a b => (b.eval M e).toNat < (a.eval M e).toNat
  | .bin .slt a b => EthLib.Base.U256.toSigned (a.eval M e) < EthLib.Base.U256.toSigned (b.eval M e)
  | .bin .sgt a b => EthLib.Base.U256.toSigned (b.eval M e) < EthLib.Base.U256.toSigned (a.eval M e)
  | .bin .eq a b => a.eval M e = b.eval M e
  | .un .iszero a => a.eval M e = 0
  | w => w.eval M e ≠ 0

theorem W.true_iff (w : W) : w.True M e ↔ w.eval M e ≠ 0 := by
  unfold W.True
  split
  · exact ne_zero_ite.symm
  · exact ne_zero_ite.symm
  · exact ne_zero_ite.symm
  · exact ne_zero_ite.symm
  · exact ne_zero_ite.symm
  · exact (isZero_ne_zero _).symm
  · exact Iff.rfl

end AaveV3EthereumVerify.Proofs.Sym
