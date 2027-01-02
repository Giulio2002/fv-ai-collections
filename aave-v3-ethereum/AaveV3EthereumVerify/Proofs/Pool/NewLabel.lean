import AaveV3EthereumVerify.Proofs.Pool.Configuration
import AaveV3EthereumVerify.Proofs.Pool.Label
import AaveV3EthereumVerify.Proofs.Pool.Strings

/-!
# F-22: what `configureEModeCategory` writes (`AaveV3EthereumVerify.Proofs.Pool.NewLabel`)

The words of a label as the code cuts them out of the calldata, and the storage of a category after each write.
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Base (U256 Address toAddressMasked byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.AavePoolEthImpl
open AaveV3EthereumVerify.Proofs.Sym
open AaveV3EthereumVerify.Code.AavePoolEthImpl

variable {M : Msg} {e : Env} {w w0 : World}

/-! ## The first bytes of a word -/

/-- The mask that keeps the first `r` bytes of a word. -/
def firstBytes (r : Nat) : U256 := ~~~(BitVec.allOnes 256 >>> (8 * r))

theorem firstBytes_nat {r : Nat} (hr : r ≤ 32) : (firstBytes r).toNat = 2 ^ 256 - 2 ^ (8 * (32 - r)) := by
  have split : 2 ^ 256 = 2 ^ (8 * r) * 2 ^ (8 * (32 - r)) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have p1 : 0 < 2 ^ (8 * r) := Nat.two_pow_pos _
  have p2 : 0 < 2 ^ (8 * (32 - r)) := Nat.two_pow_pos _
  have quotient : (2 ^ 256 - 1) / 2 ^ (8 * r) = 2 ^ (8 * (32 - r)) - 1 := by
    refine Nat.div_eq_of_lt_le ?_ ?_
    · rw [split, Nat.sub_mul, Nat.one_mul, Nat.mul_comm (2 ^ (8 * r))]
      omega
    · rw [Nat.sub_add_cancel p2, Nat.mul_comm, ← split]
      omega
  unfold firstBytes
  rw [BitVec.toNat_not, BitVec.toNat_ushiftRight, BitVec.toNat_allOnes, Nat.shiftRight_eq_div_pow, quotient]
  omega

theorem cut_nat (x : U256) {r : Nat} (hr : r ≤ 32) :
    (x &&& firstBytes r).toNat = x.toNat / 256 ^ (32 - r) * 256 ^ (32 - r) := by
  have pow : 2 ^ (8 * (32 - r)) = 256 ^ (32 - r) := Nat.pow_mul 2 8 (32 - r)
  have le : 2 ^ (8 * (32 - r)) ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by omega)
  have pos : 0 < 2 ^ (8 * (32 - r)) := Nat.two_pow_pos _
  rw [BitVec.toNat_and, firstBytes_nat hr, and_mask (j := 8 * (32 - r)) x.isLt (by unfold P; omega) (by unfold P; omega), pow]
  have := Nat.div_add_mod x.toNat (256 ^ (32 - r))
  rw [Nat.mul_comm] at this
  omega

/-- The code reads a word of the calldata, and keeps the bytes that belong to the text. -/
theorem cut_word {data text : ByteArray} {p q r : Nat} (hr : r ≤ 32)
    (same : ∀ j < r, byteAtOrZero data (p + j) = byteAtOrZero text (q + j))
    (zero : ∀ j, r ≤ j → j < 32 → byteAtOrZero text (q + j) = 0) :
    loadWord data p 32 &&& firstBytes r = loadWord text q 32 := by
  rw [← Logic.loadWord_wordBytes (loadWord data p 32 &&& firstBytes r), ← Logic.loadWord_wordBytes (loadWord text q 32)]
  congr 1
  refine EthLib.Base.eq_of_byteAtOrZero (by rw [size_wordBytes, size_wordBytes]) fun j => ?_
  by_cases hj : j < 32
  · rw [Logic.wordBytes_loadWord_eq_bufferBytes text, byteAtOrZero_bufferBytes, ite_eq_left hj,
      EthLib.Execution.Evm.byteAtOrZero_wordBytes _ hj, cut_nat _ hr]
    by_cases hjr : j < r
    · rw [← same j hjr]
      have byte : byteAtOrZero (wordBytes (loadWord data p 32)) j = byteAtOrZero data (p + j) := by
        rw [Logic.wordBytes_loadWord_eq_bufferBytes, byteAtOrZero_bufferBytes, ite_eq_left hj]
      rw [← byte, EthLib.Execution.Evm.byteAtOrZero_wordBytes _ hj]
      congr 1
      have pos : 0 < 256 ^ (32 - r) := Nat.pow_pos (by decide)
      rw [show 31 - j = (32 - r) + (r - 1 - j) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.mul_div_cancel _ pos]
    · rw [zero j (Nat.le_of_not_lt hjr) hj]
      have pos : 0 < 256 ^ (31 - j) := Nat.pow_pos (by decide)
      have split : 256 ^ (32 - r) = 256 ^ (j - r) * 256 * 256 ^ (31 - j) := by
        rw [← Nat.pow_succ, ← Nat.pow_add]
        congr 1
        omega
      rw [split, ← Nat.mul_assoc, Nat.mul_div_cancel _ pos, ← Nat.mul_assoc]
      refine UInt8.toNat_inj.mp ?_
      rw [UInt8.toNat_ofNat']
      exact Nat.mul_mod_left _ _
  · rw [EthLib.Base.byteAtOrZero_of_size_le (by rw [size_wordBytes]; omega),
      EthLib.Base.byteAtOrZero_of_size_le (by rw [size_wordBytes]; omega)]

/-! ## Slots of a category -/

theorem chunks_le (text : ByteArray) : chunks text ≤ (text.size + 31) / 32 := by
  unfold chunks
  split <;> omega

theorem label_slot_ne (id : BitVec 8) : World.labelSlot id ≠ categorySlot id := fun h => by
  have h := congrArg BitVec.toNat h
  unfold World.labelSlot at h
  rw [BitVec.toNat_add, show (1 : U256).toNat = 1 from rfl] at h
  have := (categorySlot id).isLt
  omega

theorem chunk_inj {id : BitVec 8} {i j : Nat} (hi : i < 2 ^ 60) (hj : j < 2 ^ 60)
    (h : chunkSlot (World.labelSlot id) i = chunkSlot (World.labelSlot id) j) : i = j := by
  have room := (far_apart id).1
  have h := congrArg BitVec.toNat h
  rw [chunk_nat (by unfold textAt; omega), chunk_nat (by unfold textAt; omega)] at h
  exact Nat.add_left_cancel h

theorem chunk_ne_label {id : BitVec 8} {i : Nat} (hi : i < 2 ^ 60) :
    chunkSlot (World.labelSlot id) i ≠ World.labelSlot id := fun h => by
  have room := (far_apart id).1
  have := own_slot_far (by unfold textAt; omega) h
  omega

theorem store_same (w : World) (slot v : U256) : (w.store slot v).storage slot = v := ite_eq_left rfl

theorem store_other (w : World) {slot other : U256} (v : U256) (h : other ≠ slot) :
    (w.store slot v).storage other = w.storage other := ite_eq_right h

/-! ## The work -/

/-- The arguments of `configureEModeCategory`, and the label that the storage holds before. -/
structure Job where
  id : BitVec 8
  ltv : BitVec 16
  threshold : BitVec 16
  bonus : BitVec 16
  isolated : Bool
  old : ByteArray
  new : ByteArray

namespace Job

variable {j : Job}

/-- The slot of the label. -/
abbrev slot (j : Job) : U256 := World.labelSlot j.id

/-- The slot of the numbers. -/
abbrev key (j : Job) : U256 := categorySlot j.id

/-- The world after the four writes to the slot of the numbers. -/
def numbers (j : Job) (w : World) : World :=
  (((w.storeField j.key 0 2 (numWord j.ltv)).storeField j.key 2 2 (numWord j.threshold)).storeField j.key 4 2
    (numWord j.bonus)).storeField j.key 22 1 (boolWord j.isolated)

/-- What is left to do once the caller and the category are checked. -/
abbrev target (j : Job) (w : World) : Script :=
  .finishIn (Configured w j.id j.ltv j.threshold j.bonus j.isolated j.old j.new) #[] .empty

/-- Sizes that real labels have, and words that lie apart from the category. -/
structure Fine (j : Job) : Prop where
  old : j.old.size < 2 ^ 32
  new : j.new.size < 2 ^ 64
  apart : LabelApart j.id (max (chunks j.old) (chunks j.new))

theorem Fine.few (fine : j.Fine) : max (chunks j.old) (chunks j.new) < 2 ^ 60 := by
  have h1 := fine.old
  have h2 := fine.new
  have h3 := chunks_le j.old
  have h4 := chunks_le j.new
  omega

theorem Fine.ne_key (fine : j.Fine) {i : Nat} (h : i < max (chunks j.old) (chunks j.new)) :
    chunkSlot j.slot i ≠ j.key := fun same => fine.apart i h 0 (by decide) (same.trans (BitVec.add_zero _).symm)

/-- The category in the world `w`, with `n` words of the new label. -/
structure Writing (j : Job) (w0 : World) (n : Nat) (w : World) : Prop where
  base : w.base = w0.base
  transient : w.transient = w0.transient
  number : w.storage j.key = (j.numbers w0).storage j.key
  words : ∀ i < n, w.storage (chunkSlot j.slot i) = loadWord j.new (32 * i) 32
  wiped : ∀ i, chunks j.new ≤ i → i < chunks j.old →
    w.storage (chunkSlot j.slot i) = w0.storage (chunkSlot j.slot i) ∨ w.storage (chunkSlot j.slot i) = 0
  others : ∀ slot, slot ≠ j.key → slot ≠ j.slot →
    (∀ i, i < max (chunks j.old) (chunks j.new) → slot ≠ chunkSlot j.slot i) → w.storage slot = w0.storage slot

/-- The four writes leave all other slots alone. -/
theorem numbers_other (w : World) {slot : U256} (h : slot ≠ j.key) : (j.numbers w).storage slot = w.storage slot := by
  unfold numbers World.storeField
  rw [store_other _ _ h, store_other _ _ h, store_other _ _ h, store_other _ _ h]

theorem Writing.start (fine : j.Fine) (w0 : World) : j.Writing w0 0 (j.numbers w0) where
  base := rfl
  transient := rfl
  number := rfl
  words _ h := absurd h (Nat.not_lt_zero _)
  wiped i _ h := .inl (numbers_other w0 (fine.ne_key (by omega)))
  others _ h _ _ := numbers_other w0 h

/-- One turn of the first loop. -/
theorem Writing.wipe (fine : j.Fine) {k : Nat} (inv : j.Writing w0 0 w) (h1 : chunks j.new ≤ k) (h2 : k < chunks j.old) :
    j.Writing w0 0 (w.store (chunkSlot j.slot k) 0) where
  base := inv.base
  transient := inv.transient
  number := (store_other w 0 (fine.ne_key (by omega)).symm).trans inv.number
  words _ h := absurd h (Nat.not_lt_zero _)
  wiped i hi hi' := by
    by_cases same : chunkSlot j.slot i = chunkSlot j.slot k
    · exact .inr (ite_eq_left same)
    · rw [store_other w 0 same]
      exact inv.wiped i hi hi'
  others s h h' h'' := (store_other w 0 (h'' k (by omega))).trans (inv.others s h h' h'')

/-- One turn of the second loop, or the word behind it. -/
theorem Writing.copy (fine : j.Fine) {n : Nat} (inv : j.Writing w0 n w) (h : n < chunks j.new) :
    j.Writing w0 (n + 1) (w.store (chunkSlot j.slot n) (loadWord j.new (32 * n) 32)) where
  base := inv.base
  transient := inv.transient
  number := (store_other w _ (fine.ne_key (by omega)).symm).trans inv.number
  words i hi := by
    have few := fine.few
    by_cases same : i = n
    · rw [same, store_same]
    · rw [store_other w _ fun h => same (chunk_inj (by omega) (by omega) h)]
      exact inv.words i (by omega)
  wiped i hi hi' := by
    have few := fine.few
    rw [store_other w _ fun h => by have := chunk_inj (by omega) (by omega) h; omega]
    exact inv.wiped i hi hi'
  others s h h' h'' := (store_other w _ (h'' n (by omega))).trans (inv.others s h h' h'')

/-- The last writes: the slot of the label, and the flag. -/
theorem Writing.finish (fine : j.Fine) (inv : j.Writing w0 (chunks j.new) w) :
    Configured w0 j.id j.ltv j.threshold j.bonus j.isolated j.old j.new
      ((w.store j.slot (stringWord j.new)).tstore GUARD_SLOT 0) where
  base := inv.base
  transient := by
    show (fun s => if s = GUARD_SLOT then _ else w.transient s) = fun s => if s = GUARD_SLOT then _ else w0.transient s
    rw [inv.transient]
  numbers := by
    refine (store_other w _ (label_slot_ne j.id).symm).trans (inv.number.trans ?_)
    unfold numbers World.storeField
    rw [store_same, store_same, store_same, store_same]
  text := {
    head := store_same w _ _
    body := fun i hi => by
      have few := fine.few
      exact (store_other w _ (chunk_ne_label (by omega))).trans (inv.words i hi) }
  wiped i hi hi' := by
    have few := fine.few
    have same : ((w.store j.slot (stringWord j.new)).tstore GUARD_SLOT 0).storage (chunkSlot j.slot i) =
      w.storage (chunkSlot j.slot i) := store_other w _ (chunk_ne_label (by omega))
    show _ ∨ _
    rw [same]
    exact inv.wiped i hi hi'
  others s h h' h'' := (store_other w _ h').trans (inv.others s h h' h'')

end Job

end AaveV3EthereumVerify.Proofs.Pool
