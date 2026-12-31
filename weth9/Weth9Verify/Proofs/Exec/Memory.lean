import EthLib.Execution.Proofs.Evm.Logic.Known
import Weth9Verify.Evm.Contract

/-!
# Memory as a list of words (`Weth9Verify.Proofs.Exec.Memory`)

WETH9 only touches memory in whole words at offsets that are multiples of 32. So its memory is a
list of words, and each access is an operation on that list.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (U256)
open EthLib.Execution.Evm

/-- The bytes of a list of words. -/
def bytesOf : List U256 → ByteArray
  | [] => .empty
  | w :: ws => wordBytes w ++ bytesOf ws

theorem size_bytesOf : ∀ ws : List U256, (bytesOf ws).size = 32 * ws.length
  | [] => rfl
  | w :: ws => by
    rw [bytesOf, ByteArray.size_append, size_wordBytes, size_bytesOf ws, List.length_cons]
    omega

theorem bytesOf_append : ∀ a b : List U256, bytesOf (a ++ b) = bytesOf a ++ bytesOf b
  | [], b => by simp [bytesOf]
  | w :: a, b => by
    rw [List.cons_append, bytesOf, bytesOf_append a b, bytesOf, ByteArray.append_assoc]

theorem bytesOf_singleton (w : U256) : bytesOf [w] = wordBytes w := by simp [bytesOf]

theorem wordBytes_zero : wordBytes 0 = ByteArray.mk (Array.replicate 32 0) := by
  decide +kernel

theorem bytesOf_replicate_zero : ∀ k : Nat,
    bytesOf (List.replicate k 0) = ByteArray.mk (Array.replicate (32 * k) 0)
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, bytesOf, bytesOf_replicate_zero k, wordBytes_zero]
    apply ByteArray.ext
    simp only [ByteArray.data_append, Array.replicate_append_replicate]
    congr 1
    omega

/-- Growth by whole words appends zero words. -/
theorem memoryExtend_bytesOf (ws : List U256) (k : Nat) :
    memoryExtend (bytesOf ws) (32 * k) = bytesOf (ws ++ List.replicate k 0) := by
  rw [memoryExtend_eq, bytesOf_append, bytesOf_replicate_zero]

/-- The bytes between two prefixes of a list of words. -/
theorem extract_bytesOf {a b c : List U256} :
    (bytesOf (a ++ b ++ c)).extract (32 * a.length) (32 * a.length + 32 * b.length) = bytesOf b := by
  rw [List.append_assoc, bytesOf_append, bytesOf_append, ← size_bytesOf a, ← size_bytesOf b]
  have skip := ByteArray.extract_append_size_add' (i := 0) (j := (bytesOf b).size)
    (a := bytesOf a) (b := bytesOf b ++ bytesOf c) rfl
  rw [Nat.add_zero] at skip
  rw [skip, ByteArray.extract_append_eq_left rfl]

/-- A read of whole words gives those words. -/
theorem memoryReadBytes_bytesOf {ws : List U256} {i n : Nat} (h : i + n ≤ ws.length) :
    memoryReadBytes (bytesOf ws) (32 * i) (32 * n) = bytesOf ((ws.drop i).take n) := by
  unfold memoryReadBytes
  split
  · rename_i h0
    obtain rfl : n = 0 := by omega
    simp [bytesOf]
  · have split3 : ws = ws.take i ++ (ws.drop i).take n ++ (ws.drop i).drop n := by
      rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
    have e := extract_bytesOf (a := ws.take i) (b := (ws.drop i).take n) (c := (ws.drop i).drop n)
    rw [← split3, List.length_take, List.length_take, List.length_drop,
      Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)] at e
    exact e

/-- A write of one word replaces that word. -/
theorem memoryWrite_bytesOf {ws : List U256} {i : Nat} (v : U256) (h : i < ws.length) :
    memoryWrite (bytesOf ws) (32 * i) (wordBytes v) = bytesOf (ws.set i v) := by
  rw [memoryWrite_eq, ite_eq_right (by rw [size_wordBytes]; decide), size_wordBytes]
  rw [List.set_eq_take_append_cons_drop, ite_eq_left h, bytesOf_append, bytesOf]
  have h1 : (bytesOf ws).extract 0 (32 * i) = bytesOf (ws.take i) := by
    have e := extract_bytesOf (a := []) (b := ws.take i) (c := ws.drop i)
    simp only [List.nil_append, List.take_append_drop, List.length_nil, Nat.mul_zero, Nat.zero_add,
      List.length_take, Nat.min_eq_left (Nat.le_of_lt h)] at e
    exact e
  have h2 : (bytesOf ws).extract (32 * i + 32) (bytesOf ws).size = bytesOf (ws.drop (i + 1)) := by
    have e := extract_bytesOf (a := ws.take (i + 1)) (b := ws.drop (i + 1)) (c := [])
    simp only [List.append_nil, List.take_append_drop, List.length_take, List.length_drop,
      Nat.min_eq_left (Nat.succ_le_of_lt h)] at e
    rw [size_bytesOf, ← e]
    congr 1
    omega
  rw [h1, h2, ByteArray.append_assoc]

/-- A read of one word gives it. -/
theorem loadWord_bytesOf {ws : List U256} {i : Nat} (h : i < ws.length) :
    loadWord (memoryReadBytes (bytesOf ws) (32 * i) 32) 0 32 = ws[i] := by
  have e := memoryReadBytes_bytesOf (ws := ws) (i := i) (n := 1) (by omega)
  rw [Nat.mul_one] at e
  rw [e, List.drop_eq_getElem_cons h]
  simp only [List.take_succ_cons, List.take_zero, bytesOf_singleton]
  exact Logic.loadWord_wordBytes _

/-! ## Growth -/

/-- The number of words after an access to `n` words from word `i`. No access to 0 words grows. -/
def grownTo (len i n : Nat) : Nat := if n = 0 then len else max len (i + n)

/-- The price of that growth. -/
def growCost (len i n : Nat) : Nat :=
  memoryGasCost (32 * grownTo len i n) - memoryGasCost (32 * len)

theorem ceil32_mul (n : Nat) : ceil32 (32 * n) = 32 * n :=
  ceil32_of_mod (Nat.mul_mod_right 32 n)

/-- The growth of a memory of whole words, for a range of whole words. -/
theorem extendMemory_words {len i n : Nat} (hi : 32 * i < 2 ^ 256) (hn : 32 * n < 2 ^ 256) :
    extendMemory (32 * len) [(BitVec.ofNat 256 (32 * i), BitVec.ofNat 256 (32 * n))] =
      { cost := growCost len i n, expandBy := 32 * (grownTo len i n - len) } := by
  unfold extendMemory growCost grownTo
  have hn' : (BitVec.ofNat 256 (32 * n)).toNat = 32 * n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have hi' : (BitVec.ofNat 256 (32 * i)).toNat = 32 * i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
  by_cases h0 : n = 0
  · subst h0
    simp [extendMemory]
  · have hne : BitVec.ofNat 256 (32 * n) ≠ 0 := by
      intro h
      have := congrArg BitVec.toNat h
      rw [hn'] at this
      simp at this
      omega
    simp only [hne, h0, ite_false, hn', hi']
    rw [← Nat.mul_add, ceil32_mul, ceil32_mul]
    split
    · rename_i h
      have hm : max len (i + n) = len := by omega
      simp [extendMemory, hm]
    · rename_i h
      have hm : max len (i + n) = i + n := by omega
      simp only [extendMemory, hm, Nat.add_zero]
      congr 1
      omega

/-- The words of memory after that growth. -/
def grow {α : Type} (zero : α) (ws : List α) (i n : Nat) : List α :=
  ws ++ List.replicate (grownTo ws.length i n - ws.length) zero

theorem length_grow {α : Type} (zero : α) (ws : List α) (i n : Nat) :
    (grow zero ws i n).length = grownTo ws.length i n := by
  unfold grow grownTo
  rw [List.length_append, List.length_replicate]
  split <;> omega

theorem le_length_grow {α : Type} (zero : α) (ws : List α) {i n : Nat} (hn : n ≠ 0) :
    i + n ≤ (grow zero ws i n).length := by
  rw [length_grow, grownTo, ite_eq_right hn]
  omega

theorem map_grow {α β : Type} (f : α → β) (zero : α) (ws : List α) (i n : Nat) :
    (grow zero ws i n).map f = grow (f zero) (ws.map f) i n := by
  unfold grow
  rw [List.map_append, List.map_replicate, List.length_map]

end Weth9Verify.Proofs.Exec
