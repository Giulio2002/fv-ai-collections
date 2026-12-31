import EthLib.Base.Proofs.Address
import Weth9Verify.Spec.Weth9

/-!
# Symbolic words (`Weth9Verify.Proofs.Exec.Expr`)

A word that the code computes, as an expression over the message and over numbered unknowns.
An unknown stands for a value that the run finds out, such as a word that `SLOAD` reads.

`E.den` gives the word of an expression. The constructors `mkUn` and `mkBin` fold constants and
drop repeated masks, and their lemmas say that this keeps the word.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (Address U256 toAddressMasked)
open EthLib.Execution.Evm
open Weth9Verify.Evm
open Weth9Verify.Spec.Weth9

/-- The operations on one word that the code uses. -/
inductive UnOp where
  | iszero | not
  deriving DecidableEq, Repr

/-- The operations on two words that the code uses, with the top word of the stack first. -/
inductive BinOp where
  | add | mul | sub | div | exp | lt | gt | eq | and | or
  deriving DecidableEq, Repr

/-- The word that an operation gives. -/
def UnOp.run : UnOp → U256 → U256
  | .iszero => isZero
  | .not => bitwiseNot

/-- The word that an operation gives. -/
def BinOp.run : BinOp → U256 → U256 → U256
  | .add => EthLib.Execution.Evm.add
  | .mul => EthLib.Execution.Evm.mul
  | .sub => EthLib.Execution.Evm.sub
  | .div => EthLib.Execution.Evm.div
  | .exp => EthLib.Execution.Evm.exp
  | .lt => lessThan
  | .gt => greaterThan
  | .eq => equal
  | .and => bitwiseAnd
  | .or => bitwiseOr

/-- A symbolic word. -/
inductive E where
  /-- A constant. -/
  | lit (n : Nat)
  /-- An unknown, by its number. -/
  | var (i : Nat)
  | caller
  /-- `ADDRESS` -/
  | self
  | callvalue
  | cdsize
  /-- `CALLDATALOAD` at a constant offset. -/
  | cdload (offset : Nat)
  | un (op : UnOp) (a : E)
  | bin (op : BinOp) (a b : E)
  /-- `KECCAK256` of two words. -/
  | hash (a b : E)
  deriving DecidableEq, Repr

/-- What the expressions talk about: the message, and the values of the unknowns. -/
structure Env where
  /-- The message of the frame. -/
  msg : Msg
  /-- The value of each unknown. -/
  vars : Nat → U256

/-- The environment in which unknown `i` has the value `v`. -/
def Env.bind (ρ : Env) (i : Nat) (v : U256) : Env :=
  { ρ with vars := fun j => if j = i then v else ρ.vars j }

@[simp] theorem Env.bind_msg (ρ : Env) (i : Nat) (v : U256) : (ρ.bind i v).msg = ρ.msg := rfl

/-- The word of an expression. -/
def E.den (ρ : Env) : E → U256
  | .lit n => BitVec.ofNat 256 n
  | .var i => ρ.vars i
  | .caller => ρ.msg.caller.toU256
  | .self => ρ.msg.currentTarget.toU256
  | .callvalue => ρ.msg.value
  | .cdsize => BitVec.ofNat 256 ρ.msg.calldata.size
  | .cdload offset => loadWord ρ.msg.calldata (BitVec.ofNat 256 offset).toNat 32
  | .un op a => op.run (a.den ρ)
  | .bin op a b => op.run (a.den ρ) (b.den ρ)
  | .hash a b => keccak (wordBytes (a.den ρ) ++ wordBytes (b.den ρ))

/-! ## Scope -/

/-- Every unknown in the expression has a number below `n`. -/
def E.scoped (n : Nat) : E → Bool
  | .var i => Nat.blt i n
  | .un _ a => a.scoped n
  | .bin _ a b | .hash a b => a.scoped n && b.scoped n
  | _ => true

/-- A later unknown does not change the word of an expression. -/
theorem E.den_bind {ρ : Env} {n : Nat} {v : U256} : ∀ {e : E}, e.scoped n = true →
    e.den (ρ.bind n v) = e.den ρ
  | .lit _, _ | .caller, _ | .self, _ | .callvalue, _ | .cdsize, _ | .cdload _, _ => rfl
  | .var i, h => by
    have : i < n := by simpa [E.scoped] using h
    simp only [E.den, Env.bind]
    rw [ite_eq_right (by omega)]
  | .un op a, h => by
    simp only [E.den]
    rw [E.den_bind (e := a) h]
  | .bin op a b, h => by
    simp only [E.scoped, Bool.and_eq_true] at h
    simp only [E.den]
    rw [E.den_bind h.1, E.den_bind h.2]
  | .hash a b, h => by
    simp only [E.scoped, Bool.and_eq_true] at h
    simp only [E.den]
    rw [E.den_bind h.1, E.den_bind h.2]

/-- A new unknown has its value. -/
theorem E.den_bind_self (ρ : Env) (n : Nat) (v : U256) : (E.var n).den (ρ.bind n v) = v := by
  simp [E.den, Env.bind]

theorem map_den_bind {ρ : Env} {n : Nat} {v : U256} {es : List E}
    (h : es.all (E.scoped n) = true) : es.map (E.den (ρ.bind n v)) = es.map (E.den ρ) := by
  refine List.map_congr_left fun e he => E.den_bind ?_
  exact List.all_eq_true.mp h e he

/-! ## Simplification -/

/-- The mask of an address. -/
def MASK160 : Nat := 2 ^ 160 - 1

/-- The word of the expression is 0 or 1. -/
def E.isBool : E → Bool
  | .un .iszero _ => true
  | .bin .lt _ _ | .bin .gt _ _ | .bin .eq _ _ => true
  | _ => false

/-- An operation on one word, simplified. -/
def mkUn (op : UnOp) : E → E
  | .lit n => .lit (op.run (BitVec.ofNat 256 n)).toNat
  | .un op' a =>
    match op, op' with
    | .iszero, .iszero => if a.isBool then a else .un .iszero (.un .iszero a)
    | op, op' => .un op (.un op' a)
  | a => .un op a

/-- An operation on two words, simplified. -/
def mkBin (op : BinOp) (a b : E) : E :=
  match a, b with
  | .lit m, .lit n => .lit (op.run (BitVec.ofNat 256 m) (BitVec.ofNat 256 n)).toNat
  | a, .lit n => if op = .div && n == 1 then a else .bin op a (.lit n)
  | .lit m, .caller => if op = .and && m == MASK160 then .caller else .bin op (.lit m) .caller
  | .lit m, .self => if op = .and && m == MASK160 then .self else .bin op (.lit m) .self
  | .lit m, .bin op' (.lit m') x =>
    if op = .and && (op' = .and && m == m') then .bin op' (.lit m') x
    else .bin op (.lit m) (.bin op' (.lit m') x)
  | a, b => .bin op a b

theorem ofNat_toNat (w : U256) : BitVec.ofNat 256 w.toNat = w := by simp

theorem isBool_den {ρ : Env} : ∀ {e : E}, e.isBool = true → e.den ρ = 0 ∨ e.den ρ = 1
  | .un .iszero a, _ => by
    simp only [E.den, UnOp.run, isZero]; split <;> simp
  | .bin .lt a b, _ => by
    simp only [E.den, BinOp.run, lessThan]; split <;> simp
  | .bin .gt a b, _ => by
    simp only [E.den, BinOp.run, greaterThan]; split <;> simp
  | .bin .eq a b, _ => by
    simp only [E.den, BinOp.run, equal]; split <;> simp
  | .lit _, h | .var _, h | .caller, h | .self, h | .callvalue, h | .cdsize, h | .cdload _, h
  | .hash _ _, h | .un .not _, h | .bin .add _ _, h | .bin .mul _ _, h | .bin .sub _ _, h
  | .bin .div _ _, h | .bin .exp _ _, h | .bin .and _ _, h | .bin .or _ _, h => by
    simp [E.isBool] at h

/-- Simplification keeps the word. -/
theorem den_mkUn (ρ : Env) (op : UnOp) (a : E) : (mkUn op a).den ρ = op.run (a.den ρ) := by
  unfold mkUn
  split
  · simp only [E.den, ofNat_toNat]
  · split
    · split
      · rename_i a hb
        have h := isBool_den (ρ := ρ) hb
        simp only [E.den, UnOp.run]
        rcases h with h | h <;> rw [h] <;> decide
      · rfl
    · rfl
  · rfl

theorem and_mask160 {w : U256} (h : w.toNat < 2 ^ 160) :
    bitwiseAnd (BitVec.ofNat 256 MASK160) w = w := by
  apply BitVec.eq_of_toNat_eq
  simp only [bitwiseAnd, MASK160, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.and_comm, show (2 ^ 160 - 1) % 2 ^ 256 = 2 ^ 160 - 1 from by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

/-- The mask of a word is the word of its address. -/
theorem and_mask160_eq (w : U256) :
    bitwiseAnd (BitVec.ofNat 256 MASK160) w = (toAddressMasked w).toU256 := by
  apply BitVec.eq_of_toNat_eq
  rw [EthLib.Base.toNat_toU256_toAddressMasked]
  simp only [bitwiseAnd, MASK160, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.and_comm, show (2 ^ 160 - 1) % 2 ^ 256 = 2 ^ 160 - 1 from by decide,
    Nat.and_two_pow_sub_one_eq_mod]

theorem div_one (w : U256) : EthLib.Execution.Evm.div w (BitVec.ofNat 256 1) = w := by
  unfold EthLib.Execution.Evm.div
  rw [ite_eq_right (by decide)]
  simp

theorem and_and_self (m w : U256) : bitwiseAnd m (bitwiseAnd m w) = bitwiseAnd m w := by
  simp only [bitwiseAnd, ← BitVec.and_assoc, BitVec.and_self]

/-- Simplification keeps the word. -/
theorem den_mkBin (ρ : Env) (op : BinOp) (a b : E) :
    (mkBin op a b).den ρ = op.run (a.den ρ) (b.den ρ) := by
  unfold mkBin
  split
  · simp only [E.den, ofNat_toNat]
  · split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [E.den, BinOp.run, div_one]
    · rfl
  · split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [E.den, BinOp.run]
      exact (and_mask160 (EthLib.Base.Address.toNat_toU256_lt _)).symm
    · rfl
  · split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [E.den, BinOp.run]
      exact (and_mask160 (EthLib.Base.Address.toNat_toU256_lt _)).symm
    · rfl
  · split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [E.den, BinOp.run]
      exact (and_and_self _ _).symm
    · rfl
  · rfl

/-! ## Branch conditions -/

/-- The expression without its outer `ISZERO`s, and whether their number is even.

The first word is not zero exactly when the second one, or its negation, holds. -/
def strip : E → Bool → E × Bool
  | .un .iszero a, b => strip a (!b)
  | e, b => (e, b)

theorem isZero_eq_zero (w : U256) : isZero w = 0 ↔ w ≠ 0 := by
  unfold isZero
  split
  · rename_i h; simp [h]
  · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩

/-- An expression is not zero with the parity `b` exactly when its core is with the new parity. -/
theorem den_strip (ρ : Env) : ∀ (e : E) (b : Bool),
    ((strip e b).1.den ρ = 0 ↔ (strip e b).2 = false) ↔ (e.den ρ = 0 ↔ b = false)
  | .un .iszero a, b => by
    rw [strip, den_strip ρ a (!b)]
    have h : E.den ρ (.un .iszero a) = 0 ↔ a.den ρ ≠ 0 := isZero_eq_zero _
    rw [h]
    cases b <;> by_cases h0 : a.den ρ = 0 <;> simp [h0]
  | .lit _, _ | .var _, _ | .caller, _ | .self, _ | .callvalue, _ | .cdsize, _ | .cdload _, _
  | .un .not _, _ | .bin _ _ _, _ | .hash _ _, _ => Iff.rfl

end Weth9Verify.Proofs.Exec
