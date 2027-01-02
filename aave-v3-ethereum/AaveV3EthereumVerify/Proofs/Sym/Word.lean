import AaveV3EthereumVerify.Spec.Run

/-!
# Symbolic words (`AaveV3EthereumVerify.Proofs.Sym.Word`)

`W` is a 256-bit word as an expression over the message, the variables of a run and its return data.
`W.eval` gives its value.

The functions that build words (`W.un'`, `W.bin'`) compute with numbers and keep a sum in the form
`number + rest`, so two equal offsets in memory look the same. Each one has a theorem that it keeps the value.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address toAddressMasked)
open EthLib.Execution.Evm
open AaveV3EthereumVerify.Spec

/-- The words of the environment that no step changes. -/
inductive Env0 where
  | address | caller | callvalue | calldatasize | timestamp
  deriving DecidableEq, Repr

/-- The functions of one word. -/
inductive Un where
  | iszero | not
  deriving DecidableEq, Repr

/-- The functions of two words, in the order in which the opcode pops them. -/
inductive Bin where
  | add | mul | sub | div | mod | exp | lt | gt | slt | sgt | eq | and | or | xor | byte | shl | shr | sar
  deriving DecidableEq, Repr

/-- A word, as an expression. -/
inductive W where
  /-- A number, modulo `2 ^ 256`. -/
  | lit (n : Nat)
  /-- A word that the run reads from its state, or the flag of a call. -/
  | var (i : Nat)
  | env (x : Env0)
  | un (f : Un) (a : W)
  | bin (f : Bin) (a b : W)
  /-- The word of the calldata at an offset. -/
  | cdload (offset : W)
  /-- The size of return data number `k`. -/
  | rsize (k : Nat)
  /-- The word of return data number `k` at an offset. -/
  | rload (k : Nat) (offset : W)
  /-- The hash of one word. -/
  | hash1 (a : W)
  /-- The hash of two words. -/
  | hash2 (a b : W)
  deriving DecidableEq, Repr

/-- The values of the variables, and the return data of each call. -/
structure Env where
  w : Nat → U256
  b : Nat → ByteArray

def Env0.eval (M : Msg) : Env0 → U256
  | .address => M.currentTarget.toU256
  | .caller => M.caller.toU256
  | .callvalue => M.value
  | .calldatasize => BitVec.ofNat 256 M.calldata.size
  | .timestamp => M.blockEnv.timestamp

def Un.fn : Un → U256 → U256
  | .iszero => EthLib.Execution.Evm.isZero
  | .not => EthLib.Execution.Evm.bitwiseNot

def Bin.fn : Bin → U256 → U256 → U256
  | .add => EthLib.Execution.Evm.add
  | .mul => EthLib.Execution.Evm.mul
  | .sub => EthLib.Execution.Evm.sub
  | .div => EthLib.Execution.Evm.div
  | .mod => EthLib.Execution.Evm.mod
  | .exp => EthLib.Execution.Evm.exp
  | .lt => EthLib.Execution.Evm.lessThan
  | .gt => EthLib.Execution.Evm.greaterThan
  | .slt => EthLib.Execution.Evm.signedLessThan
  | .sgt => EthLib.Execution.Evm.signedGreaterThan
  | .eq => EthLib.Execution.Evm.equal
  | .and => EthLib.Execution.Evm.bitwiseAnd
  | .or => EthLib.Execution.Evm.bitwiseOr
  | .xor => EthLib.Execution.Evm.bitwiseXor
  | .byte => EthLib.Execution.Evm.getByte
  | .shl => EthLib.Execution.Evm.bitwiseShl
  | .shr => EthLib.Execution.Evm.bitwiseShr
  | .sar => EthLib.Execution.Evm.bitwiseSar

/-- The value of a word. -/
def W.eval (M : Msg) (e : Env) : W → U256
  | .lit n => BitVec.ofNat 256 n
  | .var i => e.w i
  | .env x => x.eval M
  | .un f a => f.fn (a.eval M e)
  | .bin f a b => f.fn (a.eval M e) (b.eval M e)
  | .cdload a => loadWord M.calldata (a.eval M e).toNat 32
  | .rsize k => BitVec.ofNat 256 (e.b k).size
  | .rload k a => loadWord (e.b k) (a.eval M e).toNat 32
  | .hash1 a => keccak (wordBytes (a.eval M e))
  | .hash2 a b => keccak (wordBytes (a.eval M e) ++ wordBytes (b.eval M e))

/-- Whether two words are the same expression. The kernel computes it faster than `decide`. -/
def W.same : W → W → Bool
  | .lit a, .lit b => Nat.beq a b
  | .var a, .var b => Nat.beq a b
  | .env a, .env b => decide (a = b)
  | .un f a, .un g b => decide (f = g) && a.same b
  | .bin f a b, .bin g c d => decide (f = g) && (a.same c && b.same d)
  | .cdload a, .cdload b => a.same b
  | .rsize a, .rsize b => Nat.beq a b
  | .rload k a, .rload l b => Nat.beq k l && a.same b
  | .hash1 a, .hash1 b => a.same b
  | .hash2 a b, .hash2 c d => a.same c && b.same d
  | _, _ => false

theorem W.eq_of_same : ∀ {a b : W}, a.same b = true → a = b := by
  intro a
  induction a with
  | lit n => intro b h; cases b <;> simp_all [W.same]
  | var n => intro b h; cases b <;> simp_all [W.same]
  | env n => intro b h; cases b <;> simp_all [W.same]
  | un f a ih => intro b h; cases b <;> simp_all [W.same]; exact ih h.2
  | bin f a b iha ihb =>
    intro c h; cases c <;> simp_all [W.same]; exact ⟨iha h.2.1, ihb h.2.2⟩
  | cdload a ih => intro b h; cases b <;> simp_all [W.same]; exact ih h
  | rsize n => intro b h; cases b <;> simp_all [W.same]
  | rload k a ih => intro b h; cases b <;> simp_all [W.same]; exact ih h.2
  | hash1 a ih => intro b h; cases b <;> simp_all [W.same]; exact ih h
  | hash2 a b iha ihb =>
    intro c h; cases c <;> simp_all [W.same]; exact ⟨iha h.1, ihb h.2⟩

/-! ## Numbers -/

/-- The words have `2 ^ 256` values. -/
abbrev P : Nat := 2 ^ 256

/-- A number that has the value `k + x`. -/
def W.addK (k : Nat) (x : W) : W :=
  bif Nat.beq k 0 then x else
    match x with
    | .lit n => .lit ((k + n) % P)
    | .bin .add (.lit n) y =>
      bif Nat.beq ((k + n) % P) 0 then y else .bin .add (.lit ((k + n) % P)) y
    | x => .bin .add (.lit k) x

theorem ofNat_mod_P (n : Nat) : BitVec.ofNat 256 (n % P) = BitVec.ofNat 256 n := by
  apply BitVec.eq_of_toNat_eq
  simp [P]

theorem ofNat_add (a b : Nat) :
    BitVec.ofNat 256 (a + b) = BitVec.ofNat 256 a + BitVec.ofNat 256 b := by
  apply BitVec.eq_of_toNat_eq
  simp

variable {M : Msg} {e : Env}

@[simp] theorem W.eval_lit (n : Nat) : (W.lit n).eval M e = BitVec.ofNat 256 n := rfl
@[simp] theorem W.eval_un (f : Un) (a : W) : (W.un f a).eval M e = f.fn (a.eval M e) := rfl
@[simp] theorem W.eval_bin (f : Bin) (a b : W) :
    (W.bin f a b).eval M e = f.fn (a.eval M e) (b.eval M e) := rfl

theorem W.eval_addK (k : Nat) (x : W) :
    (W.addK k x).eval M e = BitVec.ofNat 256 k + x.eval M e := by
  unfold W.addK
  cases hk : Nat.beq k 0 with
  | true => simp only [Bool.cond_true]; rw [Nat.eq_of_beq_eq_true hk]; simp
  | false =>
    simp only [Bool.cond_false]
    split
    · simp only [W.eval_lit, ofNat_mod_P, ofNat_add]
    · rename_i n y
      cases hn : Nat.beq ((k + n) % P) 0 with
      | true =>
        have h0 : BitVec.ofNat 256 ((k + n) % P) = 0 := by rw [Nat.eq_of_beq_eq_true hn]; rfl
        rw [ofNat_mod_P, ofNat_add] at h0
        simp only [Bool.cond_true, W.eval_bin, Bin.fn, EthLib.Execution.Evm.add, W.eval_lit]
        rw [← BitVec.add_assoc, h0]
        simp
      | false =>
        simp only [Bool.cond_false, W.eval_bin, Bin.fn, EthLib.Execution.Evm.add, W.eval_lit, ofNat_mod_P, ofNat_add]
        rw [BitVec.add_assoc]
    · rfl

/-- The sum of two words. Numbers go to the front. -/
def W.add' (a b : W) : W :=
  match a, b with
  | .lit n, b => W.addK n b
  | a, .lit n => W.addK n a
  | .bin .add (.lit n) x, .bin .add (.lit m) y => W.addK ((n + m) % P) (.bin .add x y)
  | .bin .add (.lit n) x, b => W.addK n (.bin .add x b)
  | a, .bin .add (.lit m) y => W.addK m (.bin .add a y)
  | a, b => .bin .add a b

theorem W.eval_add' (a b : W) : (W.add' a b).eval M e = a.eval M e + b.eval M e := by
  unfold W.add'
  split
  · rw [W.eval_addK]; rfl
  · rw [W.eval_addK, BitVec.add_comm]; rfl
  · rw [W.eval_addK]
    simp only [W.eval_bin, Bin.fn, EthLib.Execution.Evm.add, W.eval_lit, ofNat_mod_P, ofNat_add]
    ac_rfl
  · rw [W.eval_addK]
    simp only [W.eval_bin, Bin.fn, EthLib.Execution.Evm.add, W.eval_lit]
    ac_rfl
  · rw [W.eval_addK]
    simp only [W.eval_bin, Bin.fn, EthLib.Execution.Evm.add, W.eval_lit]
    ac_rfl
  · rfl

/-- What is left of the sum `a` without its part `x`. -/
def W.minus (a x : W) : Option W :=
  bif a.same x then some (.lit 0) else
    match a with
    | .bin .add p q =>
      bif p.same x then some q else bif q.same x then some p else
        match W.minus p x with
        | some p' => some (W.add' p' q)
        | none => match W.minus q x with
          | some q' => some (W.add' p q')
          | none => none
    | _ => none

theorem W.eval_minus {a x r : W} (h : W.minus a x = some r) :
    a.eval M e = r.eval M e + x.eval M e := by
  induction a generalizing r with
  | bin f p q ihp ihq =>
    unfold W.minus at h
    cases hs : (W.bin f p q).same x with
    | true =>
      rw [hs] at h
      cases h
      rw [W.eq_of_same hs]
      simp
    | false =>
      rw [hs] at h
      simp only [Bool.cond_false] at h
      split at h
      · rename_i heq
        cases heq
        cases h1 : p.same x with
        | true =>
          rw [h1] at h
          cases h
          rw [← W.eq_of_same h1]
          simp only [W.eval_bin, Bin.fn, EthLib.Execution.Evm.add, BitVec.add_comm]
        | false =>
          rw [h1] at h
          cases h2 : q.same x with
          | true =>
            rw [h2] at h
            cases h
            rw [← W.eq_of_same h2]
            rfl
          | false =>
            rw [h2] at h
            simp only [Bool.cond_false] at h
            split at h
            · rename_i p' hp'
              cases h
              rw [W.eval_add']
              simp only [W.eval_bin, Bin.fn, add]
              rw [ihp hp']
              ac_rfl
            · split at h
              · rename_i q' hq'
                cases h
                rw [W.eval_add']
                simp only [W.eval_bin, Bin.fn, add]
                rw [ihq hq']
                ac_rfl
              · cases h
      · cases h
  | lit | var | env | un | cdload | rsize | rload | hash1 | hash2 =>
    unfold W.minus at h
    cases hs : W.same _ x with
    | true =>
      rw [hs] at h
      cases h
      rw [W.eq_of_same hs]
      simp
    | false => rw [hs] at h; cases h

/-- What is left of the sum `a` without the parts of the sum `x`, one after the other. -/
def W.less (a x : W) : Option W :=
  match W.minus a x with
  | some r => some r
  | none => match x with
    | .bin .add y z => match W.less a y with
      | some r => W.less r z
      | none => none
    | _ => none

theorem W.eval_less {x : W} : ∀ {a r : W}, W.less a x = some r → a.eval M e = r.eval M e + x.eval M e := by
  induction x with
  | bin f y z ihy ihz =>
    intro a r h
    unfold W.less at h
    split at h
    · rename_i hr
      cases h
      exact W.eval_minus hr
    · cases f with
      | add =>
        cases hy : W.less a y with
        | none => simp [hy] at h
        | some r' =>
          simp only [hy] at h
          rw [ihy hy, ihz h]
          show _ = r.eval M e + (y.eval M e + z.eval M e)
          ac_rfl
      | _ => cases h
  | _ =>
    intro a r h
    unfold W.less at h
    split at h
    · rename_i hr
      cases h
      exact W.eval_minus hr
    · cases h

/-- The difference of two words. Parts that are in both sums go away. -/
def W.sub' (a b : W) : W :=
  match b with
  | .lit m => W.addK ((P - m % P) % P) a
  | .bin .add (.lit m) y =>
    match W.less a y with
    | some r => W.addK ((P - m % P) % P) r
    | none => .bin .sub a b
  | b =>
    match W.less a b with
    | some r => r
    | none => .bin .sub a b

theorem ofNat_neg (m : Nat) : BitVec.ofNat 256 ((P - m % P) % P) = - BitVec.ofNat 256 m := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_neg, P]
  omega

theorem W.eval_sub' (a b : W) : (W.sub' a b).eval M e = a.eval M e - b.eval M e := by
  unfold W.sub'
  split
  · rw [W.eval_addK, ofNat_neg, BitVec.sub_eq_add_neg, BitVec.add_comm]
    rfl
  · split
    · rename_i r hr
      rw [W.eval_addK, ofNat_neg, W.eval_less hr]
      simp only [W.eval_bin, Bin.fn, EthLib.Execution.Evm.add, W.eval_lit]
      generalize BitVec.ofNat 256 _ = u
      generalize W.eval M e r = v
      generalize W.eval M e _ = w
      rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc, BitVec.sub_eq_add_neg,
        BitVec.add_comm (-u) (-w), ← BitVec.add_assoc w, BitVec.add_right_neg, BitVec.zero_add,
        BitVec.add_comm]
    · rfl
  · split
    · rename_i r hr
      rw [W.eval_less hr, BitVec.add_sub_cancel]
    · rfl

/-- A function of two numbers, computed. -/
def Bin.num (f : Bin) (a b : Nat) : Nat := (f.fn (BitVec.ofNat 256 a) (BitVec.ofNat 256 b)).toNat

/-- A function of two words, in the form that the other functions expect. -/
def W.bin' (f : Bin) (a b : W) : W :=
  match f with
  | .add => W.add' a b
  | .sub => W.sub' a b
  | .exp => .bin .exp a b
  | f => match a, b with
    | .lit n, .lit m => .lit (f.num n m)
    | a, b => .bin f a b

theorem W.eval_bin' (f : Bin) (a b : W) :
    (W.bin' f a b).eval M e = f.fn (a.eval M e) (b.eval M e) := by
  unfold W.bin'
  split
  · exact W.eval_add' a b
  · exact W.eval_sub' a b
  · rfl
  · split
    · simp [Bin.num]
    · rfl

/-- A function of one word, computed on numbers. -/
def W.un' (f : Un) (a : W) : W :=
  match a with
  | .lit n => .lit (f.fn (BitVec.ofNat 256 n)).toNat
  | a => .un f a

theorem W.eval_un' (f : Un) (a : W) : (W.un' f a).eval M e = f.fn (a.eval M e) := by
  unfold W.un'
  split
  · simp
  · rfl

end AaveV3EthereumVerify.Proofs.Sym
