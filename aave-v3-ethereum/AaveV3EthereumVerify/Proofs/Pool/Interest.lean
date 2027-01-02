import AaveV3EthereumVerify.Proofs.Pool.ReserveData
import AaveV3EthereumVerify.Proofs.Pool.Managers

/-!
# F-24 and F-25: the normalised income and debt (`AaveV3EthereumVerify.Proofs.Pool.Interest`)

The trees hold the interest formulas as terms of machine arithmetic, with the overflow checks of the code. Here each
term is read as a natural number.
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Base (U256 Address toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.AavePoolEthImpl
open AaveV3EthereumVerify.Proofs.Sym
open AaveV3EthereumVerify.Code.AavePoolEthImpl

variable {K : SFrame → Cfg → Prop} {static : Prop} {M : Msg} {state : TransactionState} {substate : Substate}
  {whole : Script} {e : Env} {c : Cfg} {F : Facts} {label : ByteArray} {w : World}

/-! ## Terms as numbers -/

variable {a b : W} {x y : Nat}

theorem num_lit {n : Nat} (h : n < 2 ^ 256 := by decide) : ((W.lit n).eval M e).toNat = n := ofNat_toNat h

theorem num_add (ha : (a.eval M e).toNat = x) (hb : (b.eval M e).toNat = y) (h : x + y < 2 ^ 256) :
    ((W.bin .add a b).eval M e).toNat = x + y := by
  show (a.eval M e + b.eval M e).toNat = _
  rw [BitVec.toNat_add, ha, hb, Nat.mod_eq_of_lt h]

theorem num_mul (ha : (a.eval M e).toNat = x) (hb : (b.eval M e).toNat = y) (h : x * y < 2 ^ 256) :
    ((W.bin .mul a b).eval M e).toNat = x * y := by
  show (a.eval M e * b.eval M e).toNat = _
  rw [BitVec.toNat_mul, ha, hb, Nat.mod_eq_of_lt h]

theorem num_sub (ha : (a.eval M e).toNat = x) (hb : (b.eval M e).toNat = y) (h : y ≤ x) :
    ((W.bin .sub a b).eval M e).toNat = x - y := by
  show (a.eval M e - b.eval M e).toNat = _
  have := (a.eval M e).isLt
  rw [BitVec.toNat_sub, ha, hb]
  omega

/-- Division by 0 is 0 in both worlds. -/
theorem num_div (ha : (a.eval M e).toNat = x) (hb : (b.eval M e).toNat = y) :
    ((W.bin .div a b).eval M e).toNat = x / y := by
  show (EthLib.Execution.Evm.div (a.eval M e) (b.eval M e)).toNat = _
  unfold EthLib.Execution.Evm.div
  split
  · rename_i h
    have : y = 0 := by rw [← hb, h]; rfl
    rw [this, Nat.div_zero]
    rfl
  · rw [ofNat_toNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (a.eval M e).isLt), ha, hb]

/-! ## `rayMul` -/

/-- The product of two rays as the code computes it. -/
abbrev rayW (a b : W) : W :=
  .bin .div (plus 0x19d971e4fe8401e74000000 (.bin .mul a b)) (.lit 0x33b2e3c9fd0803ce8000000)

/-- The overflow check before it. -/
abbrev rayFits (a b : W) : W := .bin .or (.un .iszero (.bin .gt a (.bin .div
  (.lit 0xfffffffffffffffffffffffffffffffffffffffffe6268e1b017bfe18bffffff) b))) (.un .iszero b)

theorem or_ne_zero {p q : U256} : p ||| q ≠ 0 ↔ p ≠ 0 ∨ q ≠ 0 := by
  constructor
  · intro h
    by_cases hp : p = 0
    · exact .inr fun hq => h (by rw [hp, hq]; decide)
    · exact .inl hp
  · rintro (h | h) h'
    · exact h (BitVec.or_eq_zero_iff.mp h').1
    · exact h (BitVec.or_eq_zero_iff.mp h').2

theorem ray_fits (ha : (a.eval M e).toNat = x) (hb : (b.eval M e).toNat = y) :
    (rayFits a b).eval M e ≠ 0 ↔ x * y + RAY / 2 < 2 ^ 256 := by
  have hd := num_div (M := M) (e := e) (a := .lit 0xfffffffffffffffffffffffffffffffffffffffffe6268e1b017bfe18bffffff)
    num_lit hb
  have gt : (W.bin .gt a (.bin .div (.lit 0xfffffffffffffffffffffffffffffffffffffffffe6268e1b017bfe18bffffff) b)).eval
      M e ≠ 0 ↔ 0xfffffffffffffffffffffffffffffffffffffffffe6268e1b017bfe18bffffff / y < x := by
    rw [← W.true_iff, ← ha, ← hd]
    exact Iff.rfl
  have zero : b.eval M e = 0 ↔ y = 0 := by
    rw [← hb]
    exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  have le : (W.bin .gt a (.bin .div (.lit 0xfffffffffffffffffffffffffffffffffffffffffe6268e1b017bfe18bffffff) b)).eval
      M e = 0 ↔ x ≤ 0xfffffffffffffffffffffffffffffffffffffffffe6268e1b017bfe18bffffff / y := by
    rw [← Nat.not_lt, ← gt, ne_eq, Classical.not_not]
  refine or_ne_zero.trans ?_
  show isZero _ ≠ 0 ∨ isZero _ ≠ 0 ↔ _
  rw [isZero_ne_zero, isZero_ne_zero, zero, le]
  have half : RAY / 2 = 0x19d971e4fe8401e74000000 := by decide
  rw [half]
  by_cases h : y = 0
  · subst h
    rw [Nat.mul_zero]
    exact ⟨fun _ => by decide, fun _ => .inr rfl⟩
  · rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h)]
    generalize x * y = z
    constructor
    · rintro (h' | h')
      · omega
      · exact absurd h' h
    · intro h'
      left
      omega

theorem ray_value (ha : (a.eval M e).toNat = x) (hb : (b.eval M e).toNat = y) (h : x * y + RAY / 2 < 2 ^ 256) :
    ((rayW a b).eval M e).toNat = (x * y + RAY / 2) / RAY := by
  have half : RAY / 2 = 0x19d971e4fe8401e74000000 := by decide
  have ray : RAY = 0x33b2e3c9fd0803ce8000000 := by decide
  rw [half] at h ⊢
  rw [ray, Nat.add_comm]
  exact num_div (num_add num_lit (num_mul ha hb (by omega)) (by omega)) num_lit

theorem rayMul_some (h : x * y + RAY / 2 < 2 ^ 256) : rayMul x y = some ((x * y + RAY / 2) / RAY) := by
  unfold rayMul
  exact ite_eq_left h

theorem rayMul_none (h : ¬x * y + RAY / 2 < 2 ^ 256) : rayMul x y = none := by
  unfold rayMul
  exact ite_eq_right h

/-- One step of a formula: the check, and then what the product is good for. -/
theorem does_rayMul {next : Tree} {s : Script} (ha : (a.eval M e).toNat = x) (hb : (b.eval M e).toNat = y)
    (none : rayMul x y = none → s = .revert none)
    (go : ∀ r, rayMul x y = some r → ((rayW a b).eval M e).toNat = r → Does K static M state substate whole e next c s) :
    Does K static M state substate whole e (need (rayFits a b) next) c s := by
  refine .branch (fun fits => ?_) fun no => ?_
  · have h := (ray_fits ha hb).mp fits
    exact go _ (rayMul_some h) (ray_value ha hb h)
  · rw [none (rayMul_none fun h => (ray_fits ha hb).mpr h no)]
    exact .refuses

theorem rayMul_lt {r : Nat} (h : rayMul x y = some r) : r < 2 ^ 167 := by
  by_cases fits : x * y + RAY / 2 < 2 ^ 256
  · rw [rayMul_some fits] at h
    rw [← Option.some.inj h]
    refine Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le fits ?_)
    decide
  · rw [rayMul_none fits] at h
    cases h

/-! ## The terms of the two functions -/

/-- The time of the block. -/
abbrev now : W := .env .timestamp

/-- The time of the last update. -/
abbrev lastW : W := low 0xffffffffff (.bin .div (.var 0) (.lit 0x100000000000000000000000000000000))

/-- The seconds since then. -/
abbrev passed : W := .bin .sub now (low' lastW 0xffffffffff)

abbrev indexW : W := low' (.var 1) 0xffffffffffffffffffffffffffffffff

abbrev rateW : W :=
  low' (.bin .div (.var 1) (.lit 0x100000000000000000000000000000000)) 0xffffffffffffffffffffffffffffffff

theorem field_lt (x : U256) (b n : Nat) (hn : 8 * n ≤ 256 := by decide) : (field x b n).toNat < 2 ^ (8 * n) := by
  unfold field byteMask
  have pos : 0 < 2 ^ (8 * n) := Nat.two_pow_pos _
  have le : 2 ^ (8 * n) ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) hn
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ pos

/-- A term is the word of its number. -/
theorem word_of_num {n : Nat} (h : (a.eval M e).toNat = n) : a.eval M e = natWord n := by
  apply BitVec.eq_of_toNat_eq
  have := (a.eval M e).isLt
  show _ = (BitVec.ofNat 256 n).toNat
  rw [ofNat_toNat (by omega), h]

/-- What both views answer for a value. -/
def valued (w : World) (value : Option Nat) : Script :=
  match value with
  | some value => .finish w #[] (encodeArgs (words [natWord value]))
  | none => .revert none

theorem does_valued {n : Nat} {done : List OutCall} (h : (a.eval M e).toNat = n) :
    Does K static M state substate whole e (.stop [.word a]) ⟨w, #[], done⟩ (valued w (some n)) :=
  .finish rfl rfl (answer_bytes (ws := [a]) (vals_cons (word_of_num h) vals_nil))

/-- The facts about time and storage that both functions start from. -/
structure Read (M : Msg) (e : Env) (index rate last : Nat) : Prop where
  time : M.blockEnv.timestamp.toNat < 2 ^ 40
  past : last ≤ M.blockEnv.timestamp.toNat
  lastIs : (lastW.eval M e).toNat = last
  indexIs : (indexW.eval M e).toNat = index
  rateIs : (rateW.eval M e).toNat = rate
  indexSmall : index < 2 ^ 128
  rateSmall : rate < 2 ^ 128

namespace Read

variable {index rate last : Nat} (r : Read M e index rate last)
include r

theorem passed : (passed.eval M e).toNat = M.blockEnv.timestamp.toNat - last := by
  refine num_sub rfl ?_ r.past
  rw [← r.lastIs]
  show (lastW.eval M e &&& BitVec.ofNat 256 0xffffffffff).toNat = _
  show ((BitVec.ofNat 256 0xffffffffff &&& _) &&& BitVec.ofNat 256 0xffffffffff).toNat = _
  rw [BitVec.and_comm (BitVec.ofNat 256 0xffffffffff), BitVec.and_assoc, BitVec.and_self, BitVec.and_comm]
  rfl

theorem notFuture : (W.bin .gt Pool.passed now).eval M e = 0 := by
  refine Classical.not_not.mp fun h => ?_
  have h : (now.eval M e).toNat < (Pool.passed.eval M e).toNat := (W.true_iff _).mpr h
  rw [r.passed] at h
  have : (now.eval M e).toNat = M.blockEnv.timestamp.toNat := rfl
  omega

/-- The interest of the time that has passed fits a word by far. -/
theorem small : rate * (M.blockEnv.timestamp.toNat - last) < 2 ^ 168 := by
  have h1 := r.rateSmall
  have h2 := r.time
  calc rate * (M.blockEnv.timestamp.toNat - last) < 2 ^ 128 * 2 ^ 40 :=
        Nat.mul_lt_mul_of_lt_of_le h1 (by omega) (by decide)
    _ = 2 ^ 168 := by decide

end Read

/-- Nothing has happened since the last update, or something has. -/
theorem same_time {last : Nat} (h : (lastW.eval M e).toNat = last) :
    (W.bin .sub lastW now).eval M e ≠ 0 ↔ last ≠ M.blockEnv.timestamp.toNat := by
  show lastW.eval M e - M.blockEnv.timestamp ≠ 0 ↔ _
  rw [sub_ne_zero, ← h]
  exact not_congr ⟨fun h => by rw [h], fun h => BitVec.eq_of_toNat_eq h⟩

/-! ## F-24 -/

theorem income_same {index rate last time : Nat} (h : last = time) :
    normalizedIncome index rate last time = some index := by
  unfold normalizedIncome
  exact ite_eq_left h

theorem income_later {index rate last time : Nat} (h : last ≠ time) :
    normalizedIncome index rate last time = rayMul (RAY + rate * (time - last) / YEAR) index := by
  unfold normalizedIncome
  exact ite_eq_right h

theorem income_serves {asset : Address} (A : Args M.calldata 0xd15e0053 [asset.toU256])
    (time : M.blockEnv.timestamp.toNat < 2 ^ 40) (past : (w.lastUpdate asset).toNat ≤ M.blockEnv.timestamp.toNat) :
    getReserveNormalizedIncomeFn.Serves ⟨.view (.getReserveNormalizedIncome asset), label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e _ small => ?_⟩
  have a0 : (cd 4).eval M e = asset.toU256 := args_word A 0 rfl
  have f0 := fits_address a0
  have hF := holds_cons f0 holds_nil
  show Does _ static M state substate whole e getReserveNormalizedIncomeTree ⟨w, #[], []⟩
    (valued w (normalizedIncome (w.liquidityIndex asset).toNat (w.liquidityRate asset).toNat
      (w.lastUpdate asset).toNat M.blockEnv.timestamp.toNat))
  refine .no (args_long A small rfl) <| .yes f0 <| .read fun h3 => ?_
  have h3 := read_reserve hF (a := cd 4) (n := 3) h3 (by decide +kernel) a0
  have last : (lastW.eval M e).toNat = (w.lastUpdate asset).toNat :=
    congrArg BitVec.toNat (val_field' (b := 16) (n := 5) h3)
  refine .branch (fun later => ?_) fun same => ?_
  · have later := (same_time last).mp later
    rw [income_later later]
    refine .read fun h1 => ?_
    have h1 := read_reserve hF (a := cd 4) (n := 1) h1 (by decide +kernel) a0
    have r : Read M e (w.liquidityIndex asset).toNat (w.liquidityRate asset).toNat (w.lastUpdate asset).toNat :=
      ⟨time, past, last, congrArg BitVec.toNat (val_low (n := 16) h1),
        congrArg BitVec.toNat (val_field (b := 16) (n := 16) h1), field_lt _ 0 16, field_lt _ 16 16⟩
    generalize (w.liquidityIndex asset).toNat = index at r ⊢
    generalize (w.liquidityRate asset).toNat = rate at r ⊢
    generalize (w.lastUpdate asset).toNat = old at r later ⊢
    have bound := r.small
    rw [Nat.mul_comm] at bound
    have product := num_mul r.passed r.rateIs (by omega)
    refine .no r.notFuture <| .yes ?_ ?_
    · refine or_ne_zero.mpr ?_
      by_cases zero : rate = 0
      · refine .inr ((isZero_ne_zero _).mpr (BitVec.eq_of_toNat_eq ?_))
        rw [r.rateIs, zero]
        rfl
      · refine .inl ((W.true_iff (.bin .eq passed (.bin .div (.bin .mul passed rateW) rateW))).mp ?_)
        refine BitVec.eq_of_toNat_eq (r.passed.trans ?_)
        rw [num_div product r.rateIs, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero zero)]
    · have interest := num_div product (b := .lit 0x1e13380) (y := YEAR) num_lit
      rw [Nat.mul_comm _ rate] at interest
      have q : rate * (M.blockEnv.timestamp.toNat - old) / YEAR < 2 ^ 168 :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) r.small
      have ray : RAY = 0x33b2e3c9fd0803ce8000000 := by decide
      have factor := num_add (a := .lit 0x33b2e3c9fd0803ce8000000) (x := RAY) num_lit interest (by omega)
      exact does_rayMul factor r.indexIs (fun h => by rw [h]; rfl) fun v h hv => by
        rw [h]
        exact does_valued hv
  · have same := Classical.not_not.mp fun h => (same_time last).mpr h same
    rw [income_same same]
    refine .read fun h1 => ?_
    have h1 := read_reserve hF (a := cd 4) (n := 1) h1 (by decide +kernel) a0
    exact does_valued (congrArg BitVec.toNat (val_low' (n := 16) h1))

theorem serves_24 : Serves 24 := by
  rintro ⟨call, label⟩ M w _ hn wf
  cases call with
  | view v =>
    cases v with
    | getReserveNormalizedIncome _ => exact ⟨getReserveNormalizedIncomeFn, member 37 rfl, rfl,
        income_serves wf.decodes wf.assumes.1 wf.assumes.2⟩
    | _ => cases hn
  | _ => cases hn

theorem f24_normalized_income : AavePoolEthImpl.f24_normalized_income := implements_of_serves serves_24

theorem f24_normalized_income_complete : AavePoolEthImpl.f24_normalized_income_complete :=
  completes_of_serves serves_24

/-! ## F-25 -/

theorem debt_same {index rate last time : Nat} (h : last = time) :
    normalizedDebt index rate last time = some index := by
  unfold normalizedDebt
  exact ite_eq_left h

/-- The three products of the compounded interest, for the interest `q` of the time that has passed. -/
def compounded (index q : Nat) : Option Nat :=
  (rayMul q (q / 6)).bind fun third => (rayMul q (q / 2 + third)).bind fun second => rayMul (RAY + q + second) index

theorem debt_later {index rate last time : Nat} (h : last ≠ time) :
    normalizedDebt index rate last time = compounded index (rate * (time - last) / YEAR) := by
  unfold normalizedDebt
  exact ite_eq_right h

/-- The three products as the code computes them, for a term `q` of the interest. -/
theorem does_compounded {q i : W} {n index : Nat} {done : List OutCall} (hq : (q.eval M e).toNat = n) (small : n < 2 ^ 168)
    (hi : (i.eval M e).toNat = index) :
    Does K static M state substate whole e
      (need (rayFits q (.bin .div q (.lit 6))) <|
        need (rayFits q (.bin .add (.bin .div q (.lit 2)) (rayW q (.bin .div q (.lit 6))))) <|
        need (rayFits (plus 0x33b2e3c9fd0803ce8000000 (.bin .add
          (rayW q (.bin .add (.bin .div q (.lit 2)) (rayW q (.bin .div q (.lit 6))))) q)) i) <|
        .stop [.word (rayW (plus 0x33b2e3c9fd0803ce8000000 (.bin .add
          (rayW q (.bin .add (.bin .div q (.lit 2)) (rayW q (.bin .div q (.lit 6))))) q)) i)])
      ⟨w, #[], done⟩ (valued w (compounded index n)) := by
  have ray : RAY = 0x33b2e3c9fd0803ce8000000 := by decide
  have half : n / 2 ≤ n := Nat.div_le_self _ _
  refine does_rayMul hq (num_div hq num_lit) (fun h => by rw [compounded, h]; rfl) fun third h1 v1 => ?_
  have l1 := rayMul_lt h1
  have s1 := num_add (num_div hq (num_lit (n := 2))) v1 (by omega)
  refine does_rayMul hq s1 (fun h => by rw [compounded, h1, Option.bind_some, h]; rfl) fun second h2 v2 => ?_
  have l2 := rayMul_lt h2
  have s2 := num_add (a := .lit 0x33b2e3c9fd0803ce8000000) (x := RAY) num_lit (num_add v2 hq (by omega)) (by omega)
  rw [Nat.add_comm second n, ← Nat.add_assoc] at s2
  have all : compounded index n = rayMul (RAY + n + second) index := by
    rw [compounded, h1, Option.bind_some, h2, Option.bind_some]
  rw [all]
  exact does_rayMul s2 hi (fun h => by rw [h]; rfl) fun v h hv => by
    rw [h]
    exact does_valued hv

theorem debt_serves {asset : Address} (A : Args M.calldata 0x386497fd [asset.toU256])
    (time : M.blockEnv.timestamp.toNat < 2 ^ 40) (past : (w.lastUpdate asset).toNat ≤ M.blockEnv.timestamp.toNat) :
    getReserveNormalizedVariableDebtFn.Serves ⟨.view (.getReserveNormalizedVariableDebt asset), label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e _ small => ?_⟩
  have a0 : (cd 4).eval M e = asset.toU256 := args_word A 0 rfl
  have f0 := fits_address a0
  have hF := holds_cons f0 holds_nil
  show Does _ static M state substate whole e getReserveNormalizedVariableDebtTree ⟨w, #[], []⟩
    (valued w (normalizedDebt (w.variableBorrowIndex asset).toNat (w.variableBorrowRate asset).toNat
      (w.lastUpdate asset).toNat M.blockEnv.timestamp.toNat))
  refine .no (args_long A small rfl) <| .yes f0 <| .read fun h3 => ?_
  have h3 := read_reserve hF (a := cd 4) (n := 3) h3 (by decide +kernel) a0
  have last : (lastW.eval M e).toNat = (w.lastUpdate asset).toNat :=
    congrArg BitVec.toNat (val_field' (b := 16) (n := 5) h3)
  refine .branch (fun later => ?_) fun same => ?_
  · have later := (same_time last).mp later
    rw [debt_later later]
    refine .read fun h1 => ?_
    have h1 := read_reserve hF (a := cd 4) (n := 2) h1 (by decide +kernel) a0
    have r : Read M e (w.variableBorrowIndex asset).toNat (w.variableBorrowRate asset).toNat (w.lastUpdate asset).toNat :=
      ⟨time, past, last, congrArg BitVec.toNat (val_low (n := 16) h1),
        congrArg BitVec.toNat (val_field (b := 16) (n := 16) h1), field_lt _ 0 16, field_lt _ 16 16⟩
    generalize (w.variableBorrowIndex asset).toNat = index at r ⊢
    generalize (w.variableBorrowRate asset).toNat = rate at r ⊢
    generalize (w.lastUpdate asset).toNat = old at r later ⊢
    have bound := r.small
    have interest := num_div (num_mul r.rateIs r.passed (by omega)) (b := .lit 0x1e13380) (y := YEAR) num_lit
    have started : (W.bin .sub (.lit 0) passed).eval M e ≠ 0 := by
      refine sub_ne_zero.mpr fun h => ?_
      have h := (congrArg BitVec.toNat h).trans r.passed
      have h : 0 = M.blockEnv.timestamp.toNat - old := h
      have := r.past
      omega
    exact .no r.notFuture <| .yes started <|
      does_compounded interest (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) bound) r.indexIs
  · have same := Classical.not_not.mp fun h => (same_time last).mpr h same
    rw [debt_same same]
    refine .read fun h1 => ?_
    have h1 := read_reserve hF (a := cd 4) (n := 2) h1 (by decide +kernel) a0
    exact does_valued (congrArg BitVec.toNat (val_low' (n := 16) h1))

theorem serves_25 : Serves 25 := by
  rintro ⟨call, label⟩ M w _ hn wf
  cases call with
  | view v =>
    cases v with
    | getReserveNormalizedVariableDebt _ => exact ⟨getReserveNormalizedVariableDebtFn, member 36 rfl, rfl,
        debt_serves wf.decodes wf.assumes.1 wf.assumes.2⟩
    | _ => cases hn
  | _ => cases hn

theorem f25_normalized_debt : AavePoolEthImpl.f25_normalized_debt := implements_of_serves serves_25

theorem f25_normalized_debt_complete : AavePoolEthImpl.f25_normalized_debt_complete := completes_of_serves serves_25

end AaveV3EthereumVerify.Proofs.Pool
