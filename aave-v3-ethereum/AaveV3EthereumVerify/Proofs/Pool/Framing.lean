import AaveV3EthereumVerify.Proofs.Pool.Does

/-!
# What the decoders accept (`AaveV3EthereumVerify.Proofs.Pool.Framing`)

A path of a tree that gets beyond the decoder of its function has checked conditions on the calldata. `framedTest` is a
Boolean test for these conditions, and `framed_of_test` says that they give `Framed`.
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

variable {M : Msg} {e : Env} {F : Facts}

/-! ## Arguments of one word -/

/-- The type of an argument of one word. -/
inductive Ty where
  | addr | bool | num (bits : Nat) | word

/-- The word of the value that a decoder of this type takes from a word. -/
def Ty.back : Ty → U256 → U256
  | .addr, x => (toAddressMasked x).toU256
  | .bool, x => boolWord (decide (x ≠ 0))
  | .num n, x => numWord (x.setWidth n)
  | .word, x => x

/-- What the decoder checks. -/
def Ty.cond (x : W) : Ty → Option W
  | .addr => some (fits x B160)
  | .bool => some (isBool x)
  | .num n => some (fits x (2 ^ n - 1))
  | .word => none

theorem back_address {x : U256} (h : x.toNat < 2 ^ 160) : (toAddressMasked x).toU256 = x := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [EthLib.Base.toNat_toU256_toAddressMasked, Nat.mod_eq_of_lt h]

theorem back_bool {x : U256} (h : x = isZero (isZero x)) : boolWord (decide (x ≠ 0)) = x := by
  by_cases h0 : x = 0
  · subst h0; decide
  · rw [decide_eq_true h0]
    have : isZero x = 0 := Classical.not_not.mp fun h => h0 ((isZero_ne_zero _).mp h)
    rw [this] at h
    rw [h]
    rfl

theorem back_num {x : U256} {n : Nat} (hn : n ≤ 256) (h : x = x &&& BitVec.ofNat 256 (2 ^ n - 1)) :
    numWord (x.setWidth n) = x := by
  have pos : 0 < 2 ^ n := Nat.two_pow_pos _
  have le : 2 ^ n ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) hn
  have small : x.toNat < 2 ^ n := by
    rw [h, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ pos
  refine BitVec.eq_of_toNat_eq ?_
  show ((x.setWidth n).setWidth 256).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt x.isLt]

/-- The number of bits is one of a machine word. -/
def Ty.ok : Ty → Bool
  | .num n => Nat.ble n 256
  | _ => true

/-- A checked word is the word of its value. -/
theorem Ty.back_eq {t : Ty} {x : W} (ok : t.ok = true) (h : ∀ c, t.cond x = some c → c.eval M e ≠ 0) :
    t.back (x.eval M e) = x.eval M e := by
  cases t with
  | addr => exact back_address (fits_iff.mp (h _ rfl))
  | bool => exact back_bool ((W.true_iff _).mpr (h _ rfl))
  | num n => exact back_num (Nat.le_of_ble_eq_true ok) ((W.true_iff _).mpr (h _ rfl))
  | word => rfl

/-- The words of the values that the decoder takes from the words `w`. -/
def heads : List Ty → (Nat → U256) → List U256
  | [], _ => []
  | t :: ts, w => t.back (w 0) :: heads ts fun i => w (i + 1)

theorem heads_length : ∀ (ts : List Ty) (w : Nat → U256), (heads ts w).length = ts.length
  | [], _ => rfl
  | _ :: ts, w => congrArg (· + 1) (heads_length ts fun i => w (i + 1))

theorem heads_get : ∀ (ts : List Ty) (w : Nat → U256), (∀ i (h : i < ts.length), ts[i].back (w i) = w i) →
    ∀ i (h : i < (heads ts w).length), (heads ts w)[i] = w i
  | _ :: _, _, good, 0, _ => good 0 (Nat.zero_lt_succ _)
  | _ :: ts, w, good, i + 1, h => heads_get ts (fun i => w (i + 1))
      (fun i hi => good (i + 1) (Nat.succ_lt_succ hi)) i (Nat.lt_of_succ_lt_succ h)

/-! ## The functions with arguments of one word -/

/-- A function whose arguments are all of one word, and the call that the words `w` make. -/
structure Row where
  selector : Nat
  types : List Ty
  call : (Nat → U256) → PoolCall

def ROWS : List Row := [
  ⟨0xc4d66de8, [.addr], fun w => .«initialize» (toAddressMasked (w 0))⟩,
  ⟨0xb8caa7c5, [.addr, .bool], fun w => .approvePositionManager (toAddressMasked (w 0)) (decide (w 1 ≠ 0))⟩,
  ⟨0xfea149a6, [.addr], fun w => .renouncePositionManagerRole (toAddressMasked (w 0))⟩,
  ⟨0x617ba037, [.addr, .word, .addr, .num 16],
    fun w => .supply (toAddressMasked (w 0)) (w 1) (toAddressMasked (w 2)) ((w 3).setWidth 16)⟩,
  ⟨0xe8eda9df, [.addr, .word, .addr, .num 16],
    fun w => .deposit (toAddressMasked (w 0)) (w 1) (toAddressMasked (w 2)) ((w 3).setWidth 16)⟩,
  ⟨0x02c205f0, [.addr, .word, .addr, .num 16, .word, .num 8, .word, .word],
    fun w => .supplyWithPermit (toAddressMasked (w 0)) (w 1) (toAddressMasked (w 2)) ((w 3).setWidth 16) (w 4)
      ((w 5).setWidth 8) (w 6) (w 7)⟩,
  ⟨0x69328dec, [.addr, .word, .addr], fun w => .withdraw (toAddressMasked (w 0)) (w 1) (toAddressMasked (w 2))⟩,
  ⟨0x12772993, [.addr, .addr, .addr, .word, .word],
    fun w => .finalizeTransfer (toAddressMasked (w 0)) (toAddressMasked (w 1)) (toAddressMasked (w 2)) (w 3) (w 4)⟩,
  ⟨0xa415bcad, [.addr, .word, .word, .num 16, .addr],
    fun w => .borrow (toAddressMasked (w 0)) (w 1) (w 2) ((w 3).setWidth 16) (toAddressMasked (w 4))⟩,
  ⟨0x573ade81, [.addr, .word, .word, .addr],
    fun w => .repay (toAddressMasked (w 0)) (w 1) (w 2) (toAddressMasked (w 3))⟩,
  ⟨0xee3e210b, [.addr, .word, .word, .addr, .word, .num 8, .word, .word],
    fun w => .repayWithPermit (toAddressMasked (w 0)) (w 1) (w 2) (toAddressMasked (w 3)) (w 4) ((w 5).setWidth 8)
      (w 6) (w 7)⟩,
  ⟨0x2dad97d4, [.addr, .word, .word], fun w => .repayWithATokens (toAddressMasked (w 0)) (w 1) (w 2)⟩,
  ⟨0x00a718a9, [.addr, .addr, .addr, .word, .bool],
    fun w => .liquidationCall (toAddressMasked (w 0)) (toAddressMasked (w 1)) (toAddressMasked (w 2)) (w 3) (decide
      (w 4 ≠ 0))⟩,
  ⟨0x5a3b74b9, [.addr, .bool], fun w => .setUserUseReserveAsCollateral (toAddressMasked (w 0)) (decide (w 1 ≠ 0))⟩,
  ⟨0x972b35fa, [.addr, .bool, .addr],
    fun w => .setUserUseReserveAsCollateralOnBehalfOf (toAddressMasked (w 0)) (decide (w 1 ≠ 0)) (toAddressMasked
      (w 2))⟩,
  ⟨0x28530a47, [.num 8], fun w => .setUserEMode ((w 0).setWidth 8)⟩,
  ⟨0x4ba06814, [.num 8, .addr], fun w => .setUserEModeOnBehalfOf ((w 0).setWidth 8) (toAddressMasked (w 1))⟩,
  ⟨0xa1d2f3c4, [.addr, .word], fun w => .eliminateReserveDeficit (toAddressMasked (w 0)) (w 1)⟩,
  ⟨0xcea9d26f, [.addr, .addr, .word], fun w => .rescueTokens (toAddressMasked (w 0)) (toAddressMasked (w 1)) (w 2)⟩,
  ⟨0x932f12c8, [.addr, .addr, .addr],
    fun w => .initReserve (toAddressMasked (w 0)) (toAddressMasked (w 1)) (toAddressMasked (w 2))⟩,
  ⟨0xf51e435b, [.addr, .word], fun w => .setConfiguration (toAddressMasked (w 0)) (w 1)⟩,
  ⟨0x9c1d5f00, [.num 128], fun w => .updateFlashloanPremium ((w 0).setWidth 128)⟩,
  ⟨0x92380ecb, [.num 8, .num 128],
    fun w => .configureEModeCategoryCollateralBitmap ((w 0).setWidth 8) ((w 1).setWidth 128)⟩,
  ⟨0xff72158a, [.num 8, .num 128],
    fun w => .configureEModeCategoryBorrowableBitmap ((w 0).setWidth 8) ((w 1).setWidth 128)⟩,
  ⟨0x10870f75, [.num 8, .num 128],
    fun w => .configureEModeCategoryLtvzeroBitmap ((w 0).setWidth 8) ((w 1).setWidth 128)⟩,
  ⟨0xad57f436, [.num 8, .bool], fun w => .configureEModeCategoryIsolated ((w 0).setWidth 8) (decide (w 1 ≠ 0))⟩,
  ⟨0xab2b51f6, [.addr], fun w => .syncIndexesState (toAddressMasked (w 0))⟩,
  ⟨0x98c7da4e, [.addr], fun w => .syncRatesState (toAddressMasked (w 0))⟩,
  ⟨0xb1a99e26, [.addr, .num 40], fun w => .setLiquidationGracePeriod (toAddressMasked (w 0)) ((w 1).setWidth 40)⟩,
  ⟨0x0542975c, [], fun _ => .view .ADDRESSES_PROVIDER⟩,
  ⟨0x074b2e43, [], fun _ => .view .FLASHLOAN_PREMIUM_TOTAL⟩,
  ⟨0x6a99c036, [], fun _ => .view .FLASHLOAN_PREMIUM_TO_PROTOCOL⟩,
  ⟨0xf8119d51, [], fun _ => .view .MAX_NUMBER_RESERVES⟩,
  ⟨0x0148170e, [], fun _ => .view .POOL_REVISION⟩,
  ⟨0x1b8feb0e, [], fun _ => .view .RESERVE_INTEREST_RATE_STRATEGY⟩,
  ⟨0x71459c15, [], fun _ => .view .UMBRELLA⟩,
  ⟨0x2be29fa7, [], fun _ => .view .getBorrowLogic⟩,
  ⟨0x348fde0f, [], fun _ => .view .getFlashLoanLogic⟩,
  ⟨0x911a3413, [], fun _ => .view .getLiquidationLogic⟩,
  ⟨0xd3350155, [], fun _ => .view .getPoolLogic⟩,
  ⟨0x870e7744, [], fun _ => .view .getSupplyLogic⟩,
  ⟨0xc44b11f7, [.addr], fun w => .view (.getConfiguration (toAddressMasked (w 0)))⟩,
  ⟨0x903a2c71, [.num 8], fun w => .view (.getEModeCategoryBorrowableBitmap ((w 0).setWidth 8))⟩,
  ⟨0xb0771dba, [.num 8], fun w => .view (.getEModeCategoryCollateralBitmap ((w 0).setWidth 8))⟩,
  ⟨0xb286f467, [.num 8], fun w => .view (.getEModeCategoryCollateralConfig ((w 0).setWidth 8))⟩,
  ⟨0x6c6f6ae1, [.num 8], fun w => .view (.getEModeCategoryData ((w 0).setWidth 8))⟩,
  ⟨0x2083e183, [.num 8], fun w => .view (.getEModeCategoryLabel ((w 0).setWidth 8))⟩,
  ⟨0xfd89dee5, [.num 8], fun w => .view (.getEModeCategoryLtvzeroBitmap ((w 0).setWidth 8))⟩,
  ⟨0x05f68acb, [.num 8], fun w => .view (.getIsEModeCategoryIsolated ((w 0).setWidth 8))⟩,
  ⟨0x5c9a8b18, [.addr], fun w => .view (.getLiquidationGracePeriod (toAddressMasked (w 0)))⟩,
  ⟨0xcff027d9, [.addr], fun w => .view (.getReserveAToken (toAddressMasked (w 0)))⟩,
  ⟨0x52751797, [.num 16], fun w => .view (.getReserveAddressById ((w 0).setWidth 16))⟩,
  ⟨0x35ea6a75, [.addr], fun w => .view (.getReserveData (toAddressMasked (w 0)))⟩,
  ⟨0xc952485d, [.addr], fun w => .view (.getReserveDeficit (toAddressMasked (w 0)))⟩,
  ⟨0xd15e0053, [.addr], fun w => .view (.getReserveNormalizedIncome (toAddressMasked (w 0)))⟩,
  ⟨0x386497fd, [.addr], fun w => .view (.getReserveNormalizedVariableDebt (toAddressMasked (w 0)))⟩,
  ⟨0x365090a0, [.addr], fun w => .view (.getReserveVariableDebtToken (toAddressMasked (w 0)))⟩,
  ⟨0x72218d04, [], fun _ => .view .getReservesCount⟩,
  ⟨0xd1946dbc, [], fun _ => .view .getReservesList⟩,
  ⟨0xbf92857c, [.addr], fun w => .view (.getUserAccountData (toAddressMasked (w 0)))⟩,
  ⟨0x4417a583, [.addr], fun w => .view (.getUserConfiguration (toAddressMasked (w 0)))⟩,
  ⟨0xeddf1b79, [.addr], fun w => .view (.getUserEMode (toAddressMasked (w 0)))⟩,
  ⟨0x6fb07f96, [.addr], fun w => .view (.getVirtualUnderlyingBalance (toAddressMasked (w 0)))⟩,
  ⟨0xf9c2bd87, [.addr, .addr],
    fun w => .view (.isApprovedPositionManager (toAddressMasked (w 0)) (toAddressMasked (w 1)))⟩]

theorem rows_decode : ∀ r ∈ ROWS, ∀ data w, (r.call w).Decodes data = Args data r.selector (heads r.types w) := by
  unfold ROWS
  repeat' first
    | exact List.forall_mem_nil _
    | refine List.forall_mem_cons.mpr ⟨fun _ _ => rfl, ?_⟩

theorem rows_ok : ∀ r ∈ ROWS, ∀ t ∈ r.types, t.ok = true := by decide

/-! ## Facts of a path -/

/-- The path has found that this condition is `b`. -/
def found (F : Facts) (cond : W) (b : Bool) : Bool := F.find cond == some b

theorem found_true (hF : F.Hold M e) {cond : W} (h : found F cond true = true) : cond.eval M e ≠ 0 :=
  (Facts.find_sound hF (beq_iff_eq.mp h)).mpr rfl

theorem found_false (hF : F.Hold M e) {cond : W} (h : found F cond false = true) : cond.eval M e = 0 :=
  Classical.not_not.mp fun h' => nomatch (Facts.find_sound hF (beq_iff_eq.mp h)).mp h'

/-- The path has checked the types of the words from byte `p` on. -/
def typed (F : Facts) : List Ty → Nat → Bool
  | [], _ => true
  | t :: ts, p => (match t.cond (cd p) with | some c => found F c true | none => true) && typed F ts (p + 32)

theorem typed_sound (hF : F.Hold M e) : ∀ {ts : List Ty} {p : Nat}, typed F ts p = true → (∀ t ∈ ts, t.ok = true) →
    ∀ i (h : i < ts.length), ts[i].back ((cd (p + 32 * i)).eval M e) = (cd (p + 32 * i)).eval M e
  | t :: ts, p, h, ok, 0, _ => by
    refine Ty.back_eq (ok t List.mem_cons_self) fun c hc => ?_
    have h := (Bool.and_eq_true_iff.mp h).1
    have hc : t.cond (cd p) = some c := hc
    rw [hc] at h
    exact found_true hF h
  | t :: ts, p, h, ok, i + 1, hi => by
    have := typed_sound hF (ts := ts) (p := p + 32) (Bool.and_eq_true_iff.mp h).2
      (fun t ht => ok t (List.mem_cons_of_mem _ ht)) i (Nat.lt_of_succ_lt_succ hi)
    rw [show p + 32 * (i + 1) = p + 32 + 32 * i by omega]
    exact this

/-- The path has checked that `n` words of arguments are there. -/
def long (F : Facts) (n : Nat) : Bool := Nat.beq n 0 || found F (.bin .slt argBytes (.lit (32 * n))) false

theorem long_sound (hF : F.Hold M e) {n : Nat} (hn : n < 2 ^ 200) (h : long F n = true) (h4 : 4 ≤ M.calldata.size)
    (small : M.calldata.size < 2 ^ 255) : 4 + 32 * n ≤ M.calldata.size := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have := Nat.eq_of_beq_eq_true h
    omega
  · have h := found_false hF h
    have no : ¬EthLib.Base.U256.toSigned (argBytes.eval M e) < EthLib.Base.U256.toSigned (BitVec.ofNat 256 (32 * n)) :=
      fun lt => (W.true_iff (.bin .slt argBytes (.lit (32 * n)))).mp lt h
    have size := eval_argBytes (M := M) (e := e) h4 small
    rw [toSigned_of_lt (by rw [size]; omega), toSigned_of_lt (by rw [ofNat_toNat (by omega)]; omega), size,
      ofNat_toNat (by omega)] at no
    omega

theorem cd_eval {n : Nat} (h : n < 2 ^ 256) : (cd n).eval M e = loadWord M.calldata n 32 := by
  show loadWord M.calldata (BitVec.ofNat 256 n).toNat 32 = _
  rw [ofNat_toNat h]

/-- The arguments of a function, from the facts of a path. -/
theorem args_of_facts (hF : F.Hold M e) {sel : Nat} {ts : List Ty} (has : HasSelector M.calldata sel)
    (small : M.calldata.size < 2 ^ 255) (short : ts.length < 100) (ok : ∀ t ∈ ts, t.ok = true)
    (hl : long F ts.length = true) (ht : typed F ts 4 = true) :
    Args M.calldata sel (heads ts (calldataWord M.calldata)) := by
  have good : ∀ i (h : i < ts.length), ts[i].back (calldataWord M.calldata i) = calldataWord M.calldata i := by
    intro i hi
    have := typed_sound hF ht ok i hi
    rw [cd_eval (by omega)] at this
    exact this
  refine ⟨has.same, ?_, fun i hi => (heads_get _ _ good i hi).symm⟩
  rw [heads_length]
  exact long_sound hF (by omega) hl has.size small

def Row.test (r : Row) (F : Facts) : Bool :=
  Nat.blt r.types.length 100 && (long F r.types.length && typed F r.types 4)

theorem Row.test_sound {r : Row} (hr : r ∈ ROWS) (hF : F.Hold M e) (has : HasSelector M.calldata r.selector)
    (small : M.calldata.size < 2 ^ 255) (h : r.test F = true) : Framed M.calldata := by
  unfold Row.test at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  refine .inl ⟨r.call (calldataWord M.calldata), ?_⟩
  rw [rows_decode r hr]
  exact args_of_facts hF has small (Nat.le_of_ble_eq_true h.1) (rows_ok r hr) h.2.1 h.2.2

/-! ## Arrays and `bytes` -/

/-- The word of the length of the array or the `bytes` that the head at byte `p` points to. -/
abbrev count (p : Nat) : W := .cdload (plus 4 (cd p))

/-- What the decoder of an array and that of `bytes` have in common. -/
def pointed (F : Facts) (p : Nat) : Bool :=
  found F (.bin .gt (cd p) (.lit 0xffffffffffffffff)) false &&
    (found F (.bin .slt (plus 0x23 (cd p)) size) true && found F (.bin .gt (count p) (.lit 0xffffffffffffffff)) false)

def arrayTest (F : Facts) (p : Nat) : Bool :=
  pointed F p && found F (.bin .gt (plus 0x24 (.bin .add (cd p) (.bin .shl (.lit 5) (count p)))) size) false

def bytesTest (F : Facts) (p : Nat) : Bool :=
  pointed F p && found F (.bin .gt (plus 0x24 (.bin .add (cd p) (count p))) size) false

theorem gt_false {a b : W} (h : (W.bin .gt a b).eval M e = 0) : (a.eval M e).toNat ≤ (b.eval M e).toNat :=
  Nat.le_of_not_lt fun lt => (W.true_iff (.bin .gt a b)).mp lt h

theorem pointed_sound (hF : F.Hold M e) {p : Nat} (h : pointed F p = true) :
    ((cd p).eval M e).toNat < 2 ^ 64 ∧ ((count p).eval M e).toNat < 2 ^ 64 ∧
      (count p).eval M e = loadWord M.calldata (4 + ((cd p).eval M e).toNat) 32 := by
  unfold pointed at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have near := gt_false (found_false hF h.1)
  have short := gt_false (found_false hF h.2.2)
  have lit : ((W.lit 0xffffffffffffffff).eval M e).toNat = 2 ^ 64 - 1 := by
    show (BitVec.ofNat 256 _).toNat = _
    decide
  rw [lit] at near short
  have near : ((cd p).eval M e).toNat < 2 ^ 64 := by omega
  refine ⟨near, by omega, ?_⟩
  show loadWord M.calldata (BitVec.ofNat 256 4 + (cd p).eval M e).toNat 32 = _
  rw [BitVec.toNat_add, ofNat_toNat (by decide), Nat.mod_eq_of_lt (by omega)]

theorem array_of_test (hF : F.Hold M e) (small : M.calldata.size < 2 ^ 255) {p : Nat} (h : arrayTest F p = true) :
    ∃ values, ArrayAt M.calldata 4 ((cd p).eval M e) values := by
  unfold arrayTest at h
  rw [Bool.and_eq_true] at h
  obtain ⟨near, short, load⟩ := pointed_sound hF h.1
  have fits := gt_false (found_false hF h.2)
  rw [eval_size small] at fits
  have shift : ((W.bin .shl (.lit 5) (count p)).eval M e).toNat = 32 * ((count p).eval M e).toNat := by
    show (bitwiseShl (BitVec.ofNat 256 5) ((count p).eval M e)).toNat = _
    unfold bitwiseShl
    rw [ite_eq_left (by decide), show (BitVec.ofNat 256 5 : U256).toNat = 5 by decide, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq]
    omega
  have sum : ((plus 0x24 (.bin .add (cd p) (.bin .shl (.lit 5) (count p)))).eval M e).toNat =
      0x24 + (((cd p).eval M e).toNat + 32 * ((count p).eval M e).toNat) := by
    show (BitVec.ofNat 256 0x24 + ((cd p).eval M e + (W.bin .shl (.lit 5) (count p)).eval M e)).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_add, shift, ofNat_toNat (by decide)]
    omega
  rw [sum] at fits
  generalize hn : ((count p).eval M e).toNat = n at *
  refine ⟨(List.range n).map fun i => loadWord M.calldata (4 + ((cd p).eval M e).toNat + 32 + 32 * i) 32, near, ?_, ?_,
    ?_, fun i hi => ?_⟩
  · rw [List.length_map, List.length_range]; exact short
  · rw [List.length_map, List.length_range]; omega
  · rw [List.length_map, List.length_range, ← load]; exact hn
  · rw [List.getElem_map, List.getElem_range]

theorem bytes_of_test (hF : F.Hold M e) (small : M.calldata.size < 2 ^ 255) {p : Nat} (h : bytesTest F p = true) :
    ∃ value, BytesAt M.calldata 4 ((cd p).eval M e) value := by
  unfold bytesTest at h
  rw [Bool.and_eq_true] at h
  obtain ⟨near, short, load⟩ := pointed_sound hF h.1
  have fits := gt_false (found_false hF h.2)
  rw [eval_size small] at fits
  have sum : ((plus 0x24 (.bin .add (cd p) (count p))).eval M e).toNat =
      0x24 + (((cd p).eval M e).toNat + ((count p).eval M e).toNat) := by
    show (BitVec.ofNat 256 0x24 + ((cd p).eval M e + (count p).eval M e)).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_add, ofNat_toNat (by decide)]
    omega
  rw [sum] at fits
  generalize hn : ((count p).eval M e).toNat = n at *
  have length : (bufferBytes M.calldata (4 + ((cd p).eval M e).toNat + 32) n).size = n := size_bufferBytes ..
  refine ⟨bufferBytes M.calldata (4 + ((cd p).eval M e).toNat + 32) n, near, ?_, ?_, ?_, ?_⟩
  · rw [length]; exact short
  · rw [length]; omega
  · rw [length, ← load]; exact hn
  · rw [length]

/-! ## All functions -/

/-- The path has checked all that the decoder of the function `sel` has to check. -/
def framedTest (sel : Nat) (F : Facts) : Bool :=
  match sel with
  | 0xac9650d8 => long F 1 && arrayTest F 4
  | 0x9cd19996 => long F 1 && arrayTest F 4
  | 0x42b0b77c => long F 5 && (typed F [.addr, .addr, .word, .word, .num 16] 4 && bytesTest F 0x64)
  | 0xab9c4b5d => long F 7 && (typed F [.addr, .word, .word, .word, .addr, .word, .num 16] 4 &&
      (arrayTest F 0x24 && (arrayTest F 0x44 && (arrayTest F 0x64 && bytesTest F 0xa4))))
  | 0x6302e0e4 => long F 2 && (typed F [.num 8, .word] 4 &&
      (found F (.bin .gt (cd 0x24) (.lit 0xffffffffffffffff)) false &&
        found F (.bin .slt (.bin .sub size (plus 4 (cd 0x24))) (.lit 0xa0)) false))
  | _ => ROWS.any fun r => Nat.beq r.selector sel && r.test F

theorem word_at (i : Nat) (h : 4 + 32 * i < 2 ^ 256 := by decide) :
    calldataWord M.calldata i = (cd (4 + 32 * i)).eval M e := (cd_eval h).symm

theorem array_head {p : Nat} (i : Nat) {values : List U256} (at_ : ArrayAt M.calldata 4 ((cd p).eval M e) values)
    (hp : p = 4 + 32 * i := by rfl) (h : 4 + 32 * i < 2 ^ 256 := by decide) :
    ArrayAt M.calldata 4 (calldataWord M.calldata i) values := by
  subst hp
  rw [word_at (M := M) (e := e) i h]
  exact at_

theorem bytes_head {p : Nat} (i : Nat) {value : ByteArray} (at_ : BytesAt M.calldata 4 ((cd p).eval M e) value)
    (hp : p = 4 + 32 * i := by rfl) (h : 4 + 32 * i < 2 ^ 256 := by decide) :
    BytesAt M.calldata 4 (calldataWord M.calldata i) value := by
  subst hp
  rw [word_at (M := M) (e := e) i h]
  exact at_

/-- The struct of `configureEModeCategory` lies inside the calldata. -/
theorem struct_room (hF : F.Hold M e) (small : M.calldata.size < 2 ^ 255)
    (h1 : found F (.bin .gt (cd 0x24) (.lit 0xffffffffffffffff)) false = true)
    (h2 : found F (.bin .slt (.bin .sub size (plus 4 (cd 0x24))) (.lit 0xa0)) false = true) :
    ((cd 0x24).eval M e).toNat < 2 ^ 64 ∧ 4 + ((cd 0x24).eval M e).toNat + 160 ≤ M.calldata.size := by
  have near := gt_false (found_false hF h1)
  have lit : ((W.lit 0xffffffffffffffff).eval M e).toNat = 2 ^ 64 - 1 := by
    show (BitVec.ofNat 256 _).toNat = _
    decide
  rw [lit] at near
  have rest := found_false hF h2
  refine ⟨by omega, Nat.le_of_not_lt fun short => ?_⟩
  refine (W.true_iff (.bin .slt (.bin .sub size (plus 4 (cd 0x24))) (.lit 0xa0))).mp ?_ rest
  show EthLib.Base.U256.toSigned (BitVec.ofNat 256 M.calldata.size - (BitVec.ofNat 256 4 + (cd 0x24).eval M e)) <
    EthLib.Base.U256.toSigned (BitVec.ofNat 256 0xa0)
  have sum : (BitVec.ofNat 256 4 + (cd 0x24).eval M e).toNat = 4 + ((cd 0x24).eval M e).toNat := by
    rw [BitVec.toNat_add, ofNat_toNat (by decide)]
    omega
  have diff : (BitVec.ofNat 256 M.calldata.size - (BitVec.ofNat 256 4 + (cd 0x24).eval M e)).toNat =
      (2 ^ 256 - (4 + ((cd 0x24).eval M e).toNat) + M.calldata.size) % 2 ^ 256 := by
    rw [BitVec.toNat_sub, sum, ofNat_toNat (by omega)]
  have bound : EthLib.Base.U256.toSigned (BitVec.ofNat 256 0xa0) = 160 := by decide
  rw [bound]
  rcases Nat.lt_or_ge M.calldata.size (4 + ((cd 0x24).eval M e).toNat) with less | more
  · exact Int.lt_trans (toSigned_neg_of_le (by rw [diff]; omega)) (by decide)
  · rw [toSigned_of_lt (by rw [diff]; omega), diff]
    omega

theorem framed_of_test (hF : F.Hold M e) {sel : Nat} (has : HasSelector M.calldata sel)
    (small : M.calldata.size < 2 ^ 255) (h : framedTest sel F = true) : Framed M.calldata := by
  unfold framedTest at h
  split at h
  · rw [Bool.and_eq_true] at h
    have A := args_of_facts (ts := [.word]) hF has small (by decide) (by decide) h.1 rfl
    obtain ⟨values, at_⟩ := array_of_test hF small h.2
    exact .inr (.inl ⟨_, values, A, array_head 0 at_⟩)
  · rw [Bool.and_eq_true] at h
    have A := args_of_facts (ts := [.word]) hF has small (by decide) (by decide) h.1 rfl
    obtain ⟨values, at_⟩ := array_of_test hF small h.2
    exact .inr (.inr (.inl ⟨_, values, A, array_head 0 at_⟩))
  · simp only [Bool.and_eq_true] at h
    have A := args_of_facts (ts := [.addr, .addr, .word, .word, .num 16]) hF has small (by decide) (by decide) h.1 h.2.1
    obtain ⟨value, at_⟩ := bytes_of_test hF small h.2.2
    exact .inl ⟨.flashLoanSimple _ _ _ value _, _, A, bytes_head 3 at_⟩
  · simp only [Bool.and_eq_true] at h
    have A := args_of_facts (ts := [.addr, .word, .word, .word, .addr, .word, .num 16]) hF has small (by decide)
      (by decide) h.1 h.2.1
    obtain ⟨assets, at1⟩ := array_of_test hF small h.2.2.1
    obtain ⟨amounts, at2⟩ := array_of_test hF small h.2.2.2.1
    obtain ⟨modes, at3⟩ := array_of_test hF small h.2.2.2.2.1
    obtain ⟨params, at4⟩ := bytes_of_test hF small h.2.2.2.2.2
    exact .inl ⟨.flashLoan _ (assets.map EthLib.Base.toAddressMasked) amounts modes _ params _, assets, ⟨_, _, _, _, A,
      array_head 1 at1, array_head 2 at2, array_head 3 at3, bytes_head 5 at4⟩, rfl⟩
  · simp only [Bool.and_eq_true] at h
    have A := args_of_facts (ts := [.num 8, .word]) hF has small (by decide) (by decide) h.1 h.2.1
    have start : calldataWord M.calldata 1 = (cd 0x24).eval M e := word_at (M := M) (e := e) 1
    refine .inr (.inr (.inr ⟨_, _, A, ?_⟩))
    show (calldataWord M.calldata 1).toNat < 2 ^ 64 ∧ 4 + (calldataWord M.calldata 1).toNat + 160 ≤ M.calldata.size
    rw [start]
    exact struct_room hF small h.2.2.1 h.2.2.2
  · obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
    rw [Bool.and_eq_true] at h
    have := Nat.eq_of_beq_eq_true h.1
    subst this
    exact Row.test_sound hr hF has small h.2

end AaveV3EthereumVerify.Proofs.Pool
