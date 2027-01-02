import AaveV3EthereumVerify.Proofs.Pool.Managers
import AaveV3EthereumVerify.Proofs.Pool.ReserveData

/-!
# F-28: the getters without a loop (`AaveV3EthereumVerify.Proofs.Pool.Getters`)

Each of these 28 views returns a constant, or members of one word of the storage. `constant_serves` and `member_serves`
are the two cases. The three views with a loop are in `Pool/Labels.lean` and `Pool/ReservesList.lean`.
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

/-! ## Words -/

theorem low'_low {a : W} {m : Nat} : (low' (low m a) m).eval M e = (low m a).eval M e := by
  show (BitVec.ofNat 256 m &&& a.eval M e) &&& BitVec.ofNat 256 m = BitVec.ofNat 256 m &&& a.eval M e
  rw [BitVec.and_comm, ← BitVec.and_assoc, BitVec.and_self]

theorem low'_low' {a : W} {m : Nat} : (low' (low' a m) m).eval M e = (low' a m).eval M e := by
  show (a.eval M e &&& BitVec.ofNat 256 m) &&& BitVec.ofNat 256 m = a.eval M e &&& BitVec.ofNat 256 m
  rw [BitVec.and_assoc, BitVec.and_self]

/-- A word as a truth value. -/
theorem val_flag {a : W} {x : U256} (h : a.eval M e = x) : (flag a).eval M e = boolWord (x ≠ 0) := by
  show isZero (isZero (a.eval M e)) = _
  rw [h]
  by_cases zero : x = 0
  · subst zero
    decide
  · rw [show decide (x ≠ 0) = true from decide_eq_true zero]
    have one : isZero x = 0 := Classical.not_not.mp fun h => zero ((isZero_ne_zero x).mp h)
    rw [one]
    decide

/-- The slot of a mapping from numbers. -/
theorem slot_number (hF : F.Hold M e) {a b : W} {p : Nat} {x : U256} (h : a.like F (.hash2 b (.lit p)) = true)
    (hb : b.eval M e = x) : a.eval M e = mappingSlot (BitVec.ofNat 256 p) x := by
  rw [W.like_sound hF h]
  show keccak (wordBytes (b.eval M e) ++ _) = _
  rw [hb]
  rfl

/-- A slot of a struct in a mapping from numbers. -/
theorem slot_number_plus (hF : F.Hold M e) {a b : W} {n p : Nat} {x : U256}
    (h : a.like F (plus n (.hash2 b (.lit p))) = true) (hb : b.eval M e = x) :
    a.eval M e = mappingSlot (BitVec.ofNat 256 p) x + BitVec.ofNat 256 n := by
  rw [W.like_sound hF h]
  show BitVec.ofNat 256 n + keccak (wordBytes (b.eval M e) ++ _) = _
  rw [hb, BitVec.add_comm]
  rfl

/-! ## The two kinds of getters -/

/-- A getter that answers a constant. -/
theorem constant_serves {f : Fn} {v : PoolView} {n : Nat} {x : U256} (A : Args M.calldata f.selector [])
    (tree : f.tree = .stop [.word (.lit n)])
    (script : poolScript ⟨.view v, label⟩ M w = .finish w #[] (encodeArgs (words [x]))) (value : BitVec.ofNat 256 n = x) :
    f.Serves ⟨.view v, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e _ _ => ?_⟩
  rw [tree, script]
  exact .finish rfl rfl (answer_bytes (ws := [_]) (vals_cons value vals_nil))

/-- A getter without arguments that answers members of one word of the storage. -/
theorem fixed_serves {f : Fn} {v : PoolView} {n : Nat} {key : U256} {outs : List W} {values : List U256}
    (A : Args M.calldata f.selector []) (tree : f.tree = .read (.sload (.lit n)) 0 (.stop (outs.map .word)))
    (script : poolScript ⟨.view v, label⟩ M w = .finish w #[] (encodeArgs (words values))) (at_ : BitVec.ofNat 256 n = key)
    (out : ∀ e : Env, (W.var 0).eval M e = w.storage key → outs.map (W.eval M e) = values) :
    f.Serves ⟨.view v, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e _ _ => ?_⟩
  rw [tree, script]
  exact .read fun h => .finish rfl rfl (answer_bytes (out e (h.trans (congrArg w.storage at_))))

/-- A getter with one argument that answers members of one word of the storage. -/
theorem member_serves {f : Fn} {v : PoolView} {m : Nat} {slot : W} {arg key : U256} {outs : List W} {values : List U256}
    (A : Args M.calldata f.selector [arg])
    (tree : f.tree = (refuse (.bin .slt argBytes (.lit 0x20)) <| need (fits (cd 4) m) <|
      .read (.sload slot) 0 (.stop (outs.map .word))))
    (script : poolScript ⟨.view v, label⟩ M w = .finish w #[] (encodeArgs (words values)))
    (fit : ∀ e : Env, (cd 4).eval M e = arg → (fits (cd 4) m).eval M e ≠ 0)
    (at_ : ∀ e : Env, (cd 4).eval M e = arg → Facts.Hold M e [(fits (cd 4) m, true)] → slot.eval M e = key)
    (out : ∀ e : Env, (W.var 0).eval M e = w.storage key → outs.map (W.eval M e) = values) :
    f.Serves ⟨.view v, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e _ small => ?_⟩
  have a0 : (cd 4).eval M e = arg := args_word A 0 rfl
  have f0 := fit e a0
  rw [tree, script]
  exact .no (args_long A small rfl) <| .yes f0 <|
    .read fun h => .finish rfl rfl (answer_bytes (out e (h.trans (congrArg w.storage (at_ e a0 (holds_cons f0 holds_nil))))))

/-! ## The 28 functions -/

/-- A view of F-28 without a loop, and the function that serves it. -/
theorem getter_serves {v : PoolView} (wf : WellFormed ⟨.view v, label⟩ M w) (hn : (PoolCall.view v).requirement = 28)
    (h1 : ∀ id, v ≠ .getEModeCategoryData id) (h2 : ∀ id, v ≠ .getEModeCategoryLabel id) (h3 : v ≠ .getReservesList) :
    ∃ f ∈ FUNCTIONS, f.straight = true ∧ f.Serves ⟨.view v, label⟩ M w := by
  have A := wf.decodes
  cases v with
  | ADDRESSES_PROVIDER => exact ⟨addressesProviderFn, member 47 rfl, rfl, constant_serves A rfl rfl (by decide)⟩
  | FLASHLOAN_PREMIUM_TO_PROTOCOL =>
    exact ⟨flashloanPremiumToProtocolFn, member 55 rfl, rfl, constant_serves A rfl rfl (by decide)⟩
  | MAX_NUMBER_RESERVES => exact ⟨maxNumberReservesFn, member 67 rfl, rfl, constant_serves A rfl rfl (by decide)⟩
  | POOL_REVISION => exact ⟨poolRevisionFn, member 46 rfl, rfl, constant_serves A rfl rfl (by decide)⟩
  | RESERVE_INTEREST_RATE_STRATEGY =>
    exact ⟨reserveInterestRateStrategyFn, member 50 rfl, rfl, constant_serves A rfl rfl (by decide)⟩
  | UMBRELLA => exact ⟨umbrellaFn, member 56 rfl, rfl, constant_serves A rfl rfl (by decide)⟩
  | getBorrowLogic => exact ⟨getBorrowLogicFn, member 51 rfl, rfl, constant_serves A rfl rfl (by decide)⟩
  | getFlashLoanLogic => exact ⟨getFlashLoanLogicFn, member 52 rfl, rfl, constant_serves A rfl rfl (by decide)⟩
  | getLiquidationLogic => exact ⟨getLiquidationLogicFn, member 60 rfl, rfl, constant_serves A rfl rfl (by decide)⟩
  | getPoolLogic => exact ⟨getPoolLogicFn, member 65 rfl, rfl, constant_serves A rfl rfl (by decide)⟩
  | getSupplyLogic => exact ⟨getSupplyLogicFn, member 58 rfl, rfl, constant_serves A rfl rfl (by decide)⟩
  | FLASHLOAN_PREMIUM_TOTAL =>
    exact ⟨flashloanPremiumTotalFn, member 49 rfl, rfl, fixed_serves (outs := [_]) (key := PREMIUM_SLOT) A rfl rfl rfl
      fun e h => vals_cons (low'_low.trans (val_low' (n := 16) h)) vals_nil⟩
  | getReservesCount =>
    exact ⟨getReservesCountFn, member 57 rfl, rfl, fixed_serves (outs := [_]) (key := COUNT_SLOT) A rfl rfl rfl
      fun e h => vals_cons (val_field' (b := 8) (n := 2) h) vals_nil⟩
  | getConfiguration asset =>
    exact ⟨getConfigurationFn, member 62 rfl, rfl, member_serves (outs := [_]) A rfl rfl (fun e => fits_address)
      (fun e a0 hF => slot_eq hF (b := cd 4) (p := 0x34) (by decide +kernel) a0) fun e h => vals_cons h vals_nil⟩
  | getUserConfiguration user =>
    exact ⟨getUserConfigurationFn, member 54 rfl, rfl, member_serves (outs := [_]) A rfl rfl (fun e => fits_address)
      (fun e a0 hF => slot_eq hF (b := cd 4) (p := 0x35) (by decide +kernel) a0) fun e h => vals_cons h vals_nil⟩
  | getUserEMode user =>
    exact ⟨getUserEModeFn, member 66 rfl, rfl, member_serves (outs := [_]) A rfl rfl (fun e => fits_address)
      (fun e a0 hF => slot_eq hF (b := cd 4) (p := 0x38) (by decide +kernel) a0)
      fun e h => vals_cons (val_low' (n := 1) h) vals_nil⟩
  | getReserveAToken asset =>
    exact ⟨getReserveATokenFn, member 64 rfl, rfl, member_serves (outs := [_]) A rfl rfl (fun e => fits_address)
      (fun e a0 hF => slot_plus hF (b := cd 4) (n := 4) (p := 0x34) (by decide +kernel) a0)
      fun e h => vals_cons (low'_low'.trans (val_low (n := 20) h)) vals_nil⟩
  | getReserveVariableDebtToken asset =>
    exact ⟨getReserveVariableDebtTokenFn, member 53 rfl, rfl, member_serves (outs := [_]) A rfl rfl (fun e => fits_address)
      (fun e a0 hF => slot_plus hF (b := cd 4) (n := 6) (p := 0x34) (by decide +kernel) a0)
      fun e h => vals_cons (low'_low'.trans (val_low (n := 20) h)) vals_nil⟩
  | getReserveDeficit asset =>
    exact ⟨getReserveDeficitFn, member 63 rfl, rfl, member_serves (outs := [_]) A rfl rfl (fun e => fits_address)
      (fun e a0 hF => slot_plus hF (b := cd 4) (n := 3) (p := 0x34) (by decide +kernel) a0)
      fun e h => vals_cons (val_low' (n := 16) h) vals_nil⟩
  | getLiquidationGracePeriod asset =>
    exact ⟨getLiquidationGracePeriodFn, member 42 rfl, rfl, member_serves (outs := [_]) A rfl rfl (fun e => fits_address)
      (fun e a0 hF => slot_plus hF (b := cd 4) (n := 3) (p := 0x34) (by decide +kernel) a0)
      fun e h => vals_cons (low'_low.trans (val_field' (b := 23) (n := 5) h)) vals_nil⟩
  | getVirtualUnderlyingBalance asset =>
    exact ⟨getVirtualUnderlyingBalanceFn, member 45 rfl, rfl, member_serves (outs := [_]) A rfl rfl (fun e => fits_address)
      (fun e a0 hF => slot_plus hF (b := cd 4) (n := 8) (p := 0x34) (by decide +kernel) a0)
      fun e h => vals_cons (low'_low.trans (val_field' (b := 16) (n := 16) h)) vals_nil⟩
  | getReserveAddressById id =>
    exact ⟨getReserveAddressByIdFn, member 43 rfl, rfl, member_serves (outs := [_]) A rfl rfl (fun e => fits_num)
      (fun e a0 hF => slot_number hF (b := cd 4) (p := 0x36) (by decide +kernel) a0)
      fun e h => vals_cons (low'_low.trans (val_low' (n := 20) h)) vals_nil⟩
  | getEModeCategoryBorrowableBitmap id =>
    exact ⟨getEModeCategoryBorrowableBitmapFn, member 59 rfl, rfl, member_serves (outs := [_]) A rfl rfl (fun e => fits_num)
      (fun e a0 hF => slot_number_plus hF (b := cd 4) (n := 2) (p := 0x37) (by decide +kernel) a0)
      fun e h => vals_cons (low'_low.trans (val_low' (n := 16) h)) vals_nil⟩
  | getEModeCategoryLtvzeroBitmap id =>
    exact ⟨getEModeCategoryLtvzeroBitmapFn, member 68 rfl, rfl, member_serves (outs := [_]) A rfl rfl (fun e => fits_num)
      (fun e a0 hF => slot_number_plus hF (b := cd 4) (n := 2) (p := 0x37) (by decide +kernel) a0)
      fun e h => vals_cons (low'_low.trans (val_field' (b := 16) (n := 16) h)) vals_nil⟩
  | getEModeCategoryCollateralBitmap id =>
    exact ⟨getEModeCategoryCollateralBitmapFn, member 61 rfl, rfl, member_serves (outs := [_]) A rfl rfl (fun e => fits_num)
      (fun e a0 hF => slot_number hF (b := cd 4) (p := 0x37) (by decide +kernel) a0)
      fun e h => vals_cons (low'_low.trans (val_field' (b := 6) (n := 16) h)) vals_nil⟩
  | getIsEModeCategoryIsolated id =>
    exact ⟨getIsEModeCategoryIsolatedFn, member 48 rfl, rfl, member_serves (outs := [_]) A rfl rfl (fun e => fits_num)
      (fun e a0 hF => slot_number hF (b := cd 4) (p := 0x37) (by decide +kernel) a0)
      fun e h => vals_cons (val_flag (val_field (b := 22) (n := 1) h)) vals_nil⟩
  | getEModeCategoryCollateralConfig id =>
    exact ⟨getEModeCategoryCollateralConfigFn, member 41 rfl, rfl, member_serves (outs := [_, _, _]) A rfl rfl
      (fun e => fits_num) (fun e a0 hF => slot_number hF (b := cd 4) (p := 0x37) (by decide +kernel) a0)
      fun e h => vals_cons (low_low'.trans (val_low (n := 2) h)) <|
        vals_cons (low_low.trans (val_field' (b := 2) (n := 2) h)) <|
        vals_cons (low_low.trans (val_field' (b := 4) (n := 2) h)) vals_nil⟩
  | isApprovedPositionManager user manager =>
    refine ⟨isApprovedPositionManagerFn, member 44 rfl, rfl, has_of_args A, fun static state substate whole e _ small => ?_⟩
    have a0 : (cd 4).eval M e = user.toU256 := args_word A 0 rfl
    have a1 : (cd 0x24).eval M e = manager.toU256 := args_word A 1 rfl
    have f0 := fits_address a0
    have f1 := fits_address a1
    have hF := holds_cons f0 (holds_cons f1 holds_nil)
    show Does _ static M state substate whole e isApprovedPositionManagerTree ⟨w, #[], []⟩
      (.finish w #[] (encodeArgs (words [boolWord (w.Manages user manager)])))
    refine .no (args_long A small rfl) <| .yes f0 <| .yes f1 <| .read fun h => .finish rfl rfl ?_
    have at_ : (W.hash2 (low B160 (cd 0x24)) (.hash2 (low B160 (cd 4)) (.lit 0x3c))).eval M e = managerSlot user manager := by
      rw [W.like_sound hF (b := .hash2 (cd 0x24) (.hash2 (cd 4) (.lit 0x3c))) (by decide +kernel)]
      show keccak (wordBytes ((cd 0x24).eval M e) ++ wordBytes ((W.hash2 (cd 4) (.lit 0x3c)).eval M e)) = _
      rw [val_slot a0, a1]
      rfl
    have h : (W.var 0).eval M e = w.storage (managerSlot user manager) := h.trans (congrArg w.storage at_)
    exact answer_bytes (ws := [_]) (vals_cons (val_flag (val_low' (n := 1) h)) vals_nil)
  | getEModeCategoryData id => exact absurd rfl (h1 id)
  | getEModeCategoryLabel id => exact absurd rfl (h2 id)
  | getReservesList => exact absurd rfl h3
  | _ => cases hn

end AaveV3EthereumVerify.Proofs.Pool
