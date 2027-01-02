import AaveV3EthereumVerify.Proofs.Pool.Getters
import AaveV3EthereumVerify.Proofs.Pool.Writes

/-!
# F-22: the functions of the pool configurator that write one word (`AaveV3EthereumVerify.Proofs.Pool.Configuration`)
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

/-! ## Members of packed words -/

/-- Multiplication by a power of 2 is a shift. -/
theorem mul_shift (x : U256) {d n : Nat} (hd : d = 2 ^ n) (hn : n < 256) : x * BitVec.ofNat 256 d = x <<< n := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hd,
    ofNat_toNat (Nat.pow_lt_pow_right (by decide) hn)]

/-- What the code writes to set one member of a packed word. -/
theorem setField_code (x v : U256) {b n d m : Nat} {keep : U256} (hd : d = 2 ^ (8 * b)) (hb : 8 * b < 256)
    (hm : m = 2 ^ (8 * n) - 1) (hk : ~~~(byteMask n <<< (8 * b)) = keep) :
    setField x b n v = (x &&& keep) ||| ((v &&& BitVec.ofNat 256 m) * BitVec.ofNat 256 d) := by
  rw [mul_shift _ hd hb, hm, ← hk]
  rfl

/-- The member at the low end. -/
theorem setField_low (x v : U256) {n m : Nat} {keep : U256} (hm : m = 2 ^ (8 * n) - 1)
    (hk : ~~~(byteMask n) = keep) : setField x 0 n v = (x &&& keep) ||| (v &&& BitVec.ofNat 256 m) := by
  unfold setField
  rw [Nat.mul_zero, BitVec.shiftLeft_zero, BitVec.shiftLeft_zero, hm, hk]
  rfl

theorem bool_cut (b : Bool) : boolWord b &&& BitVec.ofNat 256 0xff = boolWord b := by cases b <;> decide

/-! ## The shared steps -/

/-- The end of a guarded function that sets one member of a packed word. -/
theorem does_set {i : Nat} {slot v : W} {key value : U256} {byte bytes : Nat} (may : M.isStatic = true → static)
    (hs : slot.eval M e = key)
    (hv : e.w i = c.w.storage key → v.eval M e = setField (c.w.storage key) byte bytes value) :
    Does K static M state substate whole e
      (.read (.sload slot) i <| .sstore slot v <| .tstore G (.lit 0) <| .stop []) c
      (.finish (c.w.storeField key byte bytes value).leave c.logs .empty) := by
  refine .read fun h => .sstore may <| .tstore may ?_
  have h : e.w i = c.w.storage key := h.trans (congrArg c.w.storage hs)
  rw [guard_slot, hs, hv h]
  exact .finish rfl rfl rfl

/-- The category 0 is refused. -/
theorem does_nonzero {next : Tree} {id : BitVec 8} {script : Script} (a0 : (cd 4).eval M e = numWord id)
    (go : id ≠ 0 → Does K static M state substate whole e next c script) :
    Does K static M state substate whole e (.branch (.bin .sub (.lit 0) (low 0xff (cd 4))) next (error 0x92842113)) c
      (if id = 0 then .revert (some EMODE_CATEGORY_RESERVED) else script) := by
  have cut : (low 0xff (cd 4)).eval M e = numWord id := by
    show BitVec.ofNat 256 0xff &&& (cd 4).eval M e = _
    rw [a0, BitVec.and_comm]
    exact mask_num (by decide) rfl id
  refine .branch (fun yes => ?_) fun no => ?_
  · have yes : (0 : U256) - (low 0xff (cd 4)).eval M e ≠ 0 := yes
    have some : id ≠ 0 := fun zero => yes (by rw [cut, zero]; rfl)
    rw [ite_eq_right some]
    exact go some
  · have no : (0 : U256) - (low 0xff (cd 4)).eval M e = 0 := no
    have zero : id = 0 := by
      have same := Classical.not_not.mp (mt sub_ne_zero.mpr (not_not_intro no))
      rw [cut] at same
      refine BitVec.eq_of_toNat_eq ?_
      have := congrArg BitVec.toNat same
      have wide : (numWord id).toNat = id.toNat := by
        show (id.setWidth 256).toNat = _
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans id.isLt (by decide))]
      rw [wide] at this
      exact this.symm
    rw [ite_eq_left zero]
    exact .reverts (error_bytes (by decide))

/-- The slot of a member of a category. -/
theorem slot_category (hF : F.Hold M e) {a : W} {n : Nat} {id : BitVec 8} (a0 : (cd 4).eval M e = numWord id)
    (h : a.like F (plus n (.hash2 (cd 4) (.lit 0x37))) = true) :
    a.eval M e = categorySlot id + BitVec.ofNat 256 n := slot_number_plus hF h a0

theorem slot_category0 (hF : F.Hold M e) {a : W} {id : BitVec 8} (a0 : (cd 4).eval M e = numWord id)
    (h : a.like F (.hash2 (cd 4) (.lit 0x37)) = true) : a.eval M e = categorySlot id + 0 :=
  (slot_number hF h a0).trans (BitVec.add_zero _).symm

/-! ## The six functions -/

theorem setConfiguration_serves {asset : Address} {configuration : U256}
    (A : Args M.calldata 0xf51e435b [asset.toU256, configuration]) (flag : (w.transient GUARD_SLOT).toNat ≤ 1) :
    setConfigurationFn.Serves ⟨.setConfiguration asset configuration, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford id
  have a0 : (cd 4).eval M e = asset.toU256 := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = configuration := args_word A 1 rfl
  have f0 := fits_address a0
  have hF := holds_cons f0 holds_nil
  have size : (W.bin .slt (plus 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdc size)
      (.lit 0x20)).eval M e = 0 := by
    have h1 : 4 + 32 * 2 ≤ M.calldata.size := A.size
    have h2 := small.calldata
    have h3 : ((plus 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdc size).eval M e).toNat =
        M.calldata.size - 36 := by
      show (BitVec.ofNat 256 _ + BitVec.ofNat 256 M.calldata.size : U256).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    refine ite_eq_right ?_
    rw [toSigned_of_lt (by rw [h3]; omega), h3, toSigned_of_lt (by rw [W.eval_lit, ofNat_toNat (by omega)]; omega),
      W.eval_lit, ofNat_toNat (by omega)]
    omega
  show Does _ static M state substate whole e setConfigurationTree ⟨w, #[], []⟩
    (configuring M w fun w =>
      if asset.toU256 = 0 then .revert (some ZERO_ADDRESS_NOT_VALID)
      else if w.Listed asset then .finish (w.store (reserveSlot asset) configuration).leave #[] .empty
      else .revert (some ASSET_NOT_LISTED))
  refine .no (args_long A small rfl) <| .yes f0 <| .no size <| does_configuring small may flag fun done => ?_
  have cut : (low' (cd 4) B160).eval M e = asset.toU256 := by
    show (cd 4).eval M e &&& BitVec.ofNat 256 B160 = _
    rw [a0, mask_address]
  refine .branch (fun some => ?_) fun none => ?_
  · rw [ite_eq_right fun zero => some (cut.trans zero)]
    have at_ : (W.hash2 (low' (cd 4) B160) (.lit 0x34)).eval M e = reserveSlot asset := val_slot cut
    have write : Does (fun _ _ => False) static M state substate whole e
        (.sstore (.hash2 (low' (cd 4) B160) (.lit 0x34)) (cd 0x24) <| .tstore G (.lit 0) <| .stop [])
        ⟨w.enter, #[], done⟩ (.finish (w.enter.store (reserveSlot asset) configuration).leave #[] .empty) := by
      refine .sstore may <| .tstore may ?_
      rw [guard_slot, at_, a1]
      exact .finish rfl rfl rfl
    exact does_listed (c := ⟨w.enter, #[], done⟩) hF (by decide +kernel) a0 write write (.reverts (error_bytes (by decide)))
  · rw [ite_eq_left (cut.symm.trans none)]
    exact .reverts (error_bytes (by decide))

theorem updatePremium_serves {premium : BitVec 128} (A : Args M.calldata 0x9c1d5f00 [numWord premium])
    (flag : (w.transient GUARD_SLOT).toNat ≤ 1) :
    updateFlashloanPremiumFn.Serves ⟨.updateFlashloanPremium premium, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford id
  have a0 : (cd 4).eval M e = numWord premium := args_word A 0 rfl
  show Does _ static M state substate whole e updateFlashloanPremiumTree ⟨w, #[], []⟩
    (configuring M w fun w => .finish (w.storeField PREMIUM_SLOT 0 16 (numWord premium)).leave #[] .empty)
  refine .no (args_long A small rfl) <| .yes (fits_num a0) <| does_configuring small may flag fun done =>
    does_set (c := ⟨w.enter, #[], done⟩) may rfl fun h => ?_
  rw [setField_half, ← a0, ← h]
  rfl

theorem collateralBitmap_serves {id : BitVec 8} {bitmap : BitVec 128}
    (A : Args M.calldata 0x92380ecb [numWord id, numWord bitmap]) (flag : (w.transient GUARD_SLOT).toNat ≤ 1) :
    configureEModeCategoryCollateralBitmapFn.Serves ⟨.configureEModeCategoryCollateralBitmap id bitmap, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford fun h => h
  have a0 : (cd 4).eval M e = numWord id := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = numWord bitmap := args_word A 1 rfl
  have f0 : (fits (cd 4) 0xff).eval M e ≠ 0 := fits_num a0
  have hF := holds_cons f0 holds_nil
  show Does _ static M state substate whole e configureEModeCategoryCollateralBitmapTree ⟨w, #[], []⟩
    (configuring M w fun w => if id = 0 then .revert (some EMODE_CATEGORY_RESERVED)
      else .finish (w.storeField (categorySlot id + 0) 6 16 (numWord bitmap)).leave #[] .empty)
  refine .no (args_long A small rfl) <| .yes f0 <| .yes (fits_num a1) <| does_configuring small may flag fun done =>
    does_nonzero a0 fun _ => does_set (c := ⟨w.enter, #[], done⟩) may (slot_category0 hF a0 (by decide +kernel)) fun h => ?_
  rw [setField_code _ _ (keep := BitVec.ofNat 256 0xffffffffffffffffffff00000000000000000000000000000000ffffffffffff)
    (d := 0x1000000000000) (m := 0xffffffffffffffffffffffffffffffff) rfl (by decide) rfl (by decide),
    BitVec.or_comm, BitVec.and_comm (w.enter.storage _), ← a1, ← h]
  rfl

theorem borrowableBitmap_serves {id : BitVec 8} {bitmap : BitVec 128}
    (A : Args M.calldata 0xff72158a [numWord id, numWord bitmap]) (flag : (w.transient GUARD_SLOT).toNat ≤ 1) :
    configureEModeCategoryBorrowableBitmapFn.Serves ⟨.configureEModeCategoryBorrowableBitmap id bitmap, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford fun h => h
  have a0 : (cd 4).eval M e = numWord id := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = numWord bitmap := args_word A 1 rfl
  have f0 : (fits (cd 4) 0xff).eval M e ≠ 0 := fits_num a0
  have hF := holds_cons f0 holds_nil
  show Does _ static M state substate whole e configureEModeCategoryBorrowableBitmapTree ⟨w, #[], []⟩
    (configuring M w fun w => if id = 0 then .revert (some EMODE_CATEGORY_RESERVED)
      else .finish (w.storeField (categorySlot id + 2) 0 16 (numWord bitmap)).leave #[] .empty)
  refine .no (args_long A small rfl) <| .yes f0 <| .yes (fits_num a1) <| does_configuring small may flag fun done =>
    does_nonzero a0 fun _ => does_set (c := ⟨w.enter, #[], done⟩) may (slot_category hF a0 (by decide +kernel)) fun h => ?_
  rw [setField_half, ← a1, ← h]
  rfl

theorem ltvzeroBitmap_serves {id : BitVec 8} {bitmap : BitVec 128}
    (A : Args M.calldata 0x10870f75 [numWord id, numWord bitmap]) (flag : (w.transient GUARD_SLOT).toNat ≤ 1) :
    configureEModeCategoryLtvzeroBitmapFn.Serves ⟨.configureEModeCategoryLtvzeroBitmap id bitmap, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford fun h => h
  have a0 : (cd 4).eval M e = numWord id := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = numWord bitmap := args_word A 1 rfl
  have f0 : (fits (cd 4) 0xff).eval M e ≠ 0 := fits_num a0
  have hF := holds_cons f0 holds_nil
  show Does _ static M state substate whole e configureEModeCategoryLtvzeroBitmapTree ⟨w, #[], []⟩
    (configuring M w fun w => if id = 0 then .revert (some EMODE_CATEGORY_RESERVED)
      else .finish (w.storeField (categorySlot id + 2) 16 16 (numWord bitmap)).leave #[] .empty)
  refine .no (args_long A small rfl) <| .yes f0 <| .yes (fits_num a1) <| does_configuring small may flag fun done =>
    does_nonzero a0 fun _ => does_set (c := ⟨w.enter, #[], done⟩) may (slot_category hF a0 (by decide +kernel)) fun h => ?_
  rw [setField_code _ _ (keep := BitVec.ofNat 256 0xffffffffffffffffffffffffffffffff)
    (d := 0x100000000000000000000000000000000) (m := 0xffffffffffffffffffffffffffffffff) rfl (by decide) rfl (by decide),
    BitVec.mul_comm, ← a1, ← h]
  rfl

theorem isolated_serves {id : BitVec 8} {isolated : Bool}
    (A : Args M.calldata 0xad57f436 [numWord id, boolWord isolated]) (clear : (w.transient GUARD_SLOT).toNat ≤ 1) :
    configureEModeCategoryIsolatedFn.Serves ⟨.configureEModeCategoryIsolated id isolated, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford fun h => h
  have a0 : (cd 4).eval M e = numWord id := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = boolWord isolated := args_word A 1 rfl
  have f0 : (fits (cd 4) 0xff).eval M e ≠ 0 := fits_num a0
  have hF := holds_cons f0 holds_nil
  have bit : (flag (cd 0x24)).eval M e = boolWord isolated := by
    show isZero (isZero ((cd 0x24).eval M e)) = _
    rw [a1, bool_word]
  show Does _ static M state substate whole e configureEModeCategoryIsolatedTree ⟨w, #[], []⟩
    (configuring M w fun w => if id = 0 then .revert (some EMODE_CATEGORY_RESERVED)
      else .finish (w.storeField (categorySlot id + 0) 22 1 (boolWord isolated)).leave #[] .empty)
  refine .no (args_long A small rfl) <| .yes f0 <| .yes (isBool_bool a1) <| does_configuring small may clear fun done =>
    does_nonzero a0 fun _ => does_set (c := ⟨w.enter, #[], done⟩) may (slot_category0 hF a0 (by decide +kernel)) fun h => ?_
  rw [setField_code _ _ (keep := BitVec.ofNat 256 0xffffffffffffffffff00ffffffffffffffffffffffffffffffffffffffffffff)
    (d := 0x100000000000000000000000000000000000000000000) (m := 0xff) rfl (by decide) rfl (by decide),
    BitVec.or_comm, BitVec.and_comm (w.enter.storage _), bool_cut, ← bit, ← h]
  rfl

/-- Each request of F-22 but for `configureEModeCategory` is served by a function without a loop. -/
theorem configuration_serves {request : Request} (hn : request.call.requirement = 22)
    (wf : WellFormed request M w)
    (other : ∀ id ltv threshold bonus isolated label,
      request.call ≠ .configureEModeCategory id ltv threshold bonus isolated label) :
    ∃ f ∈ FUNCTIONS, f.straight = true ∧ f.Serves request M w := by
  obtain ⟨call, label⟩ := request
  cases call with
  | setConfiguration _ _ =>
    exact ⟨setConfigurationFn, member 24 rfl, rfl, setConfiguration_serves wf.decodes (flag_of wf (has_of_args wf.decodes))⟩
  | updateFlashloanPremium _ =>
    exact ⟨updateFlashloanPremiumFn, member 25 rfl, rfl, updatePremium_serves wf.decodes (flag_of wf (has_of_args wf.decodes))⟩
  | configureEModeCategory _ _ _ _ _ _ => exact absurd rfl (other _ _ _ _ _ _)
  | configureEModeCategoryCollateralBitmap _ _ =>
    exact ⟨configureEModeCategoryCollateralBitmapFn, member 27 rfl, rfl,
      collateralBitmap_serves wf.decodes (flag_of wf (has_of_args wf.decodes))⟩
  | configureEModeCategoryBorrowableBitmap _ _ =>
    exact ⟨configureEModeCategoryBorrowableBitmapFn, member 28 rfl, rfl,
      borrowableBitmap_serves wf.decodes (flag_of wf (has_of_args wf.decodes))⟩
  | configureEModeCategoryLtvzeroBitmap _ _ =>
    exact ⟨configureEModeCategoryLtvzeroBitmapFn, member 29 rfl, rfl,
      ltvzeroBitmap_serves wf.decodes (flag_of wf (has_of_args wf.decodes))⟩
  | configureEModeCategoryIsolated _ _ =>
    exact ⟨configureEModeCategoryIsolatedFn, member 30 rfl, rfl,
      isolated_serves wf.decodes (flag_of wf (has_of_args wf.decodes))⟩
  | view v => cases v <;> cases hn
  | _ => cases hn

end AaveV3EthereumVerify.Proofs.Pool
