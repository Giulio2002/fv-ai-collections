import AaveV3EthereumVerify.Proofs.Pool.Serves

/-!
# F-13 and F-14: the collateral flag and the eMode of a user (`AaveV3EthereumVerify.Proofs.Pool.UserSettings`)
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

/-! ## F-13 -/

/-- `executeUseReserveAsCollateral`, from the question for the price oracle on. `u` is the word of the user. -/
theorem does_settingCollateral {j k j' m l n : Nat} {input : List Piece} {slot u : W} {asset user : Address}
    {use : Bool} (small : Small M e) (may : M.isStatic = true → static) (hF : F.Hold M e)
    (a0 : (cd 4).eval M e = asset.toU256) (a1 : (cd 0x24).eval M e = boolWord use) (hu : u.eval M e = user.toU256)
    (logs : c.logs = #[]) (hs : slot.like F (.hash2 u (.lit 0x38)) = true)
    (hi : sameInput ((fits (.rload k (.lit 0)) B160, true) :: F) 0xd2309641 [.lit 0x34, .lit 0x36, .lit 0x37,
      .hash2 u (.lit 0x35), u, cd 4, cd 0x24, .rload k (.lit 0), low' (.var m) 0xff] input = true) :
    Does K static M state substate whole e
      (.call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0xfca513a8] j k <|
        .branch (.var j) (refuse (.bin .slt (.rsize k) (.lit 0x20)) <| need (fits (.rload k (.lit 0)) B160) <|
          .read (.sload slot) m <| .read (.codesize (.lit 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564)) l <|
          need (.var l) <| .call .delegatecall (.lit 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564) input j' n <|
          .branch (.var j') (.tstore G (.lit 0) <| .stop []) (passOn n)) <| passOn k) c
      (settingCollateral c.w asset use user) := by
  refine does_askProvider small input_priceOracle fun oracle done ho => .read fun h => ?_
  have h : e.w m = c.w.storage (addrMappingSlot USERS_EMODE user) :=
    h.trans (congrArg c.w.storage (slot_eq hF hs hu))
  rw [← logs]
  exact does_lastCall (c := ⟨c.w, c.logs, done⟩) small may (holds_cons (fits_address ho) hF) (by decide) hi <|
    vals_cons rfl <| vals_cons rfl <| vals_cons rfl <| vals_cons (val_slot hu) <| vals_cons hu <| vals_cons a0 <|
    vals_cons a1 <| vals_cons ho <| vals_cons (val_eMode h) vals_nil

theorem collateral_serves {asset : Address} {use : Bool}
    (A : Args M.calldata 0x5a3b74b9 [asset.toU256, boolWord use]) (flag : (w.transient GUARD_SLOT).toNat ≤ 1) :
    setUserUseReserveAsCollateralFn.Serves ⟨.setUserUseReserveAsCollateral asset use, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford id
  have a0 : (cd 4).eval M e = asset.toU256 := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = boolWord use := args_word A 1 rfl
  have f0 := fits_address a0
  have f1 := isBool_bool a1
  have hF := holds_cons f0 (holds_cons f1 holds_nil)
  show Does _ static M state substate whole e setUserUseReserveAsCollateralTree ⟨w, #[], []⟩
    (guarded w fun w => settingCollateral w asset use M.caller)
  exact .no (args_long A small rfl) <| .yes f0 <| .yes f1 <| does_guarded may flag <|
    does_settingCollateral (c := ⟨w.enter, #[], []⟩) (u := caller) small may hF a0 a1 rfl rfl (by decide +kernel)
      (by decide +kernel)

theorem collateralOnBehalfOf_serves {asset user : Address} {use : Bool}
    (A : Args M.calldata 0x972b35fa [asset.toU256, boolWord use, user.toU256])
    (flag : (w.transient GUARD_SLOT).toNat ≤ 1) :
    setUserUseReserveAsCollateralOnBehalfOfFn.Serves
      ⟨.setUserUseReserveAsCollateralOnBehalfOf asset use user, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford id
  have a0 : (cd 4).eval M e = asset.toU256 := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = boolWord use := args_word A 1 rfl
  have a2 : (cd 0x44).eval M e = user.toU256 := args_word A 2 rfl
  have f0 := fits_address a0
  have f1 := isBool_bool a1
  have f2 := fits_address a2
  have hF := holds_cons f0 (holds_cons f1 (holds_cons f2 holds_nil))
  show Does _ static M state substate whole e setUserUseReserveAsCollateralOnBehalfOfTree ⟨w, #[], []⟩
    (guarded w fun w => managing M w user (settingCollateral w asset use user))
  exact .no (args_long A small rfl) <| .yes f0 <| .yes f1 <| .yes f2 <| does_guarded may flag <|
    does_managing (c := ⟨w.enter, #[], []⟩) (u := cd 0x44) hF (by decide +kernel) a2 <|
    does_settingCollateral (c := ⟨w.enter, #[], []⟩) (u := cd 0x44) small may hF a0 a1 a2 rfl (by decide +kernel)
      (by decide +kernel)

theorem serves_13 : Serves 13 := by
  rintro ⟨call, label⟩ M w _ hn wf
  cases call with
  | setUserUseReserveAsCollateral _ _ =>
    exact ⟨setUserUseReserveAsCollateralFn, member 10 rfl, rfl,
      collateral_serves wf.decodes (flag_of wf (has_of_args wf.decodes))⟩
  | setUserUseReserveAsCollateralOnBehalfOf _ _ _ =>
    exact ⟨setUserUseReserveAsCollateralOnBehalfOfFn, member 11 rfl, rfl,
      collateralOnBehalfOf_serves wf.decodes (flag_of wf (has_of_args wf.decodes))⟩
  | view v => cases v <;> cases hn
  | _ => cases hn

theorem f13_collateral_flag : AavePoolEthImpl.f13_collateral_flag := implements_of_serves serves_13

theorem f13_collateral_flag_complete : AavePoolEthImpl.f13_collateral_flag_complete := completes_of_serves serves_13

/-! ## F-14 -/

/-- `executeSetUserEMode`, from the question for the price oracle on. `u` is the word of the user. -/
theorem does_settingEMode {j k j' l n : Nat} {input : List Piece} {u : W} {id : BitVec 8} {user : Address}
    (small : Small M e) (may : M.isStatic = true → static) (hF : F.Hold M e) (a0 : (cd 4).eval M e = numWord id)
    (hu : u.eval M e = user.toU256) (logs : c.logs = #[])
    (hi : sameInput ((fits (.rload k (.lit 0)) B160, true) :: F) 0x1eb87a9c [.lit 0x34, .lit 0x36, .lit 0x37,
      .lit 0x38, .hash2 u (.lit 0x35), u, .rload k (.lit 0), cd 4] input = true) :
    Does K static M state substate whole e
      (.call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0xfca513a8] j k <|
        .branch (.var j) (refuse (.bin .slt (.rsize k) (.lit 0x20)) <| need (fits (.rload k (.lit 0)) B160) <|
          .read (.codesize (.lit 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564)) l <|
          need (.var l) <| .call .delegatecall (.lit 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564) input j' n <|
          .branch (.var j') (.tstore G (.lit 0) <| .stop []) (passOn n)) <| passOn k) c
      (settingEMode c.w id user) := by
  refine does_askProvider small input_priceOracle fun oracle done ho => ?_
  rw [← logs]
  exact does_lastCall (c := ⟨c.w, c.logs, done⟩) small may (holds_cons (fits_address ho) hF) (by decide) hi <|
    vals_cons rfl <| vals_cons rfl <| vals_cons rfl <| vals_cons rfl <| vals_cons (val_slot hu) <| vals_cons hu <|
    vals_cons ho <| vals_cons a0 vals_nil

theorem eMode_serves {id : BitVec 8} (A : Args M.calldata 0x28530a47 [numWord id])
    (flag : (w.transient GUARD_SLOT).toNat ≤ 1) : setUserEModeFn.Serves ⟨.setUserEMode id, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford (fun h => h)
  have a0 : (cd 4).eval M e = numWord id := args_word A 0 rfl
  have f0 : (fits (cd 4) 0xff).eval M e ≠ 0 := fits_num a0
  have hF := holds_cons f0 holds_nil
  show Does _ static M state substate whole e setUserEModeTree ⟨w, #[], []⟩
    (guarded w fun w => settingEMode w id M.caller)
  exact .no (args_long A small rfl) <| .yes f0 <| does_guarded may flag <|
    does_settingEMode (c := ⟨w.enter, #[], []⟩) (u := caller) small may hF a0 rfl rfl (by decide +kernel)

theorem eModeOnBehalfOf_serves {id : BitVec 8} {user : Address}
    (A : Args M.calldata 0x4ba06814 [numWord id, user.toU256]) (flag : (w.transient GUARD_SLOT).toNat ≤ 1) :
    setUserEModeOnBehalfOfFn.Serves ⟨.setUserEModeOnBehalfOf id user, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford (fun h => h)
  have a0 : (cd 4).eval M e = numWord id := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = user.toU256 := args_word A 1 rfl
  have f0 : (fits (cd 4) 0xff).eval M e ≠ 0 := fits_num a0
  have f1 := fits_address a1
  have hF := holds_cons f0 (holds_cons f1 holds_nil)
  show Does _ static M state substate whole e setUserEModeOnBehalfOfTree ⟨w, #[], []⟩
    (guarded w fun w => managing M w user (settingEMode w id user))
  exact .no (args_long A small rfl) <| .yes f0 <| .yes f1 <| does_guarded may flag <|
    does_managing (c := ⟨w.enter, #[], []⟩) (u := cd 0x24) hF (by decide +kernel) a1 <|
    does_settingEMode (c := ⟨w.enter, #[], []⟩) (u := cd 0x24) small may hF a0 a1 rfl (by decide +kernel)

theorem serves_14 : Serves 14 := by
  rintro ⟨call, label⟩ M w _ hn wf
  cases call with
  | setUserEMode _ =>
    exact ⟨setUserEModeFn, member 12 rfl, rfl, eMode_serves wf.decodes (flag_of wf (has_of_args wf.decodes))⟩
  | setUserEModeOnBehalfOf _ _ =>
    exact ⟨setUserEModeOnBehalfOfFn, member 13 rfl, rfl,
      eModeOnBehalfOf_serves wf.decodes (flag_of wf (has_of_args wf.decodes))⟩
  | view v => cases v <;> cases hn
  | _ => cases hn

theorem f14_user_emode : AavePoolEthImpl.f14_user_emode := implements_of_serves serves_14

theorem f14_user_emode_complete : AavePoolEthImpl.f14_user_emode_complete := completes_of_serves serves_14

end AaveV3EthereumVerify.Proofs.Pool
