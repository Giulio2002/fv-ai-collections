import AaveV3EthereumVerify.Proofs.Pool.Serves

/-!
# F-9, F-10 and F-12: `finalizeTransfer`, `borrow` and `liquidationCall` (`AaveV3EthereumVerify.Proofs.Pool.Positions`)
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

variable {M : Msg} {label : ByteArray} {w : World}

/-! ## F-9 -/

theorem finalizeTransfer_serves {asset sender recipient : Address} {amount before : U256}
    (A : Args M.calldata 0x12772993 [asset.toU256, sender.toU256, recipient.toU256, amount, before])
    (flag : (w.transient GUARD_SLOT).toNat ≤ 1) :
    finalizeTransferFn.Serves ⟨.finalizeTransfer asset sender recipient amount before, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford id
  have a0 : (cd 4).eval M e = asset.toU256 := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = sender.toU256 := args_word A 1 rfl
  have a2 : (cd 0x44).eval M e = recipient.toU256 := args_word A 2 rfl
  have a3 : (cd 0x64).eval M e = amount := args_word A 3 rfl
  have a4 : (cd 0x84).eval M e = before := args_word A 4 rfl
  have f0 := fits_address a0
  have f1 := fits_address a1
  have f2 := fits_address a2
  have hF := holds_cons f0 (holds_cons f1 (holds_cons f2 holds_nil))
  show Does _ static M state substate whole e finalizeTransferTree ⟨w, #[], []⟩
    (guarded w fun w => if w.aToken asset = M.caller.toU256 then
        askProvider w GET_PRICE_ORACLE fun oracle =>
          library w SUPPLY_LOGIC 0x8a5dadd1
            (words [RESERVES, RESERVES_LIST, EMODE_CATEGORIES, USERS_CONFIG, asset.toU256,
              sender.toU256, recipient.toU256, amount, before, oracle.toU256, w.eMode sender])
            (closing #[])
      else .revert (some CALLER_NOT_A_TOKEN))
  refine .no (args_long A small rfl) <| .yes f0 <| .yes f1 <| .yes f2 <| does_guarded may flag <| .read fun h1 => ?_
  have h1 : e.w 1 = w.enter.storage (reserveSlot asset + 4) :=
    h1.trans (congrArg w.enter.storage (slot_plus hF (by decide +kernel) a0))
  have token : (low' (.var 1) B160).eval M e = w.enter.aToken asset := val_low h1
  have iff : (W.bin .eq caller (low' (.var 1) B160)).eval M e ≠ 0 ↔ w.enter.aToken asset = M.caller.toU256 := by
    rw [← W.true_iff, ← token]
    exact eq_comm
  refine .branch (fun yes => ?_) fun no => ?_
  · rw [ite_eq_left (iff.mp yes)]
    refine does_askProvider small input_priceOracle fun oracle done ho => .read fun h => ?_
    have h : e.w 4 = w.enter.storage (addrMappingSlot USERS_EMODE sender) :=
      h.trans (congrArg w.enter.storage (slot_eq hF (by decide +kernel) a1))
    exact does_lastCall (c := ⟨w.enter, #[], done⟩) (want := [.lit 0x34, .lit 0x36, .lit 0x37, .lit 0x35, cd 4, cd 0x24,
      cd 0x44, cd 0x64, cd 0x84, .rload 0 (.lit 0), low' (.var 4) 0xff]) small may
      (holds_cons (fits_address ho) hF) (by decide) (by decide +kernel) <| vals_cons rfl <| vals_cons rfl <|
      vals_cons rfl <| vals_cons rfl <| vals_cons a0 <| vals_cons a1 <| vals_cons a2 <| vals_cons a3 <|
      vals_cons a4 <| vals_cons ho <| vals_cons (val_eMode h) vals_nil
  · rw [ite_eq_right fun yes => iff.mpr yes no]
    exact .reverts (error_bytes (by decide))

theorem serves_9 : Serves 9 := by
  rintro ⟨call, label⟩ M w _ hn wf
  cases call with
  | finalizeTransfer _ _ _ _ _ =>
    exact ⟨finalizeTransferFn, member 9 rfl, rfl,
      finalizeTransfer_serves wf.decodes (flag_of wf (has_of_args wf.decodes))⟩
  | view v => cases v <;> cases hn
  | _ => cases hn

theorem f9_finalize_transfer : AavePoolEthImpl.f9_finalize_transfer := implements_of_serves serves_9

theorem f9_finalize_transfer_complete : AavePoolEthImpl.f9_finalize_transfer_complete := completes_of_serves serves_9

/-! ## F-10 -/

theorem borrow_serves {asset onBehalfOf : Address} {amount mode : U256} {referral : BitVec 16}
    (A : Args M.calldata 0xa415bcad [asset.toU256, amount, mode, numWord referral, onBehalfOf.toU256])
    (flag : (w.transient GUARD_SLOT).toNat ≤ 1) :
    borrowFn.Serves ⟨.borrow asset amount mode referral onBehalfOf, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford id
  have a0 : (cd 4).eval M e = asset.toU256 := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = amount := args_word A 1 rfl
  have a2 : (cd 0x44).eval M e = mode := args_word A 2 rfl
  have a3 : (cd 0x64).eval M e = numWord referral := args_word A 3 rfl
  have a4 : (cd 0x84).eval M e = onBehalfOf.toU256 := args_word A 4 rfl
  have f0 := fits_address a0
  have f3 : (fits (cd 0x64) 0xffff).eval M e ≠ 0 := fits_num a3
  have f4 := fits_address a4
  have hF := holds_cons f0 (holds_cons f3 (holds_cons f4 holds_nil))
  show Does _ static M state substate whole e borrowTree ⟨w, #[], []⟩
    (guarded w fun w => checkingMode mode (some (panic 0x21)) <| askProvider w GET_PRICE_ORACLE fun oracle =>
      if mode.toNat ≤ 2 then
        library w BORROW_LOGIC 0x1e6473f9
          (words [RESERVES, RESERVES_LIST, EMODE_CATEGORIES, userConfigSlot onBehalfOf, asset.toU256,
            M.caller.toU256, onBehalfOf.toU256, STRATEGY.toU256, amount, mode, numWord referral,
            boolWord true, oracle.toU256, w.eMode onBehalfOf])
          (closing #[])
      else .revert (some (panic 0x21)))
  refine .no (args_long A small rfl) <| .yes f0 <| .yes f3 <| .yes f4 <| does_guarded may flag <|
    does_checkingMode a2 (fun _ h => (Option.some.inj h).symm) fun fine =>
    does_askProvider small input_priceOracle fun oracle done ho => ?_
  rw [ite_eq_left fine]
  refine .read fun h => ?_
  have h : e.w 3 = w.enter.storage (addrMappingSlot USERS_EMODE onBehalfOf) :=
    h.trans (congrArg w.enter.storage (slot_eq hF (by decide +kernel) a4))
  exact does_lastCall (c := ⟨w.enter, #[], done⟩) (want := [.lit 0x34, .lit 0x36, .lit 0x37,
    .hash2 (cd 0x84) (.lit 0x35), cd 4, caller, cd 0x84, .lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb, cd 0x24,
    cd 0x44, cd 0x64, .lit 1, .rload 0 (.lit 0), low' (.var 3) 0xff]) small may
    (holds_cons (fits_address ho) hF) (by decide) (by decide +kernel) <| vals_cons rfl <| vals_cons rfl <|
    vals_cons rfl <| vals_cons (val_slot a4) <| vals_cons a0 <| vals_cons rfl <| vals_cons a4 <|
    vals_cons val_strategy <| vals_cons a1 <| vals_cons a2 <| vals_cons a3 <| vals_cons rfl <| vals_cons ho <|
    vals_cons (val_eMode h) vals_nil

theorem serves_10 : Serves 10 := by
  rintro ⟨call, label⟩ M w _ hn wf
  cases call with
  | borrow _ _ _ _ _ =>
    exact ⟨borrowFn, member 4 rfl, rfl, borrow_serves wf.decodes (flag_of wf (has_of_args wf.decodes))⟩
  | view v => cases v <;> cases hn
  | _ => cases hn

theorem f10_borrow : AavePoolEthImpl.f10_borrow := implements_of_serves serves_10

theorem f10_borrow_complete : AavePoolEthImpl.f10_borrow_complete := completes_of_serves serves_10

/-! ## F-12 -/

theorem liquidationCall_serves {collateral debt borrower : Address} {debtToCover : U256} {receiveAToken : Bool}
    (A : Args M.calldata 0x00a718a9 [collateral.toU256, debt.toU256, borrower.toU256, debtToCover,
      boolWord receiveAToken]) (flag : (w.transient GUARD_SLOT).toNat ≤ 1) :
    liquidationCallFn.Serves ⟨.liquidationCall collateral debt borrower debtToCover receiveAToken, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford id
  have a0 : (cd 4).eval M e = collateral.toU256 := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = debt.toU256 := args_word A 1 rfl
  have a2 : (cd 0x44).eval M e = borrower.toU256 := args_word A 2 rfl
  have a3 : (cd 0x64).eval M e = debtToCover := args_word A 3 rfl
  have a4 : (cd 0x84).eval M e = boolWord receiveAToken := args_word A 4 rfl
  have f0 := fits_address a0
  have f1 := fits_address a1
  have f2 := fits_address a2
  have f4 := isBool_bool a4
  have hF := holds_cons f0 (holds_cons f1 (holds_cons f2 (holds_cons f4 holds_nil)))
  show Does _ static M state substate whole e liquidationCallTree ⟨w, #[], []⟩
    (guarded w fun w => askProvider w GET_PRICE_ORACLE fun oracle =>
      library w LIQUIDATION_LOGIC 0x83c1087d
        (words [RESERVES, RESERVES_LIST, USERS_CONFIG, EMODE_CATEGORIES, M.caller.toU256, debtToCover,
          collateral.toU256, debt.toU256, borrower.toU256, boolWord receiveAToken, oracle.toU256,
          w.eMode borrower, STRATEGY.toU256])
        (closing #[]))
  refine .no (args_long A small rfl) <| .yes f0 <| .yes f1 <| .yes f2 <| .yes f4 <| does_guarded may flag <|
    does_askProvider small input_priceOracle fun oracle done ho => .read fun h => ?_
  have h : e.w 3 = w.enter.storage (addrMappingSlot USERS_EMODE borrower) :=
    h.trans (congrArg w.enter.storage (slot_eq hF (by decide +kernel) a2))
  exact does_lastCall (c := ⟨w.enter, #[], done⟩) (want := [.lit 0x34, .lit 0x36, .lit 0x35, .lit 0x37, caller,
    cd 0x64, cd 4, cd 0x24, cd 0x44, cd 0x84, .rload 0 (.lit 0), low' (.var 3) 0xff,
    .lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb]) small may (holds_cons (fits_address ho) hF) (by decide)
    (by decide +kernel) <| vals_cons rfl <| vals_cons rfl <| vals_cons rfl <| vals_cons rfl <| vals_cons rfl <|
    vals_cons a3 <| vals_cons a0 <| vals_cons a1 <| vals_cons a2 <| vals_cons a4 <| vals_cons ho <|
    vals_cons (val_eMode h) <| vals_cons val_strategy vals_nil

theorem serves_12 : Serves 12 := by
  rintro ⟨call, label⟩ M w _ hn wf
  cases call with
  | liquidationCall _ _ _ _ _ =>
    exact ⟨liquidationCallFn, member 8 rfl, rfl,
      liquidationCall_serves wf.decodes (flag_of wf (has_of_args wf.decodes))⟩
  | view v => cases v <;> cases hn
  | _ => cases hn

theorem f12_liquidation_call : AavePoolEthImpl.f12_liquidation_call := implements_of_serves serves_12

theorem f12_liquidation_call_complete : AavePoolEthImpl.f12_liquidation_call_complete := completes_of_serves serves_12

end AaveV3EthereumVerify.Proofs.Pool
