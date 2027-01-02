import AaveV3EthereumVerify.Proofs.Pool.Serves

/-!
# F-7: `supply`, `deposit` and `supplyWithPermit` (`AaveV3EthereumVerify.Proofs.Pool.Supply`)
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
  {whole : Script} {e : Env} {c : Cfg} {F : Facts}

/-- `executeSupply`, from the read of the eMode on. -/
theorem does_supplying {i j k l : Nat} {input : List Piece} {slot : W} {asset onBehalfOf : Address} {amount : U256}
    {referral : BitVec 16} (small : Small M e) (may : M.isStatic = true → static) (hF : F.Hold M e)
    (a0 : (cd 4).eval M e = asset.toU256) (a1 : (cd 0x24).eval M e = amount)
    (a2 : (cd 0x44).eval M e = onBehalfOf.toU256) (a3 : (cd 0x64).eval M e = numWord referral)
    (hs : slot.like F (.hash2 (cd 0x44) (.lit 0x38)) = true)
    (hi : sameInput F 0x66656e4e [.lit 0x34, .lit 0x37, .hash2 (cd 0x44) (.lit 0x35), caller, cd 4,
      .lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb, cd 0x24, cd 0x44, cd 0x64, low' (.var i) 0xff] input = true) :
    Does K static M state substate whole e
      (.read (.sload slot) i <| .read (.codesize (.lit 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564)) j <|
        need (.var j) <| .call .delegatecall (.lit 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564) input l k <|
        .branch (.var l) (.tstore G (.lit 0) <| .stop []) (passOn k)) c
      (supplying M c.w c.logs asset amount onBehalfOf referral) := by
  refine .read fun h => ?_
  have h : e.w i = c.w.storage (addrMappingSlot USERS_EMODE onBehalfOf) :=
    h.trans (congrArg c.w.storage (slot_eq hF hs a2))
  exact does_library small (by decide) (sameInput_sound hF hi <| vals_cons rfl <| vals_cons rfl <|
    vals_cons (val_slot a2) <| vals_cons rfl <| vals_cons a0 <| vals_cons val_strategy <| vals_cons a1 <|
    vals_cons a2 <| vals_cons a3 <| vals_cons (val_eMode h) vals_nil) fun r done _ _ => does_closing may

/-- `asset.permit(caller, pool, ...)`, whose outcome does not matter. -/
theorem does_permitting {i j k : Nat} {asset : Address} {amount deadline r s : U256} {v : BitVec 8} {yes no : Tree}
    {rest : World → Array Log → Script} (hF : F.Hold M e) (a0 : (cd 4).eval M e = asset.toU256)
    (a1 : (cd 0x24).eval M e = amount) (a4 : (cd 0x84).eval M e = deadline) (a5 : (cd 0xa4).eval M e = numWord v)
    (a6 : (cd 0xc4).eval M e = r) (a7 : (cd 0xe4).eval M e = s)
    (hi : sameInput F 0xd505accf [caller, this, cd 0x24, cd 0x84, cd 0xa4, cd 0xc4, cd 0xe4]
      [head 0xd505accf, .word (low B160 caller), .word (low B160 this), .word (cd 0x24), .word (cd 0x84),
        .word (low 0xff (cd 0xa4)), .word (cd 0xc4), .word (cd 0xe4)] = true) (logs : c.logs = #[])
    (hy : ∀ (r : Reply) done, Does K static M state substate whole e yes ⟨r.world, r.logs, done⟩ (rest r.world r.logs))
    (hn : ∀ (r : Reply) done, Does K static M state substate whole e no ⟨r.world, r.logs, done⟩ (rest r.world r.logs)) :
    Does K static M state substate whole e
      (.read (.codesize (low' (cd 4) B160)) i <| need (.var i) <|
        .call .call (low' (cd 4) B160) [head 0xd505accf, .word (low B160 caller), .word (low B160 this),
          .word (cd 0x24), .word (cd 0x84), .word (low 0xff (cd 0xa4)), .word (cd 0xc4), .word (cd 0xe4)] j k <|
        .branch (.var j) yes no) c (permitting M c.w asset amount deadline v r s rest) := by
  have dst : toAddressMasked ((low' (cd 4) B160).eval M e) = asset := by
    show toAddressMasked ((cd 4).eval M e &&& BitVec.ofNat 256 B160) = asset
    rw [a0, mask_address, EthLib.Base.toAddressMasked_toU256]
  refine .read fun h => ?_
  have h : e.w i = codeSizeWord c.w.base asset := h.trans (congrArg (codeSizeWord c.w.base) dst)
  refine .branch (fun has => ?_) fun none => ?_
  · have has : HasCode c.w.base asset := codesize_iff.mp (h ▸ has)
    refine .call (by decide) rfl dst (sameInput_sound hF hi <| vals_cons rfl <| vals_cons rfl <| vals_cons a1 <|
      vals_cons a4 <| vals_cons a5 <| vals_cons a6 <| vals_cons a7 vals_nil) (fun _ => has) fun r done _ _ => ?_
    rw [logs, Array.empty_append]
    exact .branch (fun _ => hy r done) fun _ => hn r done
  · exact .noCode (by decide) fun has => codesize_iff.mpr has (h ▸ none)

theorem supply_serves {asset onBehalfOf : Address} {amount : U256} {referral : BitVec 16} {label : ByteArray} {w : World}
    (A : Args M.calldata 0x617ba037 [asset.toU256, amount, onBehalfOf.toU256, numWord referral])
    (flag : (w.transient GUARD_SLOT).toNat ≤ 1) :
    supplyFn.Serves ⟨.supply asset amount onBehalfOf referral, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford id
  have a0 : (cd 4).eval M e = asset.toU256 := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = amount := args_word A 1 rfl
  have a2 : (cd 0x44).eval M e = onBehalfOf.toU256 := args_word A 2 rfl
  have a3 : (cd 0x64).eval M e = numWord referral := args_word A 3 rfl
  have f0 := fits_address a0
  have f2 := fits_address a2
  have f3 : (fits (cd 0x64) 0xffff).eval M e ≠ 0 := fits_num a3
  have hF := holds_cons f0 (holds_cons f2 (holds_cons f3 holds_nil))
  show Does _ static M state substate whole e supplyTree ⟨w, #[], []⟩
    (guarded w fun w => supplying M w #[] asset amount onBehalfOf referral)
  exact .no (args_long A small rfl) <| .yes f0 <| .yes f2 <| .yes f3 <| does_guarded may flag <|
    does_supplying (c := ⟨w.enter, #[], []⟩) small may hF a0 a1 a2 a3 (by decide +kernel) (by decide +kernel)

theorem deposit_serves {asset onBehalfOf : Address} {amount : U256} {referral : BitVec 16} {label : ByteArray} {w : World}
    (A : Args M.calldata 0xe8eda9df [asset.toU256, amount, onBehalfOf.toU256, numWord referral])
    (flag : (w.transient GUARD_SLOT).toNat ≤ 1) :
    depositFn.Serves ⟨.deposit asset amount onBehalfOf referral, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford id
  have a0 : (cd 4).eval M e = asset.toU256 := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = amount := args_word A 1 rfl
  have a2 : (cd 0x44).eval M e = onBehalfOf.toU256 := args_word A 2 rfl
  have a3 : (cd 0x64).eval M e = numWord referral := args_word A 3 rfl
  have f0 := fits_address a0
  have f2 := fits_address a2
  have f3 : (fits (cd 0x64) 0xffff).eval M e ≠ 0 := fits_num a3
  have hF := holds_cons f0 (holds_cons f2 (holds_cons f3 holds_nil))
  show Does _ static M state substate whole e depositTree ⟨w, #[], []⟩
    (guarded w fun w => supplying M w #[] asset amount onBehalfOf referral)
  exact .no (args_long A small rfl) <| .yes f0 <| .yes f2 <| .yes f3 <| does_guarded may flag <|
    does_supplying (c := ⟨w.enter, #[], []⟩) small may hF a0 a1 a2 a3 (by decide +kernel) (by decide +kernel)

theorem supplyWithPermit_serves {asset onBehalfOf : Address} {amount deadline r s : U256} {referral : BitVec 16}
    {v : BitVec 8} {label : ByteArray} {w : World}
    (A : Args M.calldata 0x02c205f0 [asset.toU256, amount, onBehalfOf.toU256, numWord referral, deadline, numWord v, r, s])
    (flag : (w.transient GUARD_SLOT).toNat ≤ 1) :
    supplyWithPermitFn.Serves ⟨.supplyWithPermit asset amount onBehalfOf referral deadline v r s, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford id
  have a0 : (cd 4).eval M e = asset.toU256 := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = amount := args_word A 1 rfl
  have a2 : (cd 0x44).eval M e = onBehalfOf.toU256 := args_word A 2 rfl
  have a3 : (cd 0x64).eval M e = numWord referral := args_word A 3 rfl
  have a4 : (cd 0x84).eval M e = deadline := args_word A 4 rfl
  have a5 : (cd 0xa4).eval M e = numWord v := args_word A 5 rfl
  have a6 : (cd 0xc4).eval M e = r := args_word A 6 rfl
  have a7 : (cd 0xe4).eval M e = s := args_word A 7 rfl
  have f0 := fits_address a0
  have f2 := fits_address a2
  have f3 : (fits (cd 0x64) 0xffff).eval M e ≠ 0 := fits_num a3
  have f5 : (fits (cd 0xa4) 0xff).eval M e ≠ 0 := fits_num a5
  have hF := holds_cons f0 (holds_cons f2 (holds_cons f3 (holds_cons f5 holds_nil)))
  show Does _ static M state substate whole e supplyWithPermitTree ⟨w, #[], []⟩
    (guarded w fun w => permitting M w asset amount deadline v r s fun w logs =>
      supplying M w logs asset amount onBehalfOf referral)
  exact .no (args_long A small rfl) <| .yes f0 <| .yes f2 <| .yes f3 <| .yes f5 <| does_guarded may flag <|
    does_permitting (c := ⟨w.enter, #[], []⟩) hF a0 a1 a4 a5 a6 a7 (by decide +kernel) rfl
      (fun r done => does_supplying (c := ⟨r.world, r.logs, done⟩) small may hF a0 a1 a2 a3 (by decide +kernel)
        (by decide +kernel))
      fun r done => does_supplying (c := ⟨r.world, r.logs, done⟩) small may hF a0 a1 a2 a3 (by decide +kernel)
        (by decide +kernel)

theorem serves_7 : Serves 7 := by
  rintro ⟨call, label⟩ M w _ hn wf
  cases call with
  | supply _ _ _ _ =>
    exact ⟨supplyFn, member 0 rfl, rfl, supply_serves wf.decodes (flag_of wf (has_of_args wf.decodes))⟩
  | deposit _ _ _ _ =>
    exact ⟨depositFn, member 1 rfl, rfl, deposit_serves wf.decodes (flag_of wf (has_of_args wf.decodes))⟩
  | supplyWithPermit _ _ _ _ _ _ _ _ =>
    exact ⟨supplyWithPermitFn, member 2 rfl, rfl,
      supplyWithPermit_serves wf.decodes (flag_of wf (has_of_args wf.decodes))⟩
  | view v => cases v <;> cases hn
  | _ => cases hn

theorem f7_supply : AavePoolEthImpl.f7_supply := implements_of_serves serves_7

theorem f7_supply_complete : AavePoolEthImpl.f7_supply_complete := completes_of_serves serves_7

end AaveV3EthereumVerify.Proofs.Pool
