import AaveV3EthereumVerify.Proofs.Pool.Serves

/-!
# F-6: position managers (`AaveV3EthereumVerify.Proofs.Pool.Managers`)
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

/-- The word of a `bool` in the lowest byte, the other bytes kept. -/
theorem setField_bool (x : U256) (b : Bool) : setField x 0 1 (boolWord b) = boolWord b |||
    (BitVec.ofNat 256 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00 &&& x) := by
  have mask : ~~~(byteMask 1 <<< (8 * 0)) =
      BitVec.ofNat 256 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00 := by decide
  have value : (boolWord b &&& byteMask 1) <<< (8 * 0) = boolWord b := by cases b <;> decide
  unfold setField
  rw [mask, value, BitVec.or_comm, BitVec.and_comm x]

/-- What the code writes to clear the lowest byte. -/
theorem setField_false (x : U256) : setField x 0 1 (boolWord false) =
    BitVec.ofNat 256 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00 &&& x := by
  rw [setField_bool]
  exact BitVec.zero_or

/-- The word of a `bool`, from a word that may hold any value. -/
theorem flag_eval {a : W} {x : U256} (h : a.eval M e = x) : (flag a).eval M e = boolWord (decide (x ≠ 0)) := by
  show isZero (isZero (a.eval M e)) = _
  rw [h]
  by_cases hx : x = 0
  · subst hx; decide
  · have : isZero x = 0 := Classical.not_not.mp fun h => hx ((isZero_ne_zero _).mp h)
    rw [this, decide_eq_true hx]
    rfl

theorem sub_ne_zero {x y : U256} : x - y ≠ 0 ↔ x ≠ y :=
  not_congr ⟨fun h => by
    have h : (x - y).toNat = 0 := congrArg BitVec.toNat h
    have := x.isLt
    have := y.isLt
    rw [BitVec.toNat_sub] at h
    exact BitVec.eq_of_toNat_eq (by omega), fun h => by rw [h, BitVec.sub_self]; rfl⟩

theorem boolWord_inj {a b : Bool} : boolWord a = boolWord b ↔ a = b := by cases a <;> cases b <;> decide

/-- The slot of `PM[user][manager]`, as the code computes it. -/
theorem slot_manager (hF : F.Hold M e) {s u m : W} {user manager : Address}
    (hs : s.like F (.hash2 m (.hash2 u (.lit 0x3c))) = true) (hu : u.eval M e = user.toU256)
    (hm : m.eval M e = manager.toU256) : s.eval M e = managerSlot user manager := by
  rw [W.like_sound hF hs]
  show keccak (wordBytes (m.eval M e) ++ wordBytes ((W.hash2 u (.lit 0x3c)).eval M e)) = _
  rw [val_slot hu, hm]
  rfl

theorem approve_serves {manager : Address} {approve : Bool}
    (A : Args M.calldata 0xb8caa7c5 [manager.toU256, boolWord approve]) :
    approvePositionManagerFn.Serves ⟨.approvePositionManager manager approve, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford id
  have a0 : (cd 4).eval M e = manager.toU256 := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = boolWord approve := args_word A 1 rfl
  have f0 := fits_address a0
  have f1 := isBool_bool a1
  have hF := holds_cons f0 (holds_cons f1 holds_nil)
  show Does _ static M state substate whole e approvePositionManagerTree ⟨w, #[], []⟩
    (if decide (w.Manages M.caller manager) = approve then .finish w #[] .empty
    else .finish (w.setManager M.caller manager approve)
      #[if approve then managerApproved M.currentTarget M.caller manager
        else managerRevoked M.currentTarget M.caller manager] .empty)
  have at_ : (W.hash2 (low' (cd 4) B160) (.hash2 caller (.lit 0x3c))).eval M e = managerSlot M.caller manager :=
    slot_manager hF (u := caller) (m := cd 4) (by decide +kernel) rfl a0
  refine .no (args_long A small rfl) <| .yes f0 <| .yes f1 <| .read fun h => ?_
  have h : e.w 0 = w.storage (managerSlot M.caller manager) := h.trans (congrArg w.storage at_)
  have byte : (low' (.var 0) 0xff).eval M e = w.managerByte M.caller manager := by
    show e.w 0 &&& BitVec.ofNat 256 0xff = _
    rw [h, field_low']
    rfl
  have old : (flag (low' (.var 0) 0xff)).eval M e = boolWord (decide (w.Manages M.caller manager)) := flag_eval byte
  have new : (flag (cd 0x24)).eval M e = boolWord approve := by
    show isZero (isZero ((cd 0x24).eval M e)) = _
    rw [a1, bool_word]
  have iff : (W.bin .sub (flag (low' (.var 0) 0xff)) (flag (cd 0x24))).eval M e ≠ 0 ↔
      ¬decide (w.Manages M.caller manager) = approve := by
    show (flag (low' (.var 0) 0xff)).eval M e - (flag (cd 0x24)).eval M e ≠ 0 ↔ _
    rw [old, new, sub_ne_zero]
    exact not_congr boolWord_inj
  refine .branch (fun changes => ?_) fun same => ?_
  · rw [ite_eq_right (iff.mp changes)]
    refine .read fun h1 => .sstore may ?_
    have h1 : e.w 1 = w.storage (managerSlot M.caller manager) := h1.trans (congrArg w.storage at_)
    have value : (W.bin .or (flag (cd 0x24)) (.bin .and
        (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00) (.var 1))).eval M e =
        setField (w.storage (managerSlot M.caller manager)) 0 1 (boolWord approve) := by
      rw [setField_bool, ← h1, ← new]
      rfl
    have world : w.store ((W.hash2 (low' (cd 4) B160) (.hash2 caller (.lit 0x3c))).eval M e)
        ((W.bin .or (flag (cd 0x24)) (.bin .and
        (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00) (.var 1))).eval M e) =
        w.setManager M.caller manager approve := by
      rw [value, at_]
      rfl
    have topic : (low' (cd 4) B160).eval M e = manager.toU256 := by
      show (cd 4).eval M e &&& BitVec.ofNat 256 B160 = _
      rw [a0, mask_address]
    refine .branch (fun yes => ?_) fun no => ?_
    · have : approve = true := by
        cases approve
        · exact absurd a1 yes
        · rfl
      subst this
      refine .log may (.finish world ?_ rfl)
      show #[logOf M e _ _] = #[managerApproved M.currentTarget M.caller manager]
      unfold logOf managerApproved event
      rw [List.map_cons, List.map_cons, List.map_cons, topic]
      rfl
    · have : approve = false := by
        cases approve
        · rfl
        · rw [no] at a1
          exact absurd a1 (by decide)
      subst this
      refine .log may (.finish world ?_ rfl)
      show #[logOf M e _ _] = #[managerRevoked M.currentTarget M.caller manager]
      unfold logOf managerRevoked event
      rw [List.map_cons, List.map_cons, List.map_cons, topic]
      rfl
  · rw [ite_eq_left (Classical.not_not.mp fun h => iff.mpr h same)]
    exact .finish rfl rfl rfl

theorem renounce_serves {user : Address} (A : Args M.calldata 0xfea149a6 [user.toU256]) :
    renouncePositionManagerRoleFn.Serves ⟨.renouncePositionManagerRole user, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e afford small => ?_⟩
  have may := may_of afford id
  have a0 : (cd 4).eval M e = user.toU256 := args_word A 0 rfl
  have f0 := fits_address a0
  have hF := holds_cons f0 holds_nil
  show Does _ static M state substate whole e renouncePositionManagerRoleTree ⟨w, #[], []⟩
    (if w.Manages user M.caller then
      .finish (w.setManager user M.caller false) #[managerRevoked M.currentTarget user M.caller] .empty
    else .finish w #[] .empty)
  have at_ : (W.hash2 caller (.hash2 (low' (cd 4) B160) (.lit 0x3c))).eval M e = managerSlot user M.caller :=
    slot_manager hF (u := cd 4) (m := caller) (by decide +kernel) a0 rfl
  refine .no (args_long A small rfl) <| .yes f0 <| .read fun h => ?_
  have h : e.w 0 = w.storage (managerSlot user M.caller) := h.trans (congrArg w.storage at_)
  have byte : (low 0xff (.var 0)).eval M e = w.managerByte user M.caller := by
    show BitVec.ofNat 256 0xff &&& e.w 0 = _
    rw [h, ← field_low]
    rfl
  have old : (flag (low 0xff (.var 0))).eval M e = boolWord (decide (w.Manages user M.caller)) := flag_eval byte
  have iff : (W.bin .sub (.lit 0) (flag (low 0xff (.var 0)))).eval M e ≠ 0 ↔ w.Manages user M.caller := by
    show boolWord false - (flag (low 0xff (.var 0))).eval M e ≠ 0 ↔ _
    rw [old, sub_ne_zero, ne_eq, boolWord_inj]
    by_cases hm : w.Manages user M.caller
    · rw [decide_eq_true hm]
      exact ⟨fun _ => hm, fun _ h => nomatch h⟩
    · rw [decide_eq_false hm]
      exact ⟨fun h => absurd rfl h, fun h => absurd h hm⟩
  refine .branch (fun changes => ?_) fun same => ?_
  · rw [ite_eq_left (iff.mp changes)]
    refine .read fun h1 => .sstore may <| .log may ?_
    have h1 : e.w 1 = w.storage (managerSlot user M.caller) := h1.trans (congrArg w.storage at_)
    have value : (W.bin .and
        (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00) (.var 1)).eval M e =
        setField (w.storage (managerSlot user M.caller)) 0 1 (boolWord false) := by
      rw [setField_false, ← h1]
      rfl
    have topic : (low' (cd 4) B160).eval M e = user.toU256 := by
      show (cd 4).eval M e &&& BitVec.ofNat 256 B160 = _
      rw [a0, mask_address]
    refine .finish ?_ ?_ rfl
    · show w.store _ _ = _
      rw [value, at_]
      rfl
    · show #[logOf M e _ _] = #[managerRevoked M.currentTarget user M.caller]
      unfold logOf managerRevoked event
      rw [List.map_cons, List.map_cons, List.map_cons, topic]
      rfl
  · rw [ite_eq_right fun h => iff.mpr h same]
    exact .finish rfl rfl rfl

theorem serves_6 : Serves 6 := by
  rintro ⟨call, label⟩ M w _ hn wf
  cases call with
  | approvePositionManager _ _ =>
    exact ⟨approvePositionManagerFn, member 14 rfl, rfl, approve_serves wf.decodes⟩
  | renouncePositionManagerRole _ =>
    exact ⟨renouncePositionManagerRoleFn, member 15 rfl, rfl, renounce_serves wf.decodes⟩
  | view v => cases v <;> cases hn
  | _ => cases hn

theorem f6_position_managers : AavePoolEthImpl.f6_position_managers := implements_of_serves serves_6

theorem f6_position_managers_complete : AavePoolEthImpl.f6_position_managers_complete := completes_of_serves serves_6

end AaveV3EthereumVerify.Proofs.Pool
