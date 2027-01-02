import AaveV3EthereumVerify.Proofs.Pool.Operations

/-!
# F-27: the data of a reserve (`AaveV3EthereumVerify.Proofs.Pool.ReserveData`)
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

/-- The output of a view: one word after the other. -/
theorem answer_bytes {ws : List W} {vs : List U256} (h : ws.map (W.eval M e) = vs) :
    bytesOf M e (ws.map .word) = encodeArgs (words vs) := by rw [bytesOf_words, encodeArgs_words, h]

/-- A mask that is applied twice. -/
theorem low_low {a : W} {m : Nat} : (low m (low m a)).eval M e = (low m a).eval M e := by
  show BitVec.ofNat 256 m &&& (BitVec.ofNat 256 m &&& a.eval M e) = BitVec.ofNat 256 m &&& a.eval M e
  rw [← BitVec.and_assoc, BitVec.and_self]

theorem low_low' {a : W} {m : Nat} : (low m (low' a m)).eval M e = (low' a m).eval M e := by
  show BitVec.ofNat 256 m &&& (a.eval M e &&& BitVec.ofNat 256 m) = a.eval M e &&& BitVec.ofNat 256 m
  rw [BitVec.and_comm, BitVec.and_assoc, BitVec.and_self]

/-- The member at the low end of a word, the operands the other way round. -/
theorem val_low' {a : W} {m n : Nat} {x : U256} (h : a.eval M e = x) (hm : m = 2 ^ (8 * n) - 1 := by rfl) :
    (low m a).eval M e = field x 0 n := by
  rw [← val_low h hm]
  exact BitVec.and_comm _ _

theorem mask_address_twice {a : W} {x : Address} (h : a.eval M e = x.toU256) :
    (low B160 (low B160 a)).eval M e = x.toU256 := by
  rw [low_low]
  show BitVec.ofNat 256 B160 &&& a.eval M e = _
  rw [h, BitVec.and_comm, mask_address]

theorem input_mockStableDebt : bytesOf M e [head 0x21f8a721,
    .word (.lit 0x4d4f434b5f535441424c455f4445425400000000000000000000000000000000)] =
    getAddressCall MOCK_STABLE_DEBT_KEY := by
  refine (bytesOf_call (by decide) [_]).trans ?_
  rw [show MOCK_STABLE_DEBT_KEY = BitVec.ofNat 256 0x4d4f434b5f535441424c455f4445425400000000000000000000000000000000
    by decide]
  rfl

/-- A read of a slot of `_reserves[asset]`. -/
theorem read_reserve (hF : F.Hold M e) {a slot : W} {i n : Nat} {asset : Address} {w : World}
    (h : e.w i = w.storage (slot.eval M e)) (hs : slot.like F (plus n (.hash2 a (.lit 0x34))) = true)
    (ha : a.eval M e = asset.toU256) : (W.var i).eval M e = w.storage (reserveSlot asset + BitVec.ofNat 256 n) :=
  h.trans (congrArg w.storage (slot_plus hF hs ha))

theorem getReserveData_serves {asset : Address} (A : Args M.calldata 0x35ea6a75 [asset.toU256]) :
    getReserveDataFn.Serves ⟨.view (.getReserveData asset), label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e _ small => ?_⟩
  have a0 : (cd 4).eval M e = asset.toU256 := args_word A 0 rfl
  have f0 := fits_address a0
  have hF := holds_cons f0 holds_nil
  show Does _ static M state substate whole e getReserveDataTree ⟨w, #[], []⟩
    (askProvider w (getAddressCall MOCK_STABLE_DEBT_KEY) fun mockStableDebt =>
      .finish w #[] (encodeArgs (words [w.configuration asset, w.liquidityIndex asset, w.liquidityRate asset,
        w.variableBorrowIndex asset, w.variableBorrowRate asset, 0, w.lastUpdate asset,
        w.reserveId asset, w.aToken asset, mockStableDebt.toU256, w.variableDebtToken asset,
        STRATEGY.toU256, w.accruedToTreasury asset, 0, 0])))
  refine .no (args_long A small rfl) <| .yes f0 <|
    .read fun h0 => .read fun h1 => .read fun h2 => .read fun h3 => .read fun h4 => .read fun h6 => .read fun h8 => ?_
  have h0 : (W.var 0).eval M e = w.configuration asset :=
    h0.trans (congrArg w.storage (slot_eq hF (b := cd 4) (p := 0x34) (by decide +kernel) a0))
  have h1 := read_reserve hF (a := cd 4) (n := 1) h1 (by decide +kernel) a0
  have h2 := read_reserve hF (a := cd 4) (n := 2) h2 (by decide +kernel) a0
  have h3 := read_reserve hF (a := cd 4) (n := 3) h3 (by decide +kernel) a0
  have h4 := read_reserve hF (a := cd 4) (n := 4) h4 (by decide +kernel) a0
  have h6 := read_reserve hF (a := cd 4) (n := 6) h6 (by decide +kernel) a0
  have h8 := read_reserve hF (a := cd 4) (n := 8) h8 (by decide +kernel) a0
  refine does_askProvider small input_mockStableDebt fun mock done hm => .finish rfl rfl ?_
  refine answer_bytes (ws := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _]) ?_
  exact vals_cons h0 <| vals_cons (low_low'.trans (val_low (n := 16) h1)) <|
    vals_cons (low_low.trans (val_field' (b := 16) (n := 16) h1)) <|
    vals_cons (low_low.trans (val_low' (n := 16) h2)) <|
    vals_cons (low_low.trans (val_field' (b := 16) (n := 16) h2)) <| vals_cons rfl <|
    vals_cons (low_low.trans (val_field' (b := 16) (n := 5) h3)) <|
    vals_cons (low_low.trans (val_field' (b := 21) (n := 2) h3)) <|
    vals_cons (low_low.trans (val_low' (n := 20) h4)) <| vals_cons (mask_address_twice hm) <|
    vals_cons (low_low.trans (val_low' (n := 20) h6)) <| vals_cons val_strategy <|
    vals_cons (low_low.trans (val_low' (n := 16) h8)) <| vals_cons rfl <| vals_cons rfl vals_nil

theorem serves_27 : Serves 27 := by
  rintro ⟨call, label⟩ M w _ hn wf
  cases call with
  | view v =>
    cases v with
    | getReserveData _ => exact ⟨getReserveDataFn, member 34 rfl, rfl, getReserveData_serves wf.decodes⟩
    | _ => cases hn
  | _ => cases hn

theorem f27_reserve_data : AavePoolEthImpl.f27_reserve_data := implements_of_serves serves_27

theorem f27_reserve_data_complete : AavePoolEthImpl.f27_reserve_data_complete := completes_of_serves serves_27

end AaveV3EthereumVerify.Proofs.Pool
