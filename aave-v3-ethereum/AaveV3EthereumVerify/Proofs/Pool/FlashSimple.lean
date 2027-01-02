import AaveV3EthereumVerify.Proofs.Pool.Serves

/-!
# F-16: `flashLoanSimple` (`AaveV3EthereumVerify.Proofs.Pool.FlashSimple`)

The code copies the `bytes` of its caller from the calldata to memory, and from there into the input of the library.
The first part says what the code finds in the calldata where `BytesAt` holds. The second part compares an input that
ends in `bytes` with the encoding of the model.
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Base (U256 Address toAddressMasked byteAtOrZero)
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

/-! ## `bytes` in the calldata -/

theorem toNat_plus {n x : Nat} {a : W} (h : (a.eval M e).toNat = x) (small : n + x < 2 ^ 256) :
    ((plus n a).eval M e).toNat = n + x := by
  show (BitVec.ofNat 256 n + a.eval M e).toNat = _
  rw [BitVec.toNat_add, ofNat_toNat (by omega), h]
  exact Nat.mod_eq_of_lt small

theorem toNat_natWord {n : Nat} (h : n < 2 ^ 64) : (natWord n).toNat = n := ofNat_toNat (by omega)

variable {data : ByteArray} {at_ : U256} {a n : W}

/-- The length of the data that the head `a` points to. -/
theorem bytes_length (B : BytesAt M.calldata 4 at_ data) (ha : a.eval M e = at_) :
    (W.cdload (plus 4 a)).eval M e = natWord data.size := by
  have near := B.near
  show loadWord M.calldata ((plus 4 a).eval M e).toNat 32 = _
  rw [toNat_plus (congrArg BitVec.toNat ha) (by omega)]
  exact BitVec.eq_of_toNat_eq (B.count.trans (toNat_natWord B.short).symm)

/-- The checks that the decoder makes of such data. -/
theorem bytes_near (B : BytesAt M.calldata 4 at_ data) (ha : a.eval M e = at_) :
    (W.bin .gt a (.lit 0xffffffffffffffff)).eval M e = 0 := by
  have near := B.near
  refine ite_eq_right ?_
  show ¬(BitVec.ofNat 256 0xffffffffffffffff).toNat < (a.eval M e).toNat
  rw [ha, ofNat_toNat (by decide)]
  omega

theorem bytes_start (B : BytesAt M.calldata 4 at_ data) (ha : a.eval M e = at_) (small : M.calldata.size < 2 ^ 255) :
    (W.bin .slt (plus 0x23 a) size).eval M e ≠ 0 := by
  have near := B.near
  have fits := B.fits
  have h1 : ((plus 0x23 a).eval M e).toNat = 0x23 + at_.toNat := toNat_plus (congrArg BitVec.toNat ha) (by omega)
  refine (W.true_iff _).mp ?_
  show EthLib.Base.U256.toSigned _ < EthLib.Base.U256.toSigned (size.eval M e)
  rw [toSigned_of_lt (by omega), toSigned_of_lt (by rw [eval_size small]; exact small), h1, eval_size small]
  omega

theorem bytes_short (B : BytesAt M.calldata 4 at_ data) (ha : a.eval M e = at_) :
    (W.bin .gt (.cdload (plus 4 a)) (.lit 0xffffffffffffffff)).eval M e = 0 := by
  have short := B.short
  refine ite_eq_right ?_
  show ¬(BitVec.ofNat 256 0xffffffffffffffff).toNat < ((W.cdload (plus 4 a)).eval M e).toNat
  rw [bytes_length B ha, toNat_natWord short, ofNat_toNat (by decide)]
  omega

theorem bytes_inside (B : BytesAt M.calldata 4 at_ data) (ha : a.eval M e = at_) (small : M.calldata.size < 2 ^ 255) :
    (W.bin .gt (plus 0x24 (.bin .add a (.cdload (plus 4 a)))) size).eval M e = 0 := by
  have near := B.near
  have short := B.short
  have fits := B.fits
  have sum : ((W.bin .add a (.cdload (plus 4 a))).eval M e).toNat = at_.toNat + data.size := by
    show (a.eval M e + (W.cdload (plus 4 a)).eval M e).toNat = _
    rw [bytes_length B ha, ha, BitVec.toNat_add, toNat_natWord short]
    exact Nat.mod_eq_of_lt (by omega)
  refine ite_eq_right ?_
  show ¬(size.eval M e).toNat < ((plus 0x24 (.bin .add a (.cdload (plus 4 a)))).eval M e).toNat
  rw [toNat_plus sum (by omega), eval_size small]
  omega

/-- The data, and zeros up to a whole number of words. -/
theorem bytes_tail (B : BytesAt M.calldata 4 at_ data) (ha : a.eval M e = at_) (hn : n.eval M e = natWord data.size) :
    bytesOf M e [.src .calldata (plus 0x24 a) n, .zeros (.bin .sub (.bin .and (plus 0x1f n) (.lit
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) n)] = padded data := by
  have near := B.near
  have short := B.short
  have hn : (n.eval M e).toNat = data.size := by rw [hn]; exact toNat_natWord short
  have start : ((plus 0x24 a).eval M e).toNat = 4 + at_.toNat + 32 := by
    rw [toNat_plus (congrArg BitVec.toNat ha) (by omega)]
    omega
  have up := W.ceiled_spec (M := M) (e := e) (w := .bin .and (plus 0x1f n) (.lit
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) (n := n) rfl (by rw [hn]; unfold P; omega)
  rw [hn] at up
  have rest : ((W.bin .sub (.bin .and (plus 0x1f n) (.lit
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) n).eval M e).toNat =
      (data.size + 31) / 32 * 32 - data.size := by
    show (W.eval M e (.bin .and _ _) - n.eval M e).toNat = _
    rw [BitVec.toNat_sub, up, hn]
    omega
  show bufferBytes M.calldata _ _ ++ (bufferBytes .empty 0 _ ++ ByteArray.empty) = bufferBytes data 0 _
  rw [start, hn, rest, B.content, ByteArray.append_empty]
  refine EthLib.Base.eq_of_byteAtOrZero ?_ fun i => ?_
  · rw [ByteArray.size_append, size_bufferBytes, size_bufferBytes]
    omega
  · rw [EthLib.Base.byteAtOrZero_append, byteAtOrZero_bufferBytes, byteAtOrZero_bufferBytes, Nat.zero_add, Nat.zero_add]
    by_cases h : i < data.size
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, EthLib.Base.byteAtOrZero_of_size_le (by omega : data.size ≤ i)]
      split <;> split <;> rfl

/-! ## Inputs that end in `bytes` -/

theorem bytesOf_append : ∀ ps qs : List Piece, bytesOf M e (ps ++ qs) = bytesOf M e ps ++ bytesOf M e qs
  | [], _ => ByteArray.empty_append.symm
  | p :: ps, qs => by
    show p.bytes M e ++ bytesOf M e (ps ++ qs) = (p.bytes M e ++ bytesOf M e ps) ++ _
    rw [bytesOf_append ps qs, ByteArray.append_assoc]

/-- Once tidy, the input is the selector `n`, then the words `want`, and then `tail`. -/
def sameStart (F : Facts) (n : Nat) (want : List W) (tail input : List Piece) : Bool :=
  Nat.blt n (2 ^ 32) && listSame Piece.same (input.map (Piece.tidy F))
    (.part (.lit (n * 2 ^ 224)) 0 4 :: (want.map .word ++ tail))

theorem sameStart_sound (hF : F.Hold M e) {n : Nat} {want : List W} {tail input : List Piece} {values : List U256}
    (h : sameStart F n want tail input = true) (are : want.map (W.eval M e) = values) :
    bytesOf M e input = selectorBytes n ++ (joined values ++ bytesOf M e tail) := by
  rw [sameStart, Bool.and_eq_true] at h
  rw [← bytesOf_tidy hF, eq_of_listSame Piece.eq_of_same h.2]
  show Piece.bytes M e _ ++ bytesOf M e (want.map .word ++ tail) = _
  rw [bytes_head (Nat.le_of_ble_eq_true h.1), bytesOf_append, bytesOf_words, are]

/-! ## F-16 -/

/-- The input of the library, in one piece. -/
theorem encode_flashLoanSimple (slot caller receiver asset strategy amount referral premium : U256) (params : ByteArray) :
    encodeCall 0xa1fe0e8d [.word slot, .struct [.word caller, .word receiver, .word asset, .word strategy,
      .word amount, .bytes params, .word referral, .word premium]] =
    selectorBytes 0xa1fe0e8d ++ (joined [slot, natWord 0x40, caller, receiver, asset, strategy, amount, natWord 0x100,
      referral, premium, natWord params.size] ++ padded params) := by
  simp only [encodeCall, encodeArgs, Abi.encode, Abi.heads, Abi.tails, joined, List.length_cons, List.length_nil,
    ByteArray.append_assoc, ByteArray.append_empty]

theorem flashLoanSimple_serves {receiver asset : Address} {amount : U256} {params : ByteArray} {referral : BitVec 16}
    (A : Args M.calldata 0x42b0b77c [receiver.toU256, asset.toU256, amount, at_, numWord referral])
    (B : BytesAt M.calldata 4 at_ params) (flag : (w.transient GUARD_SLOT).toNat ≤ 1) :
    flashLoanSimpleFn.Serves ⟨.flashLoanSimple receiver asset amount params referral, label⟩ M w := by
  refine ⟨has_of_args A, fun static state substate whole e _ small => ?_⟩
  have a0 : (cd 4).eval M e = receiver.toU256 := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = asset.toU256 := args_word A 1 rfl
  have a2 : (cd 0x44).eval M e = amount := args_word A 2 rfl
  have a3 : (cd 0x64).eval M e = at_ := args_word A 3 rfl
  have a4 : (cd 0x84).eval M e = numWord referral := args_word A 4 rfl
  have f0 := fits_address a0
  have f1 := fits_address a1
  have f4 : (fits (cd 0x84) 0xffff).eval M e ≠ 0 := fits_num a4
  have hF := holds_cons f0 (holds_cons f1 (holds_cons f4 holds_nil))
  show Does _ static M state substate whole e flashLoanSimpleTree ⟨w, #[], []⟩
    (unentered w <| library w FLASH_LOAN_LOGIC 0xa1fe0e8d
      [.word (reserveSlot asset),
        .struct [.word M.caller.toU256, .word receiver.toU256, .word asset.toU256, .word STRATEGY.toU256, .word amount,
          .bytes params, .word (numWord referral), .word w.premium]]
      fun r => .finish r.world r.logs .empty)
  refine .no (args_long A small rfl) <| .yes f0 <| .yes f1 <| .no (bytes_near B a3) <|
    .yes (bytes_start B a3 small.calldata) <| .no (bytes_short B a3) <| .no (bytes_inside B a3 small.calldata) <|
    .yes f4 <| does_unentered flag <| .read fun h => ?_
  have premium : (low' (.var 1) 0xffffffffffffffffffffffffffffffff).eval M e = w.premium := val_low (n := 16) h
  refine does_library small (by decide) ?_ fun r done ok reply => .finish rfl (Array.empty_append) rfl
  rw [encode_flashLoanSimple, ← bytes_tail B a3 (bytes_length B a3)]
  refine sameStart_sound (want := [.hash2 (cd 0x24) (.lit 0x34), .lit 0x40, caller, cd 4, cd 0x24,
      .lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb, cd 0x44, .lit 0x100, cd 0x84,
      low' (.var 1) 0xffffffffffffffffffffffffffffffff, .cdload (plus 4 (cd 0x64))]) hF (by decide +kernel) ?_
  exact vals_cons (val_slot a1) <| vals_cons rfl <| vals_cons rfl <| vals_cons a0 <| vals_cons a1 <|
    vals_cons val_strategy <| vals_cons a2 <| vals_cons rfl <| vals_cons a4 <|
    vals_cons premium <| vals_cons (bytes_length B a3) vals_nil

theorem serves_16 : Serves 16 := by
  rintro ⟨call, label⟩ M w _ hn wf
  cases call with
  | flashLoanSimple _ _ _ _ _ =>
    obtain ⟨_, A, B⟩ := wf.decodes
    exact ⟨flashLoanSimpleFn, member 22 rfl, rfl, flashLoanSimple_serves A B (flag_of wf (has_of_args A))⟩
  | view v => cases v <;> cases hn
  | _ => cases hn

theorem f16_flash_loan_simple : AavePoolEthImpl.f16_flash_loan_simple := implements_of_serves serves_16

theorem f16_flash_loan_simple_complete : AavePoolEthImpl.f16_flash_loan_simple_complete := completes_of_serves serves_16

end AaveV3EthereumVerify.Proofs.Pool
