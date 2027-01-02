import AaveV3EthereumVerify.Proofs.Proxy.Tree
import AaveV3EthereumVerify.Spec.AavePoolEth

/-!
# What the branches of the proxy mean (`AaveV3EthereumVerify.Proofs.Proxy.Conditions`)

Each condition of `proxyTree`, in the words of the specification.
-/

namespace AaveV3EthereumVerify.Proofs.Proxy

open EthLib.Base (U256 Address toAddressMasked)
open EthLib.Execution.Evm
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.AavePoolEth
open AaveV3EthereumVerify.Proofs.Sym

variable {M : Msg} {e : Env}

theorem ofNat_toNat {n : Nat} (h : n < 2 ^ 256) : (BitVec.ofNat 256 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- The selector, as a number. -/
abbrev selectorOf (data : ByteArray) : Nat := (calldataSelector data).toNat

theorem eval_size (h : M.calldata.size < 2 ^ 255) : (size.eval M e).toNat = M.calldata.size :=
  ofNat_toNat (Nat.lt_of_lt_of_le h (by decide))

theorem eval_sel : sel.eval M e = calldataSelector M.calldata := rfl

theorem eval_arg0 : arg0.eval M e = calldataWord M.calldata 0 := rfl

theorem eval_arg1 : arg1.eval M e = calldataWord M.calldata 1 := rfl

theorem short_iff (h : M.calldata.size < 2 ^ 255) :
    (W.bin .lt size (.lit 4)).True M e ↔ M.calldata.size < 4 := by
  show (size.eval M e).toNat < 4 ↔ _
  rw [eval_size h]

theorem sel_gt_iff {k : Nat} (hk : k < 2 ^ 256) :
    (W.bin .gt (.lit k) sel).True M e ↔ selectorOf M.calldata < k := by
  show (sel.eval M e).toNat < (BitVec.ofNat 256 k).toNat ↔ _
  rw [ofNat_toNat hk, eval_sel]

theorem sel_eq_iff {k : Nat} (hk : k < 2 ^ 256) :
    (W.bin .eq (.lit k) sel).True M e ↔ selectorOf M.calldata = k := by
  show BitVec.ofNat 256 k = sel.eval M e ↔ _
  rw [eval_sel]
  constructor
  · intro h; rw [selectorOf, ← h, ofNat_toNat hk]
  · intro h; rw [← h]; exact BitVec.ofNat_toNat _ _ |>.trans (BitVec.setWidth_eq _)

theorem admin_iff : isAdmin.True M e ↔ M.caller = PROXY_ADMIN := by
  show BitVec.ofNat 256 0x2f39d218133afab8f2b819b1066c7e434ad94e9e = M.caller.toU256 ↔ _
  have key : BitVec.ofNat 256 0x2f39d218133afab8f2b819b1066c7e434ad94e9e = PROXY_ADMIN.toU256 := by decide
  rw [key]
  constructor
  · intro h
    rw [← EthLib.Base.toAddressMasked_toU256 M.caller, ← h, EthLib.Base.toAddressMasked_toU256]
  · intro h; rw [h]

theorem value_iff : (W.env .callvalue).True M e ↔ M.value ≠ 0 := Iff.rfl

/-- After the selector there are less than `k` bytes. -/
theorem args_iff {k : Nat} (hk : k < 2 ^ 100) (h4 : 4 ≤ M.calldata.size) (h : M.calldata.size < 2 ^ 255) :
    (W.bin .slt (.bin .add (.lit 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc) size)
      (.lit k)).True M e ↔ M.calldata.size < 4 + k := by
  show EthLib.Base.U256.toSigned
    (BitVec.ofNat 256 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc + size.eval M e) <
      EthLib.Base.U256.toSigned (BitVec.ofNat 256 k) ↔ _
  have hv : (BitVec.ofNat 256 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc +
      size.eval M e).toNat = M.calldata.size - 4 := by
    rw [BitVec.toNat_add, eval_size h, ofNat_toNat (by decide)]
    omega
  have hk' : (BitVec.ofNat 256 k).toNat = k := ofNat_toNat (Nat.lt_of_lt_of_le hk (by decide))
  rw [toSigned_of_lt (by rw [hv]; omega), toSigned_of_lt (by rw [hk']; exact Nat.lt_of_lt_of_le hk (by decide)),
    hv, hk']
  omega

theorem and_mask (x : U256) :
    (x &&& BitVec.ofNat 256 0xffffffffffffffffffffffffffffffffffffffff).toNat = x.toNat % 2 ^ 160 := by
  rw [BitVec.toNat_and, ofNat_toNat (by decide)]
  exact Nat.and_two_pow_sub_one_eq_mod _ 160

theorem address_iff :
    (W.bin .eq arg0 (.bin .and arg0 (.lit 0xffffffffffffffffffffffffffffffffffffffff))).True M e ↔
      (calldataWord M.calldata 0).toNat < 2 ^ 160 := by
  show arg0.eval M e = arg0.eval M e &&& BitVec.ofNat 256 _ ↔ _
  rw [eval_arg0]
  constructor
  · intro h
    rw [h, and_mask]
    exact Nat.mod_lt _ (by decide)
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [and_mask, Nat.mod_eq_of_lt h]

theorem offset_iff : (W.bin .gt arg1 (.lit 0xffffffffffffffff)).True M e ↔
    ¬(calldataWord M.calldata 1).toNat < 2 ^ 64 := by
  show (BitVec.ofNat 256 0xffffffffffffffff).toNat < (arg1.eval M e).toNat ↔ _
  rw [ofNat_toNat (by decide), eval_arg1]
  omega

/-- The offset of the bytes. -/
abbrev offsetOf (data : ByteArray) : Nat := (calldataWord data 1).toNat

theorem toNat_arg1 : (arg1.eval M e).toNat = offsetOf M.calldata := rfl

/-- The length of the bytes. -/
abbrev lengthOf (data : ByteArray) : Nat := (loadWord data (4 + offsetOf data) 32).toNat

theorem start_iff (near : offsetOf M.calldata < 2 ^ 64) (h : M.calldata.size < 2 ^ 255) :
    (W.bin .slt (.bin .add (.lit 35) arg1) size).True M e ↔ 35 + offsetOf M.calldata < M.calldata.size := by
  show EthLib.Base.U256.toSigned (BitVec.ofNat 256 35 + arg1.eval M e) <
    EthLib.Base.U256.toSigned (size.eval M e) ↔ _
  have hv : (BitVec.ofNat 256 35 + arg1.eval M e).toNat = 35 + offsetOf M.calldata := by
    rw [BitVec.toNat_add, toNat_arg1, ofNat_toNat (by decide)]
    omega
  rw [toSigned_of_lt (by rw [hv]; omega), toSigned_of_lt (by rw [eval_size h]; exact h), hv, eval_size h]
  omega

theorem eval_len (near : offsetOf M.calldata < 2 ^ 64) : (len.eval M e).toNat = lengthOf M.calldata := by
  show (loadWord M.calldata (BitVec.ofNat 256 4 + arg1.eval M e).toNat 32).toNat = _
  have hv : (BitVec.ofNat 256 4 + arg1.eval M e).toNat = 4 + offsetOf M.calldata := by
    rw [BitVec.toNat_add, toNat_arg1, ofNat_toNat (by decide)]
    omega
  rw [hv]

theorem length_iff (near : offsetOf M.calldata < 2 ^ 64) :
    (W.bin .gt len (.lit 0xffffffffffffffff)).True M e ↔ ¬lengthOf M.calldata < 2 ^ 64 := by
  show (BitVec.ofNat 256 0xffffffffffffffff).toNat < (len.eval M e).toNat ↔ _
  rw [ofNat_toNat (by decide), eval_len near]
  omega

theorem end_iff (near : offsetOf M.calldata < 2 ^ 64) (short : lengthOf M.calldata < 2 ^ 64)
    (h : M.calldata.size < 2 ^ 255) :
    (W.bin .gt (.bin .add (.lit 36) (.bin .add arg1 len)) size).True M e ↔
      ¬36 + offsetOf M.calldata + lengthOf M.calldata ≤ M.calldata.size := by
  show (size.eval M e).toNat < (BitVec.ofNat 256 36 + (arg1.eval M e + len.eval M e)).toNat ↔ _
  rw [eval_size h, BitVec.toNat_add, BitVec.toNat_add, eval_len near, toNat_arg1, ofNat_toNat (by decide)]
  omega

/-! ## Words of the state -/

theorem impl_slot : BitVec.ofNat 256 0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc =
    IMPLEMENTATION_SLOT := rfl

theorem noImplementation_iff {w : World} (h : e.w 0 = w.storage IMPLEMENTATION_SLOT) :
    (W.bin .eq (.bin .and (.lit 0xffffffffffffffffffffffffffffffffffffffff) (.var 0)) (.lit 0)).True M e ↔
      ¬HasImplementation w := by
  show BitVec.ofNat 256 _ &&& e.w 0 = BitVec.ofNat 256 0 ↔ _
  rw [h]
  unfold HasImplementation field byteMask
  rw [show 8 * 0 = 0 from rfl, BitVec.ushiftRight_zero, BitVec.and_comm]
  exact Decidable.not_not.symm

theorem hasCodeHash_iff {w : World} {a : Address} {i : Nat} (h : e.w i = codeHashWord (w.base.getAccount a)) :
    HasCodeHash w.base a ↔
      ¬(W.bin .eq (.lit 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470) (.var i)).True M e ∧
        (W.var i).True M e := by
  show _ ↔ ¬BitVec.ofNat 256 _ = e.w i ∧ e.w i ≠ 0
  have empty : (U256.fromBeBytes EthLib.Execution.State.EMPTY_CODE_HASH : U256) =
      BitVec.ofNat 256 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470 := by decide +kernel
  unfold HasCodeHash
  rw [← h, empty]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun h => h2 h.symm, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, fun h => h1 h.symm⟩

/-! ## The calls of the proxy -/

theorem hasSelector_iff {data : ByteArray} {k : Nat} :
    HasSelector data k ↔ 4 ≤ data.size ∧ selectorOf data = k :=
  ⟨fun h => ⟨h.size, h.same⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The first argument, as an address. -/
abbrev addressOf (data : ByteArray) : Address := toAddressMasked (calldataWord data 0)

theorem addressOf_toU256 {data : ByteArray} (h : (calldataWord data 0).toNat < 2 ^ 160) :
    (addressOf data).toU256 = calldataWord data 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [EthLib.Base.toNat_toU256_toAddressMasked, Nat.mod_eq_of_lt h]

/-- The bytes that the second argument names. -/
abbrev bytesOfCall (data : ByteArray) : ByteArray :=
  bufferBytes data (36 + offsetOf data) (lengthOf data)

theorem decodes_admin {data : ByteArray} :
    AdminCall.admin.Decodes data ↔ 4 ≤ data.size ∧ selectorOf data = 0xf851a440 :=
  ⟨fun h => ⟨h.size, h.same⟩, fun h => ⟨h.2, h.1, fun _ h => nomatch h⟩⟩

theorem decodes_implementation {data : ByteArray} :
    AdminCall.implementation.Decodes data ↔ 4 ≤ data.size ∧ selectorOf data = 0x5c60da1b :=
  ⟨fun h => ⟨h.size, h.same⟩, fun h => ⟨h.2, h.1, fun _ h => nomatch h⟩⟩

theorem decodes_upgradeTo {data : ByteArray} {i : Address} :
    (AdminCall.upgradeTo i).Decodes data ↔ 36 ≤ data.size ∧ selectorOf data = 0x3659cfe6 ∧
      (calldataWord data 0).toNat < 2 ^ 160 ∧ i = addressOf data := by
  constructor
  · intro h
    have hw := h.words 0 Nat.zero_lt_one
    change calldataWord data 0 = i.toU256 at hw
    refine ⟨h.size, h.same, ?_, ?_⟩
    · rw [hw]; exact EthLib.Base.Address.toNat_toU256_lt i
    · rw [addressOf, hw, EthLib.Base.toAddressMasked_toU256]
  · rintro ⟨h1, h2, h3, rfl⟩
    refine ⟨h2, h1, fun i hi => ?_⟩
    obtain rfl : i = 0 := by simpa using hi
    exact (addressOf_toU256 h3).symm

theorem decodes_upgradeToAndCall {data inner : ByteArray} {i : Address} :
    (AdminCall.upgradeToAndCall i inner).Decodes data ↔ 68 ≤ data.size ∧ selectorOf data = 0x4f1ef286 ∧
      (calldataWord data 0).toNat < 2 ^ 160 ∧ i = addressOf data ∧ offsetOf data < 2 ^ 64 ∧
      lengthOf data < 2 ^ 64 ∧ 36 + offsetOf data + lengthOf data ≤ data.size ∧ inner = bytesOfCall data := by
  constructor
  · rintro ⟨offset, h, b⟩
    have h0 := h.words 0 Nat.zero_lt_two
    have h1 := h.words 1 Nat.one_lt_two
    change calldataWord data 0 = i.toU256 at h0
    change calldataWord data 1 = offset at h1
    subst h1
    have count : lengthOf data = inner.size := b.count
    have near : offsetOf data < 2 ^ 64 := b.near
    have short := b.short
    have fits : 4 + offsetOf data + 32 + inner.size ≤ data.size := b.fits
    have content := b.content
    refine ⟨h.size, h.same, ?_, ?_, near, by omega, by omega, ?_⟩
    · rw [h0]; exact EthLib.Base.Address.toNat_toU256_lt i
    · rw [addressOf, h0, EthLib.Base.toAddressMasked_toU256]
    · rw [bytesOfCall, count, show 36 + offsetOf data = 4 + offsetOf data + 32 by omega]
      exact content.symm
  · rintro ⟨h1, h2, h3, rfl, h4, h5, h6, rfl⟩
    have hs : (bytesOfCall data).size = lengthOf data := size_bufferBytes ..
    refine ⟨calldataWord data 1, ⟨h2, h1, fun i hi => ?_⟩, ⟨h4, by omega, ?_, hs.symm, ?_⟩⟩
    · have hi : i < 2 := hi
      match i, hi with
      | 0, _ => exact (addressOf_toU256 h3).symm
      | 1, _ => rfl
    · show 4 + offsetOf data + 32 + _ ≤ _
      omega
    · show bufferBytes data (4 + offsetOf data + 32) _ = _
      rw [hs, bytesOfCall, show 36 + offsetOf data = 4 + offsetOf data + 32 by omega]

end AaveV3EthereumVerify.Proofs.Proxy
