import AaveV3EthereumVerify.Proofs.Pool.Calls
import AaveV3EthereumVerify.Proofs.Pool.Initialising
import AaveV3EthereumVerify.Proofs.Pool.Managers
import AaveV3EthereumVerify.Proofs.Pool.Operations
import AaveV3EthereumVerify.Proofs.Pool.ReserveData

/-!
# The writes of the code itself (`AaveV3EthereumVerify.Proofs.Pool.Writes`)

One boolean test for each rule of `OwnWrite`. A path that passes it does the write of that rule.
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

variable {M : Msg} {e : Env} {k : Know} {c : Cfg} {S : Setting} {log0 : Array Log} {w u : World}

/-! ## The goal -/

/-- Each write is one of `OwnWrite`. -/
def owning (M : Msg) : Goal where
  stop _ _ := True
  sent _ _ := True
  wrote _ s s' := ∃ w, OwnWrite M (.of s M.currentTarget) w ∧ w.Is M.currentTarget s'

/-- A write leaves all other accounts alone. -/
theorem own_base (h : OwnWrite M w u) : u.base = w.base := by cases h <;> rfl

/-- The rules do not look at the other accounts, but for the code of the own one. -/
theorem own_rebase {s : TransactionState} (h : OwnWrite M w u)
    (code : HasCode s M.currentTarget → HasCode w.base M.currentTarget) :
    OwnWrite M { w with base := s } { u with base := s } := by
  cases h with
  | flag f v => exact .flag f v
  | revision f may => exact .revision f fun hc => may (code hc)
  | initializing f v may => exact .initializing f v fun hv hc => may hv (code hc)
  | configuration f a l v => exact .configuration (w := { w with base := s }) f a l v
  | category f id z k i v => exact .category f id z k i v
  | label f id z i l v => exact .label (w := { w with base := s }) f id z i l v
  | wipe f id z i j a l o x r => exact .wipe f id z i j a l o x r
  | premium f v => exact .premium f v
  | count f l => exact .count f l
  | approve f m v => exact .approve f m v
  | renounce f m l => exact .renounce f m l

theorem base_hasCode {s : TransactionState} {a x : Address} (is : w.Is a s) (h : HasCode s x) : HasCode w.base x := by
  have same : s.getAccountCode x = w.base.getAccountCode x := by
    unfold TransactionState.getAccountCode TransactionState.getAccount
    rw [is.accounts, is.codes]
  unfold HasCode at h ⊢
  rw [← same]
  exact h

/-- A write of the world of the path is one of the real state. -/
theorem owned {s s' : TransactionState} {calls : List OutCall} (own : OwnWrite M w u)
    (h : w.Is M.currentTarget s) (h' : u.Is M.currentTarget s') : (owning M).wrote calls s s' := by
  have same : World.of s M.currentTarget = { w with base := s } := by
    unfold World.of
    rw [funext h.storage, funext h.transient]
  have base := own_base own
  refine ⟨{ u with base := s }, ?_, h'.storage, h'.transient, fun o key ho => ?_, fun o key ho => ?_, fun o => ?_,
    fun hash => ?_⟩
  · rw [same]
    exact own_rebase own fun code => base_hasCode h code
  · rw [h'.otherStorage o key ho, base]; exact (h.otherStorage o key ho).symm
  · rw [h'.otherTransient o key ho, base]; exact (h.otherTransient o key ho).symm
  · rw [h'.accounts o, base]; exact (h.accounts o).symm
  · rw [h'.codes hash, base]; exact (h.codes hash).symm

/-! ## Words of the code -/

/-- The path has read a word from `slot` that passes the test. -/
def readOf (k : Know) (slot : W) (test : Nat → Bool) : Bool := k.reads.any fun r => r.1.same slot && test r.2

theorem readOf_sound (known : Knows S M k e c) {slot : W} {test : Nat → Bool} (h : readOf k slot test = true) :
    ∃ i, test i = true ∧ (W.var i).eval M e = c.w.storage (slot.eval M e) := by
  obtain ⟨r, mem, h⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true] at h
  exact ⟨r.2, h.2, by rw [← W.eq_of_same h.1]; exact known.reads r mem⟩

/-- The path has passed this condition. -/
def knowsTrue (k : Know) (cond : W) : Bool := k.facts.find cond == some true

theorem knowsTrue_sound (known : Knows S M k e c) {cond : W} (h : knowsTrue k cond = true) : cond.eval M e ≠ 0 :=
  (Facts.find_sound known.facts (beq_iff_eq.mp h)).mpr rfl

theorem selector_in (known : Knows S M k e c) {list : List Nat} (h : list.any (hasSelector k) = true) :
    SelectorIn M.calldata list := by
  obtain ⟨n, mem, h⟩ := List.any_eq_true.mp h
  exact ⟨n, mem, hasSelector_sound known h⟩

/-- A word that the code cuts to 20 bytes is an address. -/
theorem cut_address {a : W} : (low' a B160).eval M e = (toAddressMasked (a.eval M e)).toU256 := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [EthLib.Base.toNat_toU256_toAddressMasked]
  exact toNat_mask _

theorem cut_address' {a : W} : (low B160 a).eval M e = (toAddressMasked (a.eval M e)).toU256 := by
  rw [← cut_address]
  exact BitVec.and_comm _ _

/-! ## The flag -/

def storesFlag (k : Know) (slot v : W) : Bool :=
  GUARDED.any (hasSelector k) && (slot.same G && (v.same (.lit 0) || v.same (.lit 1)))

theorem storesFlag_sound (known : Knows S M k e c) {slot v : W} (h : storesFlag k slot v = true) :
    OwnWrite M c.w (c.w.tstore (slot.eval M e) (v.eval M e)) := by
  simp only [storesFlag, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨has, hs, hv⟩ := h
  have has := selector_in known has
  rw [W.eq_of_same hs, guard_slot]
  rcases hv with hv | hv
  · rw [W.eq_of_same hv]; exact .flag has false
  · rw [W.eq_of_same hv]; exact .flag has true

/-! ## The configuration of a reserve -/

/-- `_reserves[asset]`, for the first word of the message. -/
def RESERVE : W := .hash2 (low' (cd 4) B160) (.lit 0x34)

def storesConfiguration (k : Know) (slot : W) : Bool :=
  hasSelector k 0xf51e435b && (slot.same RESERVE &&
    (readOf k (plus 3 RESERVE) (fun i => knowsTrue k (low 0xffff
        (.bin .div (.var i) (.lit 0x1000000000000000000000000000000000000000000)))) ||
      readOf k (.lit 0x4cb2b152c1b54ce671907a93c300fd5aa72383a9d4ec19a81e3333632ae92e00) (fun i => knowsTrue k
        (.bin .eq (low' (.var i) B160) (low B160 (cd 4))))))

theorem storesConfiguration_sound (known : Knows S M k e c) {slot : W} (h : storesConfiguration k slot = true)
    (v : U256) : OwnWrite M c.w (c.w.store (slot.eval M e) v) := by
  simp only [storesConfiguration, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨has, hs, listed⟩ := h
  rw [W.eq_of_same hs]
  have at_ : RESERVE.eval M e = reserveSlot (toAddressMasked ((cd 4).eval M e)) := val_slot cut_address
  rw [at_]
  refine .configuration (hasSelector_sound known has) _ ?_ v
  rcases listed with h | h
  · obtain ⟨i, test, read⟩ := readOf_sound known h
    have read : (W.var i).eval M e = c.w.storage (reserveSlot (toAddressMasked ((cd 4).eval M e)) + 3) := by
      rw [read, show (plus 3 RESERVE).eval M e = BitVec.ofNat 256 3 + RESERVE.eval M e from rfl, at_, BitVec.add_comm]
      rfl
    have := knowsTrue_sound known test
    rw [val_field' (b := 21) (n := 2) read] at this
    exact .inl this
  · obtain ⟨i, test, read⟩ := readOf_sound known h
    rw [first_slot] at read
    have := (W.true_iff _).mpr (knowsTrue_sound known test)
    have same : (low' (.var i) B160).eval M e = (low B160 (cd 4)).eval M e := this
    rw [val_low (n := 20) read, cut_address'] at same
    exact .inr same

/-! ## The slots of an eMode category -/

/-- The id of the category, as the message gives it. -/
def idOf (M : Msg) : BitVec 8 := (calldataWord M.calldata 0).setWidth 8

/-- `_eModeCategories[id]`, for the first word of the message. -/
def CATEGORY : W := .hash2 (low' (cd 4) 0xff) (.lit 0x37)

theorem eval_category : CATEGORY.eval M e = categorySlot (idOf M) := by
  show keccak (wordBytes (calldataWord M.calldata 0 &&& BitVec.ofNat 256 0xff) ++ wordBytes (BitVec.ofNat 256 0x37)) = _
  rw [BitVec.and_comm, low_byte]
  rfl

theorem eval_member {n : Nat} : (plus n CATEGORY).eval M e = categorySlot (idOf M) + natWord n := by
  show BitVec.ofNat 256 n + CATEGORY.eval M e = _
  rw [eval_category, BitVec.add_comm]
  rfl

/-- The code goes on only for a category other than 0. -/
def NOT_ZERO : W := .bin .sub (.lit 0) (low 0xff (cd 4))

theorem id_ne_zero (h : NOT_ZERO.eval M e ≠ 0) : idOf M ≠ 0 := fun zero => h <| by
  show (0 : U256) - (BitVec.ofNat 256 0xff &&& calldataWord M.calldata 0) = 0
  rw [low_byte, show (calldataWord M.calldata 0).setWidth 8 = 0 from zero]
  rfl

def storesCategory (k : Know) (slot : W) : Bool :=
  CATEGORY_SETTERS.any (hasSelector k) && (knowsTrue k NOT_ZERO &&
    (slot.same CATEGORY || (slot.same (plus 1 CATEGORY) || slot.same (plus 2 CATEGORY))))

theorem storesCategory_sound (known : Knows S M k e c) {slot : W} (h : storesCategory k slot = true) (v : U256) :
    OwnWrite M c.w (c.w.store (slot.eval M e) v) := by
  simp only [storesCategory, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨has, some, hs⟩ := h
  have has := selector_in known has
  have some := id_ne_zero (knowsTrue_sound known some)
  rcases hs with hs | hs | hs
  · rw [W.eq_of_same hs, eval_category, show categorySlot (idOf M) = categorySlot (idOf M) + natWord 0 from
      (BitVec.add_zero _).symm]
    exact .category has _ some 0 (by decide) v
  · rw [W.eq_of_same hs, eval_member]
    exact .category has _ some 1 (by decide) v
  · rw [W.eq_of_same hs, eval_member]
    exact .category has _ some 2 (by decide) v

/-! ## The premium of flash loans -/

theorem setField_half (x v : U256) : setField x 0 16 v =
    (v &&& BitVec.ofNat 256 0xffffffffffffffffffffffffffffffff) |||
      (BitVec.ofNat 256 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000 &&& x) := by
  have mask : ~~~(byteMask 16 <<< (8 * 0)) =
      BitVec.ofNat 256 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000 := by decide
  unfold setField
  rw [mask, Nat.mul_zero, BitVec.shiftLeft_zero, BitVec.or_comm, BitVec.and_comm x]
  rfl

def storesPremium (k : Know) (slot v : W) : Bool :=
  hasSelector k 0x9c1d5f00 && (slot.same (.lit 0x3a) && readOf k (.lit 0x3a) fun i =>
    v.same (.bin .or (low' (cd 4) 0xffffffffffffffffffffffffffffffff) (.bin .and (.lit
      0xffffffffffffffffffffffffffffffff00000000000000000000000000000000) (.var i))))

theorem storesPremium_sound (known : Knows S M k e c) {slot v : W} (h : storesPremium k slot v = true) :
    OwnWrite M c.w (c.w.store (slot.eval M e) (v.eval M e)) := by
  simp only [storesPremium, Bool.and_eq_true] at h
  obtain ⟨has, hs, hv⟩ := h
  obtain ⟨i, hv, read⟩ := readOf_sound known hv
  have value : v.eval M e = setField (c.w.storage PREMIUM_SLOT) 0 16 ((cd 4).eval M e) := by
    rw [W.eq_of_same hv, setField_half, show c.w.storage PREMIUM_SLOT = _ from read.symm]
    rfl
  rw [W.eq_of_same hs, value]
  exact .premium (hasSelector_sound known has) ((cd 4).eval M e)

/-! ## The number of reserves -/

/-- The counter in the word number `i`. -/
def counter (i : Nat) : W := low' (low 0xffff (.bin .div (.var i) (.lit 0x10000000000000000))) 0xffff

theorem eval_counter {i : Nat} {w : World} (read : (W.var i).eval M e = w.storage COUNT_SLOT) :
    (counter i).eval M e = w.reservesCount := by
  show (low 0xffff (.bin .div (.var i) (.lit 0x10000000000000000))).eval M e &&& BitVec.ofNat 256 0xffff = _
  rw [val_field' (b := 8) (n := 2) read]
  show (_ &&& byteMask 2) &&& byteMask 2 = _
  rw [BitVec.and_assoc, BitVec.and_self]
  rfl

theorem shift_mul (x : U256) : x * BitVec.ofNat 256 0x10000000000000000 = x <<< (8 * 8) := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ofNat_toNat (by decide)]

/-- What the code writes to raise the counter by 1. -/
theorem setField_count (x v : U256) : setField x 8 2 v =
    ((BitVec.ofNat 256 0xffff &&& v) * BitVec.ofNat 256 0x10000000000000000) |||
      (~~~(BitVec.ofNat 256 0xffff * BitVec.ofNat 256 0x10000000000000000) &&& x) := by
  unfold setField
  rw [shift_mul, shift_mul, BitVec.or_comm, BitVec.and_comm x, BitVec.and_comm v]
  rfl

theorem exp_word : (W.bin .exp (.lit 0x100) (.lit 8)).eval M e = BitVec.ofNat 256 0x10000000000000000 := by
  show EthLib.Execution.Evm.exp (BitVec.ofNat 256 0x100) (BitVec.ofNat 256 8) = _
  decide +kernel

def storesCount (k : Know) (slot v : W) : Bool :=
  hasSelector k 0x932f12c8 && (slot.same (.lit 0x3b) && readOf k (.lit 0x3b) fun i =>
    knowsTrue k (plus 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0001 (counter i)) &&
      readOf k (.lit 0x3b) fun j => v.same (.bin .or (.bin .mul (low 0xffff (plus 1 (counter i)))
        (.bin .exp (.lit 0x100) (.lit 8))) (.bin .and (.un .not (.bin .mul (.lit 0xffff)
          (.bin .exp (.lit 0x100) (.lit 8)))) (.var j))))

theorem count_small (w : World) : w.reservesCount.toNat < 2 ^ 16 := by
  show (_ &&& BitVec.ofNat 256 (2 ^ 16 - 1)).toNat < 2 ^ 16
  rw [BitVec.toNat_and, ofNat_toNat (by decide), Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

theorem storesCount_sound (known : Knows S M k e c) {slot v : W} (h : storesCount k slot v = true) :
    OwnWrite M c.w (c.w.store (slot.eval M e) (v.eval M e)) := by
  simp only [storesCount, Bool.and_eq_true] at h
  obtain ⟨has, hs, h⟩ := h
  obtain ⟨i, h, read⟩ := readOf_sound known h
  rw [Bool.and_eq_true] at h
  obtain ⟨room, h⟩ := h
  obtain ⟨j, hv, read'⟩ := readOf_sound known h
  have count := eval_counter (w := c.w) read
  have small := count_small c.w
  have room : c.w.reservesCount.toNat + 1 < 2 ^ 16 := by
    refine Nat.lt_of_le_of_ne small fun full => knowsTrue_sound known room ?_
    show BitVec.ofNat 256 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0001 + (counter i).eval M e = 0
    rw [count]
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_add, ofNat_toNat (by decide), show c.w.reservesCount.toNat = 0xffff by omega]
    rfl
  have next : (plus 1 (counter i)).eval M e = natWord (c.w.reservesCount.toNat + 1) := by
    show BitVec.ofNat 256 1 + (counter i).eval M e = _
    rw [count]
    refine BitVec.eq_of_toNat_eq ?_
    unfold natWord
    rw [BitVec.toNat_add, ofNat_toNat (by decide), ofNat_toNat (by omega)]
    omega
  have value : v.eval M e = setField (c.w.storage COUNT_SLOT) 8 2 (natWord (c.w.reservesCount.toNat + 1)) := by
    rw [W.eq_of_same hv, setField_count, ← next, ← exp_word (M := M) (e := e), show c.w.storage COUNT_SLOT = _ from read'.symm]
    rfl
  rw [W.eq_of_same hs, value]
  exact .count (hasSelector_sound known has) room

/-! ## Position managers -/

/-- The entry of the caller for the manager that the message names. -/
def MINE : W := .hash2 (low' (cd 4) B160) (.hash2 caller (.lit 0x3c))

/-- The entry of the user that the message names, for the caller. -/
def THEIRS : W := .hash2 caller (.hash2 (low' (cd 4) B160) (.lit 0x3c))

theorem eval_mine : MINE.eval M e = managerSlot M.caller (toAddressMasked ((cd 4).eval M e)) := by
  show keccak (wordBytes ((low' (cd 4) B160).eval M e) ++ wordBytes ((W.hash2 caller (.lit 0x3c)).eval M e)) = _
  rw [val_slot (x := M.caller) rfl, cut_address]
  rfl

theorem eval_theirs : THEIRS.eval M e = managerSlot (toAddressMasked ((cd 4).eval M e)) M.caller := by
  show keccak (wordBytes (caller.eval M e) ++ wordBytes ((W.hash2 (low' (cd 4) B160) (.lit 0x3c)).eval M e)) = _
  rw [val_slot cut_address]
  rfl

def storesApproval (k : Know) (slot v : W) : Bool :=
  hasSelector k 0xb8caa7c5 && (slot.same MINE && readOf k MINE fun i => v.same (.bin .or (flag (cd 0x24)) (.bin .and
    (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00) (.var i))))

theorem storesApproval_sound (known : Knows S M k e c) {slot v : W} (h : storesApproval k slot v = true) :
    OwnWrite M c.w (c.w.store (slot.eval M e) (v.eval M e)) := by
  simp only [storesApproval, Bool.and_eq_true] at h
  obtain ⟨has, hs, h⟩ := h
  obtain ⟨i, hv, read⟩ := readOf_sound known h
  rw [eval_mine] at read
  have value : v.eval M e = setField (c.w.storage (managerSlot M.caller (toAddressMasked ((cd 4).eval M e)))) 0 1
      (boolWord (decide ((cd 0x24).eval M e ≠ 0))) := by
    rw [W.eq_of_same hv, setField_bool, ← flag_eval rfl, ← read]
    rfl
  rw [W.eq_of_same hs, value, eval_mine]
  exact .approve (hasSelector_sound known has) _ _

def storesRenouncement (k : Know) (slot v : W) : Bool :=
  hasSelector k 0xfea149a6 && (slot.same THEIRS && (readOf k THEIRS (fun i => v.same (.bin .and
      (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00) (.var i))) &&
    readOf k THEIRS fun i => knowsTrue k (.bin .sub (.lit 0) (flag (low 0xff (.var i))))))

theorem storesRenouncement_sound (known : Knows S M k e c) {slot v : W} (h : storesRenouncement k slot v = true) :
    OwnWrite M c.w (c.w.store (slot.eval M e) (v.eval M e)) := by
  simp only [storesRenouncement, Bool.and_eq_true] at h
  obtain ⟨has, hs, h, held⟩ := h
  obtain ⟨i, hv, read⟩ := readOf_sound known h
  obtain ⟨j, held, read'⟩ := readOf_sound known held
  rw [eval_theirs] at read read'
  have value : v.eval M e = setField (c.w.storage (managerSlot (toAddressMasked ((cd 4).eval M e)) M.caller)) 0 1
      (boolWord false) := by
    rw [W.eq_of_same hv, setField_false, ← read]
    rfl
  rw [W.eq_of_same hs, value, eval_theirs]
  refine .renounce (hasSelector_sound known has) _ fun zero => knowsTrue_sound known held ?_
  have byte : (low 0xff (.var j)).eval M e = 0 := by
    rw [val_low' (n := 1) read']
    exact zero
  show (0 : U256) - (flag (low 0xff (.var j))).eval M e = 0
  rw [flag_eval byte]
  rfl

/-! ## All functions but two -/

/-- The storage write is one of `OwnWrite`. -/
def storesOwn (k : Know) (slot v : W) : Bool :=
  storesConfiguration k slot || (storesCategory k slot || (storesPremium k slot v || (storesCount k slot v ||
    (storesApproval k slot v || storesRenouncement k slot v))))

theorem storesOwn_sound (known : Knows S M k e c) {slot v : W} (h : storesOwn k slot v = true) :
    OwnWrite M c.w (c.w.store (slot.eval M e) (v.eval M e)) := by
  simp only [storesOwn, Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h
  · exact storesConfiguration_sound known h _
  · exact storesCategory_sound known h _
  · exact storesPremium_sound known h
  · exact storesCount_sound known h
  · exact storesApproval_sound known h
  · exact storesRenouncement_sound known h

def owningPlan : Plan where
  slot := G_SLOT
  sstore := storesOwn
  tstore := storesFlag

theorem fits_writes {start : World} : owningPlan.Fits { slot := G_SLOT, start } (owning M) M log0 where
  slot := rfl
  sstore _ _ _ _ _ h known _ := ⟨fun _ _ is is' => owned (storesOwn_sound known h) is is', fun _ _ => trivial⟩
  tstore _ _ _ _ _ h known _ := ⟨fun _ _ is is' => owned (storesFlag_sound known h) is is', fun _ _ => trivial⟩
  call _ _ _ _ _ _ _ _ _ _ _ _ _ := ⟨trivial, fun _ _ => trivial⟩

/-- The functions whose writes need more than a test. -/
def BY_HAND : List Nat := [0xc4d66de8, 0x6302e0e4]

theorem writes_pass : (FUNCTIONS.all fun f => BY_HAND.contains f.selector ||
    f.passes owningPlan (nothingHeld f.selector) none) = true := by decide +kernel

/-! ## `initialize` -/

theorem holds_write {slot v : W} {next : Tree} {K : SFrame → Cfg → Prop}
    (own : OwnWrite M c.w (c.w.store (slot.eval M e) (v.eval M e)))
    (h : next.holds K (owning M) M log0 e { c with w := c.w.store (slot.eval M e) (v.eval M e) }) :
    (Tree.sstore slot v next).holds K (owning M) M log0 e c :=
  ⟨fun _ => trivial, fun _ => ⟨fun _ _ is is' => ⟨owned own is is', trivial⟩, h⟩⟩

theorem holds_flag {slot v : W} {next : Tree} {K : SFrame → Cfg → Prop}
    (own : OwnWrite M c.w (c.w.tstore (slot.eval M e) (v.eval M e)))
    (h : next.holds K (owning M) M log0 e { c with w := c.w.tstore (slot.eval M e) (v.eval M e) }) :
    (Tree.tstore slot v next).holds K (owning M) M log0 e c :=
  ⟨fun _ => trivial, fun _ => ⟨fun _ _ is is' => ⟨owned own is is', trivial⟩, h⟩⟩

theorem flag_on (x : U256) : field ((1 : U256) ||| (UPPER &&& x)) 0 1 = 1 := by
  rw [field_low, BitVec.and_or_distrib_left, ← BitVec.and_assoc,
    show BitVec.ofNat 256 0xff &&& UPPER = 0 by decide, show BitVec.ofNat 256 0xff &&& (1 : U256) = 1 by decide,
    show (0 : U256) &&& x = 0 from BitVec.zero_and]
  exact BitVec.or_zero

theorem initialising_owns {K : SFrame → Cfg → Prop} (has : HasSelector M.calldata INITIALIZE) (may : MayInitialise M c.w)
    (i j : Nat) : (initialising i j).holds K (owning M) M log0 e c := by
  intro read
  refine holds_write ?_ (holds_write ?_ ⟨fun _ read' => holds_write ?_ fun _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ => trivial⟩)
  · have value : (W.bin .or (.lit 1) (.bin .and (.lit
        0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00) (.var i))).eval M e =
        setField (c.w.storage INITIALIZING_SLOT) 0 1 (boolWord true) := by
      rw [setField_bool, show c.w.storage INITIALIZING_SLOT = _ from read.symm]
      rfl
    rw [value]
    exact .initializing has true fun _ => may
  · refine .revision has fun _ => .inr ?_
    have on : field ((1 : U256) ||| (UPPER &&& e.w i)) 0 1 ≠ 0 := by rw [flag_on]; decide
    exact on
  · generalize hc : ({ c with w := _ } : Cfg) = c' at read' ⊢
    have value : (W.bin .and (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00) (.var j)).eval M e =
        setField (c'.w.storage INITIALIZING_SLOT) 0 1 (boolWord false) := by
      rw [setField_false, show c'.w.storage INITIALIZING_SLOT = _ from read'.symm]
      rfl
    rw [value]
    exact .initializing has false fun h => nomatch h

theorem initialize_owns {K : SFrame → Cfg → Prop} (has : HasSelector M.calldata INITIALIZE) :
    initializeTree.holds K (owning M) M log0 e c := by
  have stop : Refusable (owning M) c := fun _ _ _ => trivial
  have fails : ∀ out : List Piece, (Tree.revert out).holds K (owning M) M log0 e c := fun _ _ _ _ _ => trivial
  have ends : (Tree.stop []).holds K (owning M) M log0 e c := fun _ _ _ _ _ _ => trivial
  have byte : ∀ {i : Nat}, e.w i = c.w.storage 1 → (low 0xff (.var i)).eval M e = c.w.initializingByte := byte_zero
  refine holds_refuse stop fun _ => holds_need stop fun _ h0 =>
    ⟨fun on h1 => ⟨fun _ => ⟨fun _ => ends, fun _ => fails _⟩, fun _ =>
        initialising_owns has (fun _ => .inr fun zero => on ((byte h0).trans zero)) 2 3⟩,
      fun _ hs => ⟨fun _ h2 => ⟨fun lt h3 => ⟨fun _ => ⟨fun _ => ends, fun _ => fails _⟩, fun _ =>
          initialising_owns has (fun _ => .inl ?_) 4 5⟩, fun _ => fails _⟩,
        fun none h2 => ⟨fun _ => ⟨fun _ => ends, fun _ => fails _⟩, fun _ =>
          initialising_owns has (fun code => absurd ?_ none) 3 4⟩⟩⟩
  · have lt : (e.w 2).toNat < 12 := lt
    rw [show e.w 2 = c.w.storage 0 from h2] at lt
    exact Nat.le_of_lt lt
  · show e.w 1 ≠ 0
    rw [show e.w 1 = codeSizeWord c.w.base (toAddressMasked (this.eval M e)) from hs, eval_this]
    exact codesize_iff.mpr code

end AaveV3EthereumVerify.Proofs.Pool
