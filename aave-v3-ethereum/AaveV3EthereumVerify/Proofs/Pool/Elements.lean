import AaveV3EthereumVerify.Proofs.Pool.Framing
import AaveV3EthereumVerify.Proofs.Pool.Serves
import AaveV3EthereumVerify.Proofs.Sym.Guard

/-!
# Bad values inside an array or a struct (`AaveV3EthereumVerify.Proofs.Pool.Elements`)

`multicall`, `mintToTreasury` and `configureEModeCategory` check the values inside their arguments only while they
work. A bad value makes them fail then, and all is undone.
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Base (U256 Address toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Proofs.Sym
open AaveV3EthereumVerify.Code.AavePoolEthImpl

variable {M : Msg} {e : Env} {F : Facts} {K : SFrame → Cfg → Prop} {log0 : Array Log} {c : Cfg}

/-- The code fails on the calls whose runs all meet `failing`. -/
theorem fails_of {covers : Msg → World → Prop}
    (h : ∀ (M : Msg) (entry : TransactionState) (entrySubstate : Substate) (calls : List OutCall) (last : Frame),
      CallOf CODE M → covers M (.of entry M.currentTarget) →
      Path (processRunner EthLib.Base.Fork.fusaka M.gas) (firstFrame M entry entrySubstate) calls last →
      Good anySize M failing calls last) : Fails CODE covers := by
  intro M state entry substate entrySubstate ended call entered hc completed
  obtain ⟨calls, stopped, -, -, ends, why⟩ := outcome_of_good call entered completed
    (fun calls last path => h M entry entrySubstate calls last call hc path)
  have bad : stopped.error ≠ none := by
    rcases why with (⟨h, -⟩ | ⟨h, -⟩) | h
    · rw [h]; nofun
    · rw [h]; nofun
    · exact h
  rcases ends with ⟨h, -⟩ | ⟨x, hx, he, -, reads⟩
  · exact (bad h).elim
  · exact ⟨by rw [he]; nofun, reads⟩

/-! ## A byte string inside an array or a struct -/

/-- The byte string that the word at `at_` points to, counted from `base`. -/
def item (data : ByteArray) (base : Nat) (offset : U256) : ByteArray :=
  bufferBytes data (base + offset.toNat + 32) (loadWord data (base + offset.toNat) 32).toNat

/-- What the code checks for such a string, when its offset does not point back. -/
theorem bytes_of_checks {data : ByteArray} {base : Nat} {offset near last : U256} (small : data.size < 2 ^ 48)
    (hb : base ≤ data.size) (ahead : offset.toNat < 2 ^ 255)
    (hn : near = BitVec.ofNat 256 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1 +
      (BitVec.ofNat 256 data.size - BitVec.ofNat 256 base))
    (h1 : EthLib.Base.U256.toSigned offset < EthLib.Base.U256.toSigned near)
    (h2 : (loadWord data (base + offset.toNat) 32).toNat ≤ 2 ^ 64 - 1)
    (hl : last.toNat = base + offset.toNat + 32)
    (h3 : ¬EthLib.Base.U256.toSigned (BitVec.ofNat 256 data.size - loadWord data (base + offset.toNat) 32) <
      EthLib.Base.U256.toSigned last) : BytesAt data base offset (item data base offset) := by
  generalize hlen : loadWord data (base + offset.toNat) 32 = len at *
  have size : (BitVec.ofNat 256 data.size : U256).toNat = data.size := ofNat_toNat (by omega)
  have base' : (BitVec.ofNat 256 base : U256).toNat = base := ofNat_toNat (by omega)
  have diff : (BitVec.ofNat 256 data.size - BitVec.ofNat 256 base : U256).toNat = data.size - base := by
    rw [BitVec.toNat_sub, size, base']
    omega
  have near' : near.toNat = (2 ^ 256 - 31 + (data.size - base)) % 2 ^ 256 := by
    rw [hn, BitVec.toNat_add, diff, ofNat_toNat (by decide),
      show (0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1 : Nat) = 2 ^ 256 - 31 by decide]
  rw [toSigned_of_lt ahead] at h1
  have fits : base + offset.toNat + 32 ≤ data.size := by
    rcases Nat.lt_or_ge (data.size - base) 31 with less | more
    · have := toSigned_neg_of_le (x := near) (by rw [near']; omega)
      omega
    · rw [toSigned_of_lt (by rw [near']; omega), near'] at h1
      omega
  have rest : (BitVec.ofNat 256 data.size - len : U256).toNat = (2 ^ 256 - len.toNat + data.size) % 2 ^ 256 := by
    rw [BitVec.toNat_sub, size]
  rw [toSigned_of_lt (x := last) (by omega), hl] at h3
  have whole : base + offset.toNat + 32 + len.toNat ≤ data.size := by
    rcases Nat.lt_or_ge data.size len.toNat with less | more
    · have := toSigned_neg_of_le (x := BitVec.ofNat 256 data.size - len) (by rw [rest]; omega)
      omega
    · rw [toSigned_of_lt (by rw [rest]; omega), rest] at h3
      omega
  have length : (item data base offset).size = len.toNat := by
    unfold item
    rw [size_bufferBytes, hlen]
  refine ⟨by omega, by rw [length]; omega, by rw [length]; omega, by rw [length, hlen], ?_⟩
  rw [length]
  unfold item
  rw [hlen]

theorem plus_word (n : Nat) (x : U256) : BitVec.ofNat 256 n + x = BitVec.ofNat 256 (n + x.toNat) := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_add_mod]

theorem plus_toNat {n : Nat} {x : U256} (h : n + x.toNat < 2 ^ 256) : (BitVec.ofNat 256 n + x).toNat = n + x.toNat := by
  rw [plus_word, ofNat_toNat h]

theorem slt_true {a b : W} (h : (W.bin .slt a b).eval M e ≠ 0) :
    EthLib.Base.U256.toSigned (a.eval M e) < EthLib.Base.U256.toSigned (b.eval M e) :=
  (W.true_iff (.bin .slt a b)).mpr h

theorem sgt_false {a b : W} (h : (W.bin .sgt a b).eval M e = 0) :
    ¬EthLib.Base.U256.toSigned (b.eval M e) < EthLib.Base.U256.toSigned (a.eval M e) :=
  fun lt => (W.true_iff (.bin .sgt a b)).mp lt h

/-! ## Steps by hand -/

theorem fail_revert {out : List Piece} : (Tree.revert out).holds K failing M log0 e c := fun _ _ h _ => by
  show _ ≠ none
  rw [h]
  nofun

theorem holds_yes {cond : W} (h : cond.True M e) (hF : F.Hold M e) : Facts.Hold M e ((cond, true) :: F) :=
  hF.cons ⟨fun _ => rfl, fun _ => (W.true_iff cond).mp h⟩

theorem holds_no {cond : W} (h : ¬cond.True M e) (hF : F.Hold M e) : Facts.Hold M e ((cond, false) :: F) :=
  hF.cons ⟨fun h' => absurd ((W.true_iff cond).mpr h') h, fun h' => nomatch h'⟩

/-! ## `mintToTreasury` -/

/-- All words of the array before the position `k` are addresses. -/
def Addresses (data : ByteArray) (base k : Nat) : Prop :=
  ∀ j, j < k → (loadWord data (base + 32 * j) 32).toNat < 2 ^ 160

/-- The words of an array of addresses are those of the addresses. -/
theorem addresses_back {values : List U256} (h : ∀ v ∈ values, v.toNat < 2 ^ 160) :
    (values.map toAddressMasked).map EthLib.Base.Address.toU256 = values := by
  rw [List.map_map]
  exact (List.map_congr_left fun v hv => back_address (h v hv)).trans (List.map_id _)

/-- The next word of an array. -/
theorem next_word {base k : Nat} (h : base + 32 * k < 2 ^ 255) :
    (BitVec.ofNat 256 0x20 + BitVec.ofNat 256 (base + 32 * k) : U256) = BitVec.ofNat 256 (base + 32 * (k + 1)) := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_add, ofNat_toNat (by decide), ofNat_toNat (by omega), ofNat_toNat (by omega)]
  omega

theorem next_number {k : Nat} (h : k < 2 ^ 255) :
    (BitVec.ofNat 256 1 + BitVec.ofNat 256 k : U256) = BitVec.ofNat 256 (k + 1) := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_add, ofNat_toNat (by decide), ofNat_toNat (by omega), ofNat_toNat (by omega)]
  omega

/-- The first word of the array that the first argument points to. -/
theorem first_word {x : U256} (h : x.toNat < 2 ^ 64) :
    (BitVec.ofNat 256 0x24 + x : U256) = BitVec.ofNat 256 (4 + x.toNat + 32 + 32 * 0) := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_add, ofNat_toNat (by decide), ofNat_toNat (by omega)]
  omega

theorem mint_to_treasury_checks_assets : AavePoolEthImpl.mint_to_treasury_checks_assets :=
  fails_of fun M entry entrySubstate calls last call hc path => by
    obtain ⟨has, small, no⟩ := hc
    by_cases free : M.value = 0
    swap
    · exact (good_of_noFunction call (.inl free) (fun _ _ => trivial) (fun _ _ h => by show _ ≠ none; rw [h]; nofun) path)
    refine good_of_fn (f := mintToTreasuryFn) (member 17 rfl) call free has (fun _ _ => trivial) (fun _ l _ => ∃ k n base : Nat,
      l[0]? = some (BitVec.ofNat 256 k) ∧ l[2]? = some (BitVec.ofNat 256 (base + 32 * k)) ∧ l[5]? = some (BitVec.ofNat 256 n) ∧
      k ≤ n ∧ n < 2 ^ 64 ∧ base + 32 * n ≤ M.calldata.size ∧ Addresses M.calldata base k ∧
      ¬Addresses M.calldata base n) ?_ ?_ path
    · intro e hold
      refine ⟨fun _ => fail_revert, fun h1 => ⟨fun _ => fail_revert, fun h2 => ⟨fun h3 => ⟨fun _ => fail_revert, fun h4 =>
        ⟨fun _ => fail_revert, fun h5 _ => ⟨fun _ => fail_revert, fun _ => ⟨fun _ => trivial, fun _ =>
          ⟨fun _ _ _ _ => ⟨trivial, trivial⟩, ?_⟩⟩⟩⟩⟩, fun _ => fail_revert⟩⟩⟩
      have hF := holds_no h1 (holds_no h2 (holds_yes h3 (holds_no h4 (holds_no h5 holds_nil))))
      obtain ⟨values, near, short, fit, count, each⟩ :=
        array_of_test (p := 4) hF call.calldata (by decide +kernel)
      have A := args_of_facts (ts := [.word]) hF has call.calldata (by decide) (by decide) (by decide +kernel) rfl
      have start : calldataWord M.calldata 0 = (cd 4).eval M e := word_at (M := M) (e := e) 0
      refine ⟨0, values.length, 4 + ((cd 4).eval M e).toNat + 32, rfl, ?_, ?_, Nat.zero_le _, short, fit,
        fun j hj => (nomatch hj), fun all => no ⟨.mintToTreasury (values.map toAddressMasked), ?_⟩⟩
      · exact congrArg some (first_word near)
      · obtain ⟨-, -, load⟩ := pointed_sound (p := 4) hF (by decide +kernel)
        exact congrArg some (BitVec.eq_of_toNat_eq (by rw [load, count, ofNat_toNat (by omega)]))
      · refine ⟨_, A, ?_⟩
        rw [start, addresses_back fun v hv => ?_]
        · exact ⟨near, short, fit, count, each⟩
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
          rw [← each i hi]
          exact all i hi
    · rintro i x hx e c hold - ⟨k, n, base, h0, h2, h5, hk, hn, hb, good, bad⟩
      match i, hx with
      | 0, hx =>
        cases hx
        have w0 : e.w 0 = BitVec.ofNat 256 k := Option.some.inj h0
        have w2 : e.w 2 = BitVec.ofNat 256 (base + 32 * k) := Option.some.inj h2
        have w5 : e.w 5 = BitVec.ofNat 256 n := Option.some.inj h5
        have small := call.calldata
        have turn : (W.bin .lt (.var 0) (.var 5)).True M e ↔ k < n := by
          show (e.w 0).toNat < (e.w 5).toNat ↔ _
          rw [w0, w5, ofNat_toNat (by omega), ofNat_toNat (by omega)]
        refine ⟨fun lt => ⟨fun ok => ?_, fun _ => fail_revert⟩, fun last => ?_⟩
        · have lt := turn.mp lt
          have ok := fits_iff.mp ((W.true_iff _).mp ok)
          have load : (W.cdload (.var 2)).eval M e = loadWord M.calldata (base + 32 * k) 32 := by
            show loadWord M.calldata (e.w 2).toNat 32 = _
            rw [w2, ofNat_toNat (by omega)]
          rw [load] at ok
          refine ⟨k + 1, n, base, ?_, ?_, h5, lt, hn, hb, fun j hj => ?_, bad⟩
          · exact congrArg some ((congrArg (BitVec.ofNat 256 1 + ·) w0).trans (next_number (by omega)))
          · exact congrArg some ((congrArg (BitVec.ofNat 256 0x20 + ·) w2).trans (next_word (by omega)))
          · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
            · exact good j hj
            · exact ok
        · have : k = n := Nat.le_antisymm hk (Nat.le_of_not_lt fun h => last (turn.mpr h))
          exact (bad (this ▸ good)).elim
      | i + 1, hx => cases hx

/-! ## `configureEModeCategory` -/

/-- The word at byte `i` after the first member of the struct. -/
abbrev part (i : Nat) : W := .cdload (plus (4 + i) (cd 0x24))

/-- The word of the length of the label. -/
abbrev labelLength : W := .cdload (plus 4 (.bin .add (cd 0x24) (part 0x80)))

/-- The path has checked each member of the struct, and the label. -/
def structTest (F : Facts) : Bool :=
  framedTest 0x6302e0e4 F && (found F (fits (part 0) 0xffff) true && (found F (fits (part 0x20) 0xffff) true &&
    (found F (fits (part 0x40) 0xffff) true && (found F (isBool (part 0x60)) true &&
      (found F (.bin .slt (part 0x80) (plus 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1
          (.bin .sub size (plus 4 (cd 0x24))))) true &&
        (found F (.bin .gt labelLength (.lit 0xffffffffffffffff)) false &&
          found F (.bin .sgt (plus 0x24 (.bin .add (cd 0x24) (part 0x80))) (.bin .sub size labelLength)) false))))))

theorem configure_passes :
    configureEModeCategoryFn.tree.checks anySize.L structTest (known configureEModeCategoryFn.selector) = true := by
  decide +kernel

theorem struct_of_test (hF : F.Hold M e) (has : HasSelector M.calldata 0x6302e0e4) (small : M.calldata.size < 2 ^ 48)
    (ahead : ¬PointsBack M.calldata) (h : structTest F = true) : ∃ call : PoolCall, call.Decodes M.calldata := by
  unfold structTest framedTest at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hl, ht, near, room⟩, m0, m1, m2, m3, l1, l2, l3⟩ := h
  have small' : M.calldata.size < 2 ^ 255 := by omega
  have A := args_of_facts (ts := [.num 8, .word]) hF has small' (by decide) (by decide) hl ht
  have start : calldataWord M.calldata 1 = (cd 0x24).eval M e := word_at (M := M) (e := e) 1
  obtain ⟨hs, hr⟩ := struct_room hF small' near room
  have load : ∀ i, i ≤ 0x80 → (part i).eval M e = loadWord M.calldata (4 + ((cd 0x24).eval M e).toNat + i) 32 := by
    intro i hi
    show loadWord M.calldata (BitVec.ofNat 256 (4 + i) + (cd 0x24).eval M e).toNat 32 = _
    rw [plus_toNat (by omega), Nat.add_right_comm]
  have b0 := Ty.back_eq (M := M) (e := e) (t := .num 16) (x := part 0) rfl fun c hc => by cases hc; exact found_true hF m0
  have b1 := Ty.back_eq (M := M) (e := e) (t := .num 16) (x := part 0x20) rfl fun c hc => by cases hc; exact found_true hF m1
  have b2 := Ty.back_eq (M := M) (e := e) (t := .num 16) (x := part 0x40) rfl fun c hc => by cases hc; exact found_true hF m2
  have b3 := Ty.back_eq (M := M) (e := e) (t := .bool) (x := part 0x60) rfl fun c hc => by cases hc; exact found_true hF m3
  have forward : ((part 0x80).eval M e).toNat < 2 ^ 255 := Nat.lt_of_not_le fun back => ahead (.inr ⟨has, by
    rw [start, ← load 0x80 (by decide)]
    exact back⟩)
  have length : labelLength.eval M e =
      loadWord M.calldata (4 + ((cd 0x24).eval M e).toNat + ((part 0x80).eval M e).toNat) 32 := by
    show loadWord M.calldata (BitVec.ofNat 256 4 + ((cd 0x24).eval M e + (part 0x80).eval M e)).toNat 32 = _
    rw [plus_toNat (by rw [BitVec.toNat_add]; omega), BitVec.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.add_assoc]
  have h2 := gt_false (found_false hF l2)
  have h3 := sgt_false (found_false hF l3)
  have lit : ((W.lit 0xffffffffffffffff).eval M e).toNat = 2 ^ 64 - 1 := by
    show (BitVec.ofNat 256 _).toNat = _
    decide
  rw [length, lit] at h2
  have label := bytes_of_checks (data := M.calldata) (base := 4 + ((cd 0x24).eval M e).toNat)
    (offset := (part 0x80).eval M e) small (by omega) forward
    (congrArg (fun x => _ + (_ - x)) (plus_word 4 ((cd 0x24).eval M e))) (slt_true (found_true hF l1)) h2
    (last := (plus 0x24 (.bin .add (cd 0x24) (part 0x80))).eval M e) (by
      show (BitVec.ofNat 256 0x24 + ((cd 0x24).eval M e + (part 0x80).eval M e)).toNat = _
      rw [plus_toNat (by rw [BitVec.toNat_add]; omega), BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega) (by
      rw [← length]
      exact h3)
  refine ⟨.configureEModeCategory _ (((part 0).eval M e).setWidth 16) (((part 0x20).eval M e).setWidth 16)
    (((part 0x40).eval M e).setWidth 16) (decide ((part 0x60).eval M e ≠ 0))
    (item M.calldata (4 + ((cd 0x24).eval M e).toNat) ((part 0x80).eval M e)), _, (part 0x80).eval M e, A, ?_⟩
  show (calldataWord M.calldata 1).toNat < 2 ^ 64 ∧ 4 + (calldataWord M.calldata 1).toNat + 160 ≤ M.calldata.size ∧
    (List.range 5).map (fun i => loadWord M.calldata (4 + (calldataWord M.calldata 1).toNat + 32 * i) 32) = _ ∧
    BytesAt M.calldata (4 + (calldataWord M.calldata 1).toNat) _ _
  rw [start]
  refine ⟨hs, hr, ?_, label⟩
  show [loadWord M.calldata (4 + ((cd 0x24).eval M e).toNat + 0) 32, loadWord M.calldata (4 + ((cd 0x24).eval M e).toNat + 0x20) 32,
    loadWord M.calldata (4 + ((cd 0x24).eval M e).toNat + 0x40) 32, loadWord M.calldata (4 + ((cd 0x24).eval M e).toNat + 0x60) 32,
    loadWord M.calldata (4 + ((cd 0x24).eval M e).toNat + 0x80) 32] = _
  rw [← load 0 (by decide), ← load 0x20 (by decide), ← load 0x40 (by decide), ← load 0x60 (by decide),
    ← load 0x80 (by decide), show numWord (((part 0).eval M e).setWidth 16) = _ from b0,
    show numWord (((part 0x20).eval M e).setWidth 16) = _ from b1,
    show numWord (((part 0x40).eval M e).setWidth 16) = _ from b2,
    show boolWord (decide ((part 0x60).eval M e ≠ 0)) = _ from b3]

theorem configure_emode_checks_members : AavePoolEthImpl.configure_emode_checks_members :=
  fails_of fun M entry entrySubstate calls last call hc path => by
    obtain ⟨⟨has, small, no⟩, ahead⟩ := hc
    by_cases free : M.value = 0
    swap
    · exact (good_of_noFunction call (.inl free) (fun _ _ => trivial) (fun _ _ h => by show _ ≠ none; rw [h]; nofun) path)
    exact good_of_fn (f := configureEModeCategoryFn) (member 26 rfl) call free has (fun _ _ => trivial)
      (fun _ _ _ => False)
      (fun e hold => Tree.holds_of_checks hold (fun F hF h => no (struct_of_test hF has small ahead h)) configure_passes
        (known_hold (by decide) call free has))
      (fun _ _ _ _ _ _ _ h => h.elim) path

/-! ## `multicall` -/

/-- Element `j` of the array at `base` is a byte string inside the calldata. -/
def ElementOk (data : ByteArray) (base j : Nat) : Prop :=
  BytesAt data base (loadWord data (base + 32 * j) 32) (item data base (loadWord data (base + 32 * j) 32))

/-- The array of `n` elements at `base`, of which not all are byte strings. -/
structure SomeBad (data : ByteArray) (n base : Nat) : Prop where
  short : n < 2 ^ 64
  fits : base + 32 * n ≤ data.size
  ahead : ∀ j, j < n → (loadWord data (base + 32 * j) 32).toNat < 2 ^ 255
  bad : ¬∀ j, j < n → ElementOk data base j

/-- What the loops of `multicall` keep. -/
def BatchInv (data : ByteArray) : Nat → List U256 → Prop
  | 0, l => ∃ n base : Nat, l[5]? = some (BitVec.ofNat 256 n) ∧ l[6]? = some (BitVec.ofNat 256 base) ∧ SomeBad data n base
  | 1, l => ∃ k n base : Nat, l[0]? = some (BitVec.ofNat 256 k) ∧ l[3]? = some (BitVec.ofNat 256 n) ∧
      l[4]? = some (BitVec.ofNat 256 base) ∧ SomeBad data n base ∧ k ≤ n ∧ ∀ j, j < k → ElementOk data base j
  | _, _ => False

/-- A turn of the loop of `multicall` goes back to its head. -/
def turned (s : SFrame) : Bool :=
  Nat.beq s.pc 1 && listSame W.same s.stack [plus 1 (.var 0), .lit 0x80, .lit 0xa0, .var 3, .var 4, .lit 0x90f, .var 6]

theorem multicall_checks_elements : AavePoolEthImpl.multicall_checks_elements :=
  fails_of fun M entry entrySubstate calls last call hc path => by
    obtain ⟨⟨has, small, no⟩, ahead⟩ := hc
    by_cases free : M.value = 0
    swap
    · exact (good_of_noFunction call (.inl free) (fun _ _ => trivial) (fun _ _ h => by show _ ≠ none; rw [h]; nofun) path)
    refine good_of_fn (f := multicallFn) (member 16 rfl) call free has (fun _ _ => trivial)
      (fun i l _ => BatchInv M.calldata i l) ?_ ?_ path
    · intro e hold
      refine ⟨fun _ => fail_revert, fun h1 => ⟨fun _ => fail_revert, fun h2 => ⟨fun h3 => ⟨fun _ => fail_revert, fun h4 =>
        ⟨fun _ => fail_revert, fun h5 => ?_⟩⟩, fun _ => fail_revert⟩⟩⟩
      have hF := holds_no h1 (holds_no h2 (holds_yes h3 (holds_no h4 (holds_no h5 holds_nil))))
      obtain ⟨values, near, short, fit, count, each⟩ :=
        array_of_test (p := 4) hF call.calldata (by decide +kernel)
      have A := args_of_facts (ts := [.word]) hF has call.calldata (by decide) (by decide) (by decide +kernel) rfl
      have start : calldataWord M.calldata 0 = (cd 4).eval M e := word_at (M := M) (e := e) 0
      obtain ⟨-, -, load⟩ := pointed_sound (p := 4) hF (by decide +kernel)
      have number : (W.cdload (plus 4 (cd 4))).eval M e = BitVec.ofNat 256 values.length :=
        BitVec.eq_of_toNat_eq (by rw [load, count, ofNat_toNat (by omega)])
      have inv : SomeBad M.calldata values.length (4 + ((cd 4).eval M e).toNat + 32) := by
        refine ⟨short, fit, fun j hj => Nat.lt_of_not_le fun back => ahead (.inl ⟨has, j, ?_, ?_⟩), fun all => no ⟨.multicall
          ((List.range values.length).map fun j => item M.calldata (4 + ((cd 4).eval M e).toNat + 32)
            (loadWord M.calldata (4 + ((cd 4).eval M e).toNat + 32 + 32 * j) 32)), _, A, ?_⟩⟩
        · rw [start, count]; exact hj
        · rw [start]; exact back
        · rw [start]
          refine ⟨near, ?_, ?_, ?_, fun i hi => ?_⟩
          · rw [List.length_map, List.length_range]; exact short
          · rw [List.length_map, List.length_range]; exact fit
          · rw [List.length_map, List.length_range]; exact count
          · rw [List.length_map, List.length_range] at hi
            rw [List.getElem_map, List.getElem_range]
            exact all i hi
      exact ⟨fun _ => ⟨values.length, _, congrArg some number, congrArg some (first_word near), inv⟩,
        fun _ => ⟨0, values.length, _, rfl, congrArg some number, congrArg some (first_word near), inv, Nat.zero_le _,
          fun j hj => nomatch hj⟩⟩
    · intro i x hx e c hold _ inv
      match i, hx with
      | 0, hx =>
        cases hx
        obtain ⟨n, base, h5, h6, bad⟩ := inv
        exact ⟨fun _ => ⟨n, base, h5, h6, bad⟩, fun _ => ⟨0, n, base, rfl, h5, h6, bad, Nat.zero_le _,
          fun j hj => nomatch hj⟩⟩
      | 1, hx =>
        cases hx
        obtain ⟨k, n, base, h0, h3, h4, bad, hk, good⟩ := inv
        have w0 : e.w 0 = BitVec.ofNat 256 k := Option.some.inj h0
        have w3 : e.w 3 = BitVec.ofNat 256 n := Option.some.inj h3
        have w4 : e.w 4 = BitVec.ofNat 256 base := Option.some.inj h4
        have fits := bad.fits
        have short := bad.short
        have turn : (W.bin .lt (.var 0) (.var 3)).True M e ↔ k < n := by
          show (e.w 0).toNat < (e.w 3).toNat ↔ _
          rw [w0, w3, ofNat_toNat (by omega), ofNat_toNat (by omega)]
        refine ⟨fun lt => ⟨fun h1 => ⟨fun _ => fail_revert, fun h2 => ⟨fun _ => fail_revert, fun h3' => ?_⟩⟩,
          fun _ => fail_revert⟩, fun last => ?_⟩
        · have lt := turn.mp lt
          have at_ : (W.bin .add (.var 4) (.bin .mul (.lit 0x20) (.var 0))).eval M e = BitVec.ofNat 256 (base + 32 * k) := by
            show e.w 4 + BitVec.ofNat 256 0x20 * e.w 0 = _
            refine BitVec.eq_of_toNat_eq ?_
            rw [w0, w4, BitVec.toNat_add, BitVec.toNat_mul, ofNat_toNat (n := base) (by omega),
              ofNat_toNat (n := k) (by omega), ofNat_toNat (n := 0x20) (by decide), ofNat_toNat (by omega)]
            omega
          have off : (W.cdload (.bin .add (.var 4) (.bin .mul (.lit 0x20) (.var 0)))).eval M e =
              loadWord M.calldata (base + 32 * k) 32 := by
            show loadWord M.calldata (W.eval M e (.bin .add (.var 4) (.bin .mul (.lit 0x20) (.var 0)))).toNat 32 = _
            rw [at_, ofNat_toNat (by omega)]
          have ahead := bad.ahead k lt
          have h1 := slt_true ((W.true_iff _).mp h1)
          have h2 := Nat.le_of_not_lt h2
          generalize hw : loadWord M.calldata (base + 32 * k) 32 = w at *
          have sum : (e.w 4 + w).toNat = base + w.toNat := by rw [w4, plus_toNat (by omega)]
          have length : (W.cdload (.bin .add (.var 4) (.cdload (.bin .add (.var 4) (.bin .mul (.lit 0x20)
              (.var 0)))))).eval M e = loadWord M.calldata (base + w.toNat) 32 := by
            show loadWord M.calldata (e.w 4 + W.eval M e (.cdload (.bin .add (.var 4) (.bin .mul (.lit 0x20)
              (.var 0))))).toNat 32 = _
            rw [off, sum]
          have lit : ((W.lit 0xffffffffffffffff).eval M e).toNat = 2 ^ 64 - 1 := by
            show (BitVec.ofNat 256 _).toNat = _
            decide
          rw [length, lit] at h2
          have now : ElementOk M.calldata base k := by
            unfold ElementOk
            rw [hw]
            refine bytes_of_checks small (by omega) ahead (congrArg (fun x => _ + (_ - x)) w4) (off ▸ h1) h2
              (last := BitVec.ofNat 256 0x20 + (e.w 4 + w)) ?_ ?_
            · rw [plus_toNat (by omega), sum]; omega
            · intro lt'
              refine h3' ?_
              show EthLib.Base.U256.toSigned (BitVec.ofNat 256 M.calldata.size - W.eval M e (.cdload (.bin .add (.var 4)
                (.cdload (.bin .add (.var 4) (.bin .mul (.lit 0x20) (.var 0))))))) < EthLib.Base.U256.toSigned
                (BitVec.ofNat 256 0x20 + (e.w 4 + W.eval M e (.cdload (.bin .add (.var 4) (.bin .mul (.lit 0x20)
                (.var 0))))))
              rw [length, off]
              exact lt'
          refine Tree.holds_of_returns (ok := turned) (fun s c' ok => ?_) (by decide +kernel)
          obtain ⟨pc, stack⟩ := Bool.and_eq_true_iff.mp ok
          rw [Nat.eq_of_beq_eq_true pc, eq_of_listSame W.eq_of_same stack]
          refine ⟨k + 1, n, base, congrArg some ((congrArg (BitVec.ofNat 256 1 + ·) w0).trans (next_number (by omega))),
            h3, h4, bad, lt, fun j hj => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
          · exact good j hj
          · exact now
        · have : k = n := Nat.le_antisymm hk (Nat.le_of_not_lt fun h => last (turn.mpr h))
          exact (bad.bad (this ▸ good)).elim
      | 2, hx => exact inv.elim
      | i + 3, hx => cases hx

end AaveV3EthereumVerify.Proofs.Pool
