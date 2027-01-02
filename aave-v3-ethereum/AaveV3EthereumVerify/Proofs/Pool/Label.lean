import AaveV3EthereumVerify.Proofs.Pool.Slots
import AaveV3EthereumVerify.Proofs.Pool.Writes

/-!
# I-8: every write of the code itself (`AaveV3EthereumVerify.Proofs.Pool.Label`)

`configureEModeCategory` writes the words of the label in two loops. The first one wipes the words that the old label
had more than the new one, and its length is a word of the storage. So the loop may be longer than any real message,
and then it may come to the slot of the label itself. What the loop keeps speaks of the gas for that reason.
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

/-! ## What the loops keep -/

/-- The first word of a string of 32 bytes or more in the slot `slot`, as a number. -/
abbrev textAt (slot : U256) : Nat := (keccak (wordBytes slot)).toNat

/-- The loop at `0x4f8c` is at word `i` of the label, and the old label has `n` words. -/
structure Wiping (M : Msg) (l : List U256) (g : Nat) (w : World) (id : BitVec 8) (i n : Nat) : Prop where
  now : l[0]? = some (chunkSlot (World.labelSlot id) i)
  last : l[1]? = some (chunkSlot (World.labelSlot id) n)
  label : l[6]? = some (World.labelSlot id)
  length : ∃ x, l[8]? = some x ∧ x.toNat < 2 ^ 64
  room : textAt (World.labelSlot id) + i < 2 ^ 256
  most : n ≤ 2 ^ 250
  gas : g + i ≤ M.gas + 2 ^ 60
  /-- The length is still there, or the loop has come to the slot of the label. -/
  old : 32 * n ≤ (w.storage (World.labelSlot id)).toNat / 2 + 31 ∨
    ∃ j, j < i ∧ chunkSlot (World.labelSlot id) j = World.labelSlot id ∧ w.storage (World.labelSlot id) = 0

/-- The loop at `0x500a` is at word `i` of the new label. -/
structure Copying (l : List U256) (id : BitVec 8) (i : Nat) : Prop where
  offset : l[0]? = some (natWord (32 * i))
  now : l[1]? = some (chunkSlot (World.labelSlot id) i)
  label : l[5]? = some (World.labelSlot id)
  length : ∃ x y, l[2]? = some x ∧ l[7]? = some y ∧ 32 * i ≤ x.toNat ∧ x.toNat % 32 = 0 ∧ x.toNat ≤ y.toNat ∧
    y.toNat < 2 ^ 64

/-- What holds at the two loops. -/
def LabelInv (M : Msg) : Nat → List U256 → Nat → Cfg → Prop
  | 0, l, g, c => ∃ id i n, id ≠ 0 ∧ Wiping M l g c.w id i n
  | 1, l, _, _ => ∃ id i, id ≠ 0 ∧ Copying l id i
  | _, _, _, _ => False

/-! ## Numbers of slots -/

theorem chunk_nat {slot : U256} {i : Nat} (h : textAt slot + i < 2 ^ 256) : (chunkSlot slot i).toNat = textAt slot + i := by
  unfold chunkSlot natWord
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt h]

theorem chunk_next (slot : U256) (i : Nat) : BitVec.ofNat 256 1 + chunkSlot slot i = chunkSlot slot (i + 1) := by
  unfold chunkSlot natWord
  refine BitVec.eq_of_toNat_eq ?_
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem chunk_zero (slot : U256) : chunkSlot slot 0 = keccak (wordBytes slot) := BitVec.add_zero _

/-- The loop goes on only below the end, so no slot of the label runs over the end of the storage. -/
theorem chunk_lt {slot : U256} {i n : Nat} (room : textAt slot + i < 2 ^ 256) (most : n ≤ 2 ^ 250)
    (lt : (chunkSlot slot i).toNat < (chunkSlot slot n).toNat) : i < n ∧ textAt slot + (i + 1) < 2 ^ 256 := by
  rw [chunk_nat room] at lt
  have top := (chunkSlot slot n).isLt
  have := (keccak (wordBytes slot)).isLt
  have value : (chunkSlot slot n).toNat = (textAt slot + n) % 2 ^ 256 := by
    unfold chunkSlot natWord
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
  rw [value] at lt top
  by_cases h : textAt slot + n < 2 ^ 256
  · rw [Nat.mod_eq_of_lt h] at lt
    omega
  · have : (textAt slot + n) % 2 ^ 256 = textAt slot + n - 2 ^ 256 := by
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h), Nat.mod_eq_of_lt (by unfold textAt at *; omega)]
    omega

/-- A label that comes to its own slot has at least `2 ^ 65` words before it. -/
theorem own_slot_far {id : BitVec 8} {j : Nat} (room : textAt (World.labelSlot id) + j < 2 ^ 256)
    (own : chunkSlot (World.labelSlot id) j = World.labelSlot id) : 2 ^ 65 ≤ j := by
  have h := (far_apart id).2
  have at_ := congrArg BitVec.toNat own
  rw [chunk_nat room] at at_
  unfold textAt at *
  rw [← at_] at h
  omega

/-- One turn of the wiping loop writes what a rule allows. -/
theorem wiping_owns {l : List U256} {g : Nat} {id : BitVec 8} {i n : Nat} (has : HasSelector M.calldata 0x6302e0e4)
    (some : id ≠ 0) (inv : Wiping M l g w id i n) (lt : i < n) :
    OwnWrite M w (w.store (chunkSlot (World.labelSlot id) i) 0) := by
  rcases inv.old with old | ⟨j, before, own, zero⟩
  · exact .label has id some i (.inr (by omega)) 0
  · have far := own_slot_far (by have := inv.room; omega) own
    refine .wipe has id some i j before (Nat.lt_of_lt_of_le lt inv.most) own zero fun real => ?_
    have := real.gas
    have := inv.gas
    omega

theorem wiping_next {l l' : List U256} {g g' : Nat} {id : BitVec 8} {i n : Nat} (inv : Wiping M l g w id i n)
    (room : textAt (World.labelSlot id) + (i + 1) < 2 ^ 256) (less : g' < g)
    (now : l'[0]? = .some (chunkSlot (World.labelSlot id) (i + 1)))
    (same : l'[1]? = l[1]? ∧ l'[6]? = l[6]? ∧ l'[8]? = l[8]?) :
    Wiping M l' g' (w.store (chunkSlot (World.labelSlot id) i) 0) id (i + 1) n := by
  refine ⟨now, same.1.trans inv.last, same.2.1.trans inv.label, same.2.2 ▸ inv.length, room, inv.most, ?_, ?_⟩
  · have := inv.gas
    omega
  · by_cases own : World.labelSlot id = chunkSlot (World.labelSlot id) i
    · exact .inr ⟨i, Nat.lt_succ_self i, own.symm, ite_eq_left own⟩
    · have kept : (w.store (chunkSlot (World.labelSlot id) i) 0).storage (World.labelSlot id) =
        w.storage (World.labelSlot id) := ite_eq_right own
      rw [kept]
      exact inv.old.imp (fun h => h) fun ⟨j, before, h⟩ => ⟨j, Nat.lt_succ_of_lt before, h⟩

/-! ## The two loops -/

/-- The last writes of the function: the slot of the label, and the flag. -/
theorem finish_label {K : SFrame → Cfg → Prop} (has : HasSelector M.calldata 0x6302e0e4) {id : BitVec 8} (some : id ≠ 0)
    {slot v : W} (hs : slot.eval M e = World.labelSlot id) :
    (Tree.sstore slot v <| .tstore G (.lit 0) <| .stop []).holds K (owning M) M log0 e c := by
  refine holds_write ?_ (holds_flag ?_ fun _ _ _ _ _ _ => trivial)
  · rw [hs]
    exact .category ⟨_, by decide, has⟩ id some 1 (by decide) _
  · rw [guard_slot]
    exact .flag ⟨_, by decide, has⟩ false

/-- The length of a label, cut to whole words. -/
theorem whole_words (x : U256) : (x &&& BitVec.ofNat 256
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0).toNat = x.toNat - x.toNat % 32 := by
  rw [BitVec.toNat_and, ofNat_toNat (by decide)]
  exact and_mask (j := 5) x.isLt (by decide) (by decide)

theorem wipe_loop {g : Nat} (has : HasSelector M.calldata 0x6302e0e4)
    (inv : LabelInv M 0 ((⟨0x4f8c, [none, none, none, none, none, some 0x4fca, none, none, none, some 0x20be, none, none,
      none, some 0x40c, none]⟩ : Place).vars e) g c) :
    configureEModeCategoryLoop0.holds (fun s c' => ∀ g' < g, LabelInv M s.pc (s.stack.map (W.eval M e)) g' c')
      (owning M) M log0 e c := by
  obtain ⟨id, i, n, nonzero, inv⟩ := inv
  have w0 : e.w 0 = chunkSlot (World.labelSlot id) i := Option.some.inj inv.now
  have w1 : e.w 1 = chunkSlot (World.labelSlot id) n := Option.some.inj inv.last
  have w6 : e.w 6 = World.labelSlot id := Option.some.inj inv.label
  obtain ⟨x, hx, short⟩ := inv.length
  have w8 : e.w 8 = x := Option.some.inj hx
  refine ⟨fun lt => ?_, fun _ => ⟨fun _ g' _ => ⟨id, 0, nonzero, rfl, ?_, congrArg some w6, _, _, rfl, rfl, Nat.zero_le _,
    ?_, ?_, ?_⟩, fun _ => ⟨fun _ => finish_label has nonzero w6, fun _ => finish_label has nonzero w6⟩⟩⟩
  · have lt : (e.w 0).toNat < (e.w 1).toNat := lt
    rw [w0, w1] at lt
    obtain ⟨below, room⟩ := chunk_lt inv.room inv.most lt
    have own := wiping_owns has nonzero inv below
    rw [← w0] at own
    refine holds_write own fun g' less => ⟨id, i + 1, n, nonzero, ?_⟩
    have next := wiping_next (l' := [BitVec.ofNat 256 1 + e.w 0, e.w 1, e.w 2, e.w 3, e.w 4, BitVec.ofNat 256 0x4fca,
      e.w 6, e.w 7, e.w 8, BitVec.ofNat 256 0x20be, e.w 10, e.w 11, e.w 12, BitVec.ofNat 256 0x40c, e.w 14]) inv room
      less (congrArg some (by rw [w0]; exact chunk_next _ _)) ⟨rfl, rfl, rfl⟩
    rw [← w0] at next
    exact next
  · show some (keccak (wordBytes (e.w 6))) = _
    rw [w6, chunk_zero]
  · show (e.w 8 &&& BitVec.ofNat 256 _).toNat % 32 = 0
    rw [whole_words]
    omega
  · show (e.w 8 &&& BitVec.ofNat 256 _).toNat ≤ (e.w 8).toNat
    rw [whole_words]
    omega
  · show (e.w 8).toNat < _
    rw [w8]
    exact short

theorem copy_loop {g : Nat} (has : HasSelector M.calldata 0x6302e0e4)
    (inv : LabelInv M 1 ((⟨0x500a, [none, none, none, none, none, none, none, none, some 0x20be, none, none, none,
      some 0x40c, none]⟩ : Place).vars e) g c) :
    configureEModeCategoryLoop1.holds (fun s c' => ∀ g' < g, LabelInv M s.pc (s.stack.map (W.eval M e)) g' c')
      (owning M) M log0 e c := by
  obtain ⟨id, i, nonzero, inv⟩ := inv
  have w0 : e.w 0 = natWord (32 * i) := Option.some.inj inv.offset
  have w1 : e.w 1 = chunkSlot (World.labelSlot id) i := Option.some.inj inv.now
  have w5 : e.w 5 = World.labelSlot id := Option.some.inj inv.label
  obtain ⟨x, y, h2, h7, below, whole, le, short⟩ := inv.length
  have w2 : e.w 2 = x := Option.some.inj h2
  have w7 : e.w 7 = y := Option.some.inj h7
  have own : 32 * i < y.toNat → ∀ v, OwnWrite M c.w (c.w.store (e.w 1) v) := fun h v => by
    rw [w1]
    exact .label has id nonzero i (.inl (by omega)) v
  have v0 : (e.w 0).toNat = 32 * i := by rw [w0]; exact ofNat_toNat (by omega)
  refine ⟨fun lt => ?_, fun _ => ⟨fun lt => ?_, fun _ => finish_label has nonzero w5⟩⟩
  · have lt : (e.w 0).toNat < (e.w 2).toNat := lt
    rw [v0, w2] at lt
    refine holds_write (own (by omega) _) fun g' _ => ⟨id, i + 1, nonzero, ?_, ?_, congrArg some w5, x, y, congrArg some w2,
      congrArg some w7, ?_, whole, le, short⟩
    · show some (BitVec.ofNat 256 0x20 + e.w 0) = _
      rw [w0]
      refine congrArg some (BitVec.eq_of_toNat_eq ?_)
      unfold natWord
      rw [BitVec.toNat_add, ofNat_toNat (n := 0x20) (by decide), ofNat_toNat (n := 32 * i) (by omega),
        ofNat_toNat (n := 32 * (i + 1)) (by omega)]
      omega
    · show some (BitVec.ofNat 256 1 + e.w 1) = _
      rw [w1, chunk_next]
    · omega
  · have lt : (e.w 2).toNat < (e.w 7).toNat := lt
    rw [w2, w7] at lt
    exact holds_write (own (by omega) _) (finish_label has nonzero w5)

/-! ## The way to the loops -/

/-- The slot of the label, the first slot of its words, and the length of the new label. -/
def LABEL : W := plus 1 CATEGORY
def TEXT : W := .hash1 LABEL
def LENGTH : W := .cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24)))))

/-- The words that hold `length` bytes, and the slot after them. -/
def wordsOf (length : W) : W := .bin .shr (.lit 5) (plus 0x1f length)
def slotAfter (length : W) : W := .bin .add TEXT (wordsOf length)

/-- The length of the old label, from the word number `i`: a long label and a short one. -/
def oldLength (i : Nat) : List W := [.bin .shr (.lit 1) (.var i), low' (.bin .shr (.lit 1) (.var i)) 0x7f]

/-- The path comes to one of the loops as it should. -/
def arrives (k : Know) (s : SFrame) : Bool :=
  knowsTrue k NOT_ZERO && (k.facts.find (.bin .gt LENGTH (.lit 0xffffffffffffffff)) == some false &&
    match s.pc, s.stack with
    | 0, a :: b :: _ :: _ :: _ :: _ :: l :: _ :: n :: _ =>
      (a.same TEXT || a.same (slotAfter LENGTH)) && (l.same LABEL && (n.same LENGTH &&
        readOf k LABEL fun i => (oldLength i).any fun old => b.same (slotAfter old)))
    | 1, a :: b :: x :: _ :: _ :: l :: _ :: n :: _ =>
      a.same (.lit 0) && (b.same TEXT && (x.same (.bin .and LENGTH (.lit
        0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) && (l.same LABEL && n.same LENGTH)))
    | _, _ => false)

theorem configure_arrives :
    configureEModeCategoryTree.follow anySize.L owningPlan arrives (.start (known 0x6302e0e4) none) = true := by
  decide +kernel

theorem eval_label : LABEL.eval M e = World.labelSlot (idOf M) := eval_member

theorem eval_text : TEXT.eval M e = keccak (wordBytes (World.labelSlot (idOf M))) := by
  show keccak (wordBytes (LABEL.eval M e)) = _
  rw [eval_label]

theorem eval_after (length : W) : (slotAfter length).eval M e =
    chunkSlot (World.labelSlot (idOf M)) ((wordsOf length).eval M e).toNat := by
  show TEXT.eval M e + (wordsOf length).eval M e = _
  unfold chunkSlot natWord
  rw [eval_text, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem shr_nat {n : Nat} (hn : n < 256) (x : U256) :
    (EthLib.Execution.Evm.bitwiseShr (BitVec.ofNat 256 n) x).toNat = x.toNat / 2 ^ n := by
  unfold EthLib.Execution.Evm.bitwiseShr
  rw [ofNat_toNat (Nat.lt_trans hn (by decide)), ite_eq_left hn, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem words_nat {length : W} (h : (length.eval M e).toNat < 2 ^ 255 + 1) :
    ((wordsOf length).eval M e).toNat = ((length.eval M e).toNat + 31) / 32 := by
  show (EthLib.Execution.Evm.bitwiseShr (BitVec.ofNat 256 5) (BitVec.ofNat 256 0x1f + length.eval M e)).toNat = _
  rw [shr_nat (by decide), BitVec.toNat_add, ofNat_toNat (by decide), Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  rfl

theorem old_short {i : Nat} {old : W} (h : old ∈ oldLength i) : (old.eval M e).toNat ≤ (e.w i).toNat / 2 := by
  have half : ((W.bin .shr (.lit 1) (.var i)).eval M e).toNat = (e.w i).toNat / 2 := shr_nat (by decide) _
  simp only [oldLength, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact Nat.le_of_eq half
  · show ((W.bin .shr (.lit 1) (.var i)).eval M e &&& BitVec.ofNat 256 0x7f).toNat ≤ _
    rw [BitVec.toNat_and, half]
    exact Nat.and_le_left

theorem arrives_sound {s : SFrame} (known : Knows S M k e c) (h : arrives k s = true) {g : Nat} (le : g ≤ M.gas) :
    LabelInv M s.pc (s.stack.map (W.eval M e)) g c := by
  obtain ⟨pc, stack⟩ := s
  unfold arrives at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨nonzero, short, h⟩ := h
  have nonzero := id_ne_zero (knowsTrue_sound known nonzero)
  have short : (LENGTH.eval M e).toNat < 2 ^ 64 := by
    have := (Facts.find_sound known.facts (beq_iff_eq.mp short)).not.mpr (by decide)
    have := mt (W.true_iff _).mp this
    have : ¬(BitVec.ofNat 256 0xffffffffffffffff).toNat < (LENGTH.eval M e).toNat := this
    rw [ofNat_toNat (by decide)] at this
    omega
  have room : textAt (World.labelSlot (idOf M)) + 2 ^ 60 ≤ 2 ^ 256 := (far_apart (idOf M)).1
  dsimp only at h ⊢
  split at h
  · rename_i a b _ _ _ _ l _ n _
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨ha, hl, hn, hb⟩ := h
    obtain ⟨i, hb, read⟩ := readOf_sound known hb
    obtain ⟨old, mem, hb⟩ := List.any_eq_true.mp hb
    have small := old_short (M := M) (e := e) mem
    have word := (e.w i).isLt
    have count := words_nat (M := M) (e := e) (length := old) (by omega)
    have read : e.w i = c.w.storage (World.labelSlot (idOf M)) := by rw [← eval_label (e := e)]; exact read
    obtain ⟨first, ha, le'⟩ : ∃ first, a.eval M e = chunkSlot (World.labelSlot (idOf M)) first ∧ first ≤ 2 ^ 59 := by
      rcases ha with ha | ha
      · exact ⟨0, by rw [W.eq_of_same ha, eval_text, chunk_zero], by decide⟩
      · refine ⟨_, by rw [W.eq_of_same ha, eval_after], ?_⟩
        rw [words_nat (by omega)]
        omega
    refine ⟨idOf M, first, ((wordsOf old).eval M e).toNat, nonzero, congrArg some ha, ?_, ?_, ⟨_, rfl, ?_⟩, by omega,
      by omega, by omega, .inl ?_⟩
    · rw [W.eq_of_same hb, ← eval_after]
      rfl
    · rw [W.eq_of_same hl, ← eval_label (e := e)]
      rfl
    · rw [W.eq_of_same hn]
      exact short
    · rw [count, ← read]
      omega
  · simp only [Bool.and_eq_true] at h
    obtain ⟨ha, hb, hx, hl, hn⟩ := h
    refine ⟨idOf M, 0, nonzero, ?_, ?_, ?_, LENGTH.eval M e &&& BitVec.ofNat 256
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, LENGTH.eval M e, ?_, ?_, Nat.zero_le _, ?_, ?_,
      short⟩
    · rw [W.eq_of_same ha]; rfl
    · rw [W.eq_of_same hb, chunk_zero, ← eval_text (e := e)]; rfl
    · rw [W.eq_of_same hl, ← eval_label (e := e)]; rfl
    · rw [W.eq_of_same hx]; rfl
    · rw [W.eq_of_same hn]; rfl
    · rw [whole_words]; omega
    · rw [whole_words]; omega
  · cases h

/-! ## I-8 -/

theorem i8_direct_write_set : AavePoolEthImpl.i8_direct_write_set := by
  intro M state substate calls evm after call ⟨entry, entrySubstate, entered, path⟩ running step
  refine (Good.wrote (p := anySize) (M := M) (Q := owning M) (calls := calls) ?_) running after step
  by_cases no : NoFunction M
  · exact good_of_noFunction call no (fun _ _ => trivial) (fun _ _ _ => trivial) path
  have no := not_or.mp no
  have free : M.value = 0 := Classical.not_not.mp no.1
  by_cases first : HasSelector M.calldata INITIALIZE
  · exact good_of_fn initialize_mem call free first (fun _ _ => trivial) (fun _ _ _ => False)
      (fun _ _ => initialize_owns first) (fun i x hx => by simp [initializeFn] at hx) path
  by_cases label : HasSelector M.calldata 0x6302e0e4
  · refine good_of_fn_gas (f := configureEModeCategoryFn) (member 26 rfl) call free label (fun _ _ => trivial)
      (LabelInv M) (fun e hold => ?_) (fun i x hx e c g hold _ inv => ?_) path
    · exact Tree.holds_of_follow (S := { slot := G_SLOT, start := .of entry M.currentTarget }) fits_writes hold
        (fun _ _ _ h known _ _ le => arrives_sound known h le) configure_arrives
        (knows_start rfl (known_hold (by decide) call free label) (fun _ h => nomatch h)) trivial
    · match i, hx with
      | 0, hx => cases hx; exact wipe_loop label inv
      | 1, hx => cases hx; exact copy_loop label inv
  · refine good_of_tests call nothingHeld (flag := none) fits_writes rfl trivial (fun _ _ => trivial)
      (fun _ _ _ => trivial) (fun _ _ h => nomatch h) (fun f hf has => ?_) path
    have := List.all_eq_true.mp writes_pass f hf
    rw [Bool.or_eq_true, List.contains_iff_mem] at this
    refine this.resolve_left fun mem => ?_
    simp only [BY_HAND, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with h | h
    · rw [h] at has; exact first has
    · rw [h] at has; exact label has

end AaveV3EthereumVerify.Proofs.Pool
