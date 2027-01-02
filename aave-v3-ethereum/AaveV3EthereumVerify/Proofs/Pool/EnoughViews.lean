import AaveV3EthereumVerify.Proofs.Pool.AllGetters
import AaveV3EthereumVerify.Proofs.Pool.Enough

/-!
# The getters get to their end (`AaveV3EthereumVerify.Proofs.Pool.EnoughViews`)

Three getters have loops, and the number of their turns is in the storage: the length of a label, and the number of the
reserves. `Affordable` bounds both. So the executor stops after each read of such a word (`Known`), and goes on with this
bound: a label of at most 1,024 bytes takes up to 32 turns of 2,200 gas, and a list of at most 128 reserves as many turns of
4,700 gas.
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Base (U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.AavePoolEthImpl
open AaveV3EthereumVerify.Proofs.Sym
open AaveV3EthereumVerify.Code.AavePoolEthImpl

variable {M : Msg} {e : Env} {w : World} {text : ByteArray}

/-! ## The labels -/

namespace Label

/-- What is known of the word in the slot of a label with 32 to 1,024 bytes, and of a shorter one. -/
def long (v : W) : Facts := [(odd v, true), notAbove 1024 (half v)]
def short (v : W) : Facts := [(odd v, false)]

theorem long_holds {v : W} (h : v.eval M e = stringWord text) (least : 32 ≤ text.size) (most : text.size ≤ 1024) :
    (long v).Hold M e := by
  have size := stringWord_long least (by omega)
  have o := odd_toNat (M := M) (e := e) v
  have hf := half_toNat (M := M) (e := e) v
  rw [h, size] at o hf
  refine holds_cons (fun zero => ?_) <| (holds_nil (M := M) (e := e)).cons (Sym.gt_false (by decide) (by omega))
  rw [zero] at o
  have : (0 : U256).toNat = 0 := rfl
  omega

theorem short_holds {v : W} (h : v.eval M e = stringWord text) (most : text.size < 32) : (short v).Hold M e := by
  have size := stringWord_short most
  have o := odd_toNat (M := M) (e := e) v
  rw [h, size] at o
  intro f hf
  rw [List.mem_singleton.mp hf]
  refine ⟨fun ne => absurd (BitVec.eq_of_toNat_eq (o.trans ?_)) ne, fun h => nomatch h⟩
  show _ = 0
  omega

/-- The two reads of the slot: for the size of the copy in memory, and for the copy itself. -/
def reads (X : W → Facts) : List Known :=
  [⟨0x1230, .sload slot, fun i => X (.var i)⟩, ⟨0x1260, .sload slot, fun i => X (.var i)⟩]

/-- Variable 0 is the address of the next word of the copy, 2 where the label ends, and 3 its size. -/
def loop : Paced where
  point := {
    pc := 0x1296
    stack := [.var 0, .var 1, .var 2, .var 3, .var 4, .lit 0x80, .lit 0x60, .var 7, .lit 0x53c, .var 9]
    facts := [notBelow 0xa0 (.var 0)]
    cells := [(.lit 0x80, .word (.var 3)), (.lit 0x40, .word (plus 0xa0 (up (.var 3))))] }
  counter := .var 0
  limit := .var 2
  step := 0x20
  most := 0xa0 + 1024
  each := 70
  rest := 0
  ramps := [(.var 3, 1024, 0)]

theorem loop_made : Paced.made (paced (2 ^ 20) (2 ^ 16)) [loop] = true := by decide +kernel

theorem loop_first_long : Paced.learnTest (paced (2 ^ 20) (2 ^ 16)) [loop] STEPS 500000 10000 false false [] (reads long)
    { facts := known 0x2083e183 } = true := by decide +kernel

theorem loop_first_short : Paced.learnTest (paced (2 ^ 20) (2 ^ 16)) [loop] STEPS 500000 10000 false false [] (reads short)
    { facts := known 0x2083e183 } = true := by decide +kernel

theorem loop_turn : Paced.turnTest (paced (2 ^ 20) (2 ^ 16)) [loop] STEPS 10000 false false 0 = true := by decide +kernel

/-- The slot of the label, whatever the reads give. -/
theorem slot_is {id : BitVec 8} {sel : Nat} (A : Args M.calldata sel [numWord id]) : slot.eval M e = World.labelSlot id :=
  have a0 : (cd 4).eval M e = numWord id := args_word A 0 rfl
  slot_number_plus (holds_cons (fits_num a0) holds_nil) (b := cd 4) (n := 1) (p := 0x37) (by decide +kernel) a0

/-- What the executor may use after a read of the slot. -/
theorem reads_hold {id : BitVec 8} {sel : Nat} {k : Known} {i : Nat} (A : Args M.calldata sel [numWord id])
    (read : k.read = .sload slot) (holds : w.storage (World.labelSlot id) = stringWord text) {X : W → Facts}
    (facts : k.facts i = X (.var i)) (one : (W.var i).eval M e = stringWord text → (X (.var i)).Hold M e)
    (h : e.w i = k.read.value M e w) : (k.facts i).Hold M e := by
  rw [facts]
  refine one ?_
  rw [read] at h
  show e.w i = _
  rw [h, ← holds, ← slot_is (e := e) A]
  rfl

end Label

open Label in
/-- With enough gas, `getEModeCategoryLabel` ends with RETURN or REVERT. -/
theorem label_ends {id : BitVec 8} {entry : TransactionState} {entrySubstate : Substate} (call : CallOf CODE M)
    (small : M.calldata.size ≤ 2 ^ 16) (enough : 14500000 ≤ M.gas)
    (wf : WellFormed ⟨.view (.getEModeCategoryLabel id), text⟩ M (.of entry M.currentTarget)) (most : text.size ≤ 1024)
    {calls : List OutCall} {last : Frame}
    (path : Path (processRunner F M.gas) (firstFrame M entry entrySubstate) calls last) (halted : last.running = false)
    (modest : Modest calls) : last.error = none ∨ last.error = some .revert := by
  have A : Args M.calldata 0x2083e183 [numWord id] := wf.decodes
  obtain ⟨holds, -⟩ : (World.of entry M.currentTarget).HoldsString (World.labelSlot id) text ∧ text.size < 2 ^ 32 := wf.assumes
  have go : ∀ {X : W → Facts}, (∀ {e : Env} {v : W}, v.eval M e = stringWord text → (X v).Hold M e) →
      Paced.learnTest (paced (2 ^ 20) (2 ^ 16)) [loop] STEPS 500000 10000 false false [] (reads X)
        { facts := known 0x2083e183 } = true → last.error = none ∨ last.error = some .revert := fun {X} one first => by
    refine ends_well_knowing (writes := false) (late := false) (keys := []) (ks := reads X) (total := 500000) (top := 10000)
      (J := fun w => w.storage (World.labelSlot id) = stringWord text) call small enough (fun h => nomatch h) (fun _ h => h.gas) (fun h => nomatch h) (fun _ h => h.replies) (by decide) (by decide)
      loop_made first (fun i hi => ?_) (fun e _ => known_hold (by decide) call wf.value (has_of_args A))
      (fun _ _ _ _ h => nomatch h) (fun _ _ _ h => h) (fun k hk e w i hJ h => ?_) holds.head path halted modest
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      exact loop_turn
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact reads_hold A rfl hJ rfl one h
      rw [List.mem_singleton.mp hk] at h ⊢
      exact reads_hold A rfl hJ rfl one h
  by_cases size : 32 ≤ text.size
  · exact go (fun h => long_holds h size most) loop_first_long
  · exact go (fun h => short_holds h (by omega)) loop_first_short

namespace Category

open Label (slot up)

/-- The same two reads. -/
def reads (X : W → Facts) : List Known :=
  [⟨0x22c9, .sload slot, fun i => X (.var i)⟩, ⟨0x22fd, .sload slot, fun i => X (.var i)⟩]

/-- The same loop, with the struct in front of the label. -/
def loop : Paced where
  point := {
    pc := 0x2333
    stack := [.var 0, .var 1, .var 2, .var 3, .var 4, .lit 0x1c0, .lit 0x1a0, .lit 0x120, .var 8, .lit 0x80, .var 10,
      .lit 0x76f, .var 12]
    facts := [notBelow 0x1e0 (.var 0)]
    cells := [(.lit 0x1c0, .word (.var 3)), (.lit 0x40, .word (plus 0x1e0 (up (.var 3))))] }
  counter := .var 0
  limit := .var 2
  step := 0x20
  most := 0x1e0 + 1024
  each := 70
  rest := 0
  ramps := [(.var 3, 1024, 0)]

theorem loop_made : Paced.made (paced (2 ^ 20) (2 ^ 16)) [loop] = true := by decide +kernel

theorem loop_first_long : Paced.learnTest (paced (2 ^ 20) (2 ^ 16)) [loop] STEPS 500000 10000 false false [] (reads Label.long)
    { facts := known 0x6c6f6ae1 } = true := by decide +kernel

theorem loop_first_short : Paced.learnTest (paced (2 ^ 20) (2 ^ 16)) [loop] STEPS 500000 10000 false false [] (reads Label.short)
    { facts := known 0x6c6f6ae1 } = true := by decide +kernel

theorem loop_turn : Paced.turnTest (paced (2 ^ 20) (2 ^ 16)) [loop] STEPS 10000 false false 0 = true := by decide +kernel

end Category

open Category in
/-- With enough gas, `getEModeCategoryData` ends with RETURN or REVERT. -/
theorem category_ends {id : BitVec 8} {entry : TransactionState} {entrySubstate : Substate} (call : CallOf CODE M)
    (small : M.calldata.size ≤ 2 ^ 16) (enough : 14500000 ≤ M.gas)
    (wf : WellFormed ⟨.view (.getEModeCategoryData id), text⟩ M (.of entry M.currentTarget)) (most : text.size ≤ 1024)
    {calls : List OutCall} {last : Frame}
    (path : Path (processRunner F M.gas) (firstFrame M entry entrySubstate) calls last) (halted : last.running = false)
    (modest : Modest calls) : last.error = none ∨ last.error = some .revert := by
  have A : Args M.calldata 0x6c6f6ae1 [numWord id] := wf.decodes
  obtain ⟨holds, -⟩ : (World.of entry M.currentTarget).HoldsString (World.labelSlot id) text ∧ text.size < 2 ^ 32 := wf.assumes
  have go : ∀ {X : W → Facts}, (∀ {e : Env} {v : W}, v.eval M e = stringWord text → (X v).Hold M e) →
      Paced.learnTest (paced (2 ^ 20) (2 ^ 16)) [loop] STEPS 500000 10000 false false [] (reads X)
        { facts := known 0x6c6f6ae1 } = true → last.error = none ∨ last.error = some .revert := fun {X} one first => by
    refine ends_well_knowing (writes := false) (late := false) (keys := []) (ks := reads X) (total := 500000) (top := 10000)
      (J := fun w => w.storage (World.labelSlot id) = stringWord text) call small enough (fun h => nomatch h) (fun _ h => h.gas)
      (fun h => nomatch h) (fun _ h => h.replies) (by decide) (by decide)
      loop_made first (fun i hi => ?_) (fun e _ => known_hold (by decide) call wf.value (has_of_args A))
      (fun _ _ _ _ h => nomatch h) (fun _ _ _ h => h) (fun k hk e w i hJ h => ?_) holds.head path halted modest
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      exact loop_turn
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact Label.reads_hold A rfl hJ rfl one h
      rw [List.mem_singleton.mp hk] at h ⊢
      exact Label.reads_hold A rfl hJ rfl one h
  by_cases size : 32 ≤ text.size
  · exact go (fun h => Label.long_holds h size most) loop_first_long
  · exact go (fun h => Label.short_holds h (by omega)) loop_first_short

/-! ## The list of the reserves -/

namespace ReservesList

/-- At most 128 reserves are listed. -/
def reads : List Known :=
  [⟨0x35ae, .sload (.lit 0x3b), fun i => [notAbove 128 (low 0xffff (.bin .div (.var i) (.lit 0x10000000000000000)))]⟩]

/-- The loop that reads the entries. Variable 0 is the number of the next entry, 2 the number of the gaps so far, and 3 the
number of all entries. -/
def findLoop : Paced where
  point := {
    pc := 0x3603
    stack := [.var 0, .lit 0x80, .var 2, .var 3, .lit 0x60, .lit 0xb40, .var 6]
    cells := [(.lit 0x40, .word (plus 0xa0 (.bin .mul (.lit 0x20) (.var 3)))), (.lit 0x80, .word (.var 3))] }
  counter := .var 0
  limit := .var 3
  most := 128
  each := 4700
  rest := 30000
  behind := [.var 2]

/-- The loop that writes the addresses into the output. Variable 5 is where the output starts, and 9 is the number of bytes
that are written. -/
def copyLoop : Paced where
  point := {
    pc := 0x4a04
    stack := [.var 0, .var 1, plus 0x40 (.bin .add (.var 5) (.var 9)), .var 3, .lit 0, .var 5, .lit 0x80, .lit 0x420, .var 8]
    more := [.bin .sub (.var 2) (plus 0x40 (.var 5))]
    facts := [notBelow 0x80 (.var 5)]
    cells := [(.lit 0x40, .word (.var 5))] }
  counter := .var 0
  limit := .var 1
  most := 128
  each := 200
  rest := 0
  ramps := [(.var 9, 0, 0x20), (.var 3, 0xa0, 0x20), (.var 5, 0xa0 + 0x20 * 128, 0)]

theorem loops_made : Paced.made (paced (2 ^ 20) (2 ^ 16)) [findLoop, copyLoop] = true := by decide +kernel

theorem loops_first : Paced.learnTest (paced (2 ^ 20) (2 ^ 16)) [findLoop, copyLoop] STEPS 700000 10000 false false [] reads
    { facts := known 0xd1946dbc } = true := by decide +kernel

theorem findLoop_turn : Paced.turnTest (paced (2 ^ 20) (2 ^ 16)) [findLoop, copyLoop] STEPS 10000 false false 0 = true := by
  decide +kernel

theorem copyLoop_turn : Paced.turnTest (paced (2 ^ 20) (2 ^ 16)) [findLoop, copyLoop] STEPS 10000 false false 1 = true := by
  decide +kernel

end ReservesList

open ReservesList in
/-- With enough gas, `getReservesList` ends with RETURN or REVERT. -/
theorem reserves_list_ends {entry : TransactionState} {entrySubstate : Substate} (call : CallOf CODE M)
    (small : M.calldata.size ≤ 2 ^ 16) (enough : 14500000 ≤ M.gas)
    (wf : WellFormed ⟨.view .getReservesList, text⟩ M (.of entry M.currentTarget))
    (most : (World.of entry M.currentTarget).reservesCount.toNat ≤ MAX_RESERVES) {calls : List OutCall} {last : Frame}
    (path : Path (processRunner F M.gas) (firstFrame M entry entrySubstate) calls last) (halted : last.running = false)
    (modest : Modest calls) : last.error = none ∨ last.error = some .revert := by
  refine ends_well_knowing (writes := false) (late := false) (keys := []) (ks := ReservesList.reads) (total := 700000)
    (top := 10000) (J := fun w => w.reservesCount.toNat ≤ MAX_RESERVES) call small enough (fun h => nomatch h) (fun _ h => h.gas)
    (fun h => nomatch h) (fun _ h => h.replies) (by decide) (by decide) loops_made loops_first (fun i hi => ?_)
    (fun e _ => known_hold (by decide) call wf.value (has_of_args wf.decodes)) (fun _ _ _ _ h => nomatch h) (fun _ _ _ h => h)
    (fun k hk e w i hJ h => ?_) most path halted modest
  · match i, hi with
    | 0, _ => exact findLoop_turn
    | 1, _ => exact copyLoop_turn
  · rw [List.mem_singleton.mp hk] at h ⊢
    have n : (low 0xffff (.bin .div (.var i) (.lit 0x10000000000000000))).eval M e = w.reservesCount :=
      val_field' (a := .var i) (b := 8) (n := 2) (h.trans (congrArg w.storage (rfl : _ = COUNT_SLOT)))
    exact (holds_nil (M := M) (e := e)).cons (Sym.gt_false (by decide) (by rw [n]; exact hJ))

/-! ## All getters -/

theorem getters_enough : EnoughFor Modest 28 := by
  have loops : Enough Modest fun request M w => request.call.requirement = 28 ∧ ¬Served request M w := by
    refine lively_of_lasts (fun _ _ _ _ _ _ _ call entered ⟨⟨hn, _⟩, wf, _⟩ completed =>
      getter_follows call entered hn wf completed) ?_
    rintro ⟨request, label⟩ M state entry substate entrySubstate call enough small entered ⟨⟨hn, no⟩, wf, afford⟩ calls last path
      halted modest
    cases request with
    | view v =>
      by_cases h1 : ∃ id, v = .getEModeCategoryData id
      · obtain ⟨id, rfl⟩ := h1
        exact category_ends call small enough wf afford path halted modest
      by_cases h2 : ∃ id, v = .getEModeCategoryLabel id
      · obtain ⟨id, rfl⟩ := h2
        exact label_ends call small enough wf afford path halted modest
      by_cases h3 : v = .getReservesList
      · subst h3
        exact reserves_list_ends call small enough wf afford path halted modest
      exact absurd (getter_serves wf hn (fun id h => h1 ⟨id, h⟩) (fun id h => h2 ⟨id, h⟩) h3) no
    | _ => cases hn
  refine (enough_of_served.or loops).mono fun request M w _ _ hn => ?_
  by_cases served : Served request M w
  · exact .inl served
  · exact .inr ⟨hn, served⟩

theorem f28_getters_complete : AavePoolEthImpl.f28_getters_complete := getters_enough.finishes

end AaveV3EthereumVerify.Proofs.Pool
