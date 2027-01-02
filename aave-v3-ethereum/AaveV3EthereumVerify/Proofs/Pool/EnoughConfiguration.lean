import AaveV3EthereumVerify.Proofs.Pool.ConfigureCategory
import AaveV3EthereumVerify.Proofs.Pool.EnoughLoans
import AaveV3EthereumVerify.Proofs.Pool.EnoughViews

/-!
# The configuration functions get to their end (`AaveV3EthereumVerify.Proofs.Pool.EnoughConfiguration`)

`configureEModeCategory` has two loops of SSTOREs, and each turn costs up to 22,200 gas. The first one wipes the words that
the old label had more than the new one. Its length is in the storage, so the executor stops after the read of that word, and
goes on in one of three ways: the old label has at least as many words as the new one, or fewer, or it is short. `Affordable`
bounds both labels by 1,024 bytes, so each loop has at most 32 turns.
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

/-- Callees that leave enough gas together do so without the last one. -/
theorem Enough.inAll {covers : Request → Msg → World → Prop} (h : Enough Modest covers) : Enough ModestInAll covers := by
  intro request M state entry substate entrySubstate ended call enough small entered hc completed
  obtain ⟨calls, runs, follows⟩ := h request M state entry substate entrySubstate ended call enough small entered hc completed
  exact ⟨calls, runs, fun modest => follows ⟨gas_inAll modest, replies_inAll modest⟩⟩

namespace Writing

open Label (slot)

/-! ## The loops -/

/-- The slot of the first word of the label. -/
abbrev base : W := .hash1 (.var 2)

/-- The first loop when there is nothing to wipe. Variable 4 is the length of the new label. -/
def doneLoop : Paced where
  point := {
    pc := 0x4f8c
    stack := [.var 0, .var 1, .var 2, .var 3, .var 4, .lit 0x4fca, .var 2, .var 7, .var 4, .lit 0x20be, .var 2, .var 11,
      .var 12, .lit 0x40c, .var 14]
    facts := [(.bin .lt (.var 0) (.var 1), false), notAbove 1024 (.var 4)] }
  counter := .lit 0
  limit := .lit 0
  most := 0
  each := 0
  rest := 800000

/-- The first loop. Variable 15 is the number of the next word, and 16 the number of the words of the old label. -/
def wipeLoop : Paced where
  point := {
    pc := 0x4f8c
    stack := [.bin .add base (.var 15), .bin .add base (.var 16), .var 2, .var 3, .var 4, .lit 0x4fca, .var 2, .var 7,
      .var 4, .lit 0x20be, .var 2, .var 11, .var 12, .lit 0x40c, .var 14]
    more := [.bin .sub (.var 0) base, .bin .sub (.var 1) base]
    facts := [notAbove 1024 (.var 4)] }
  counter := .var 15
  limit := .var 16
  most := 33
  each := 22400
  rest := 800000

/-- The second loop. Variable 0 is the number of bytes that are written. -/
def copyLoop : Paced where
  point := {
    pc := 0x500a
    stack := [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .lit 0x20be, .var 9, .var 10, .var 11,
      .lit 0x40c, .var 13]
    facts := [notAbove 1024 (.var 2)] }
  counter := .var 0
  limit := plus 0x1f (.var 2)
  step := 0x20
  most := 1024 + 0x1f
  each := 700
  rest := 45000

abbrev loops : List Paced := [doneLoop, wipeLoop, copyLoop]

/-! ## What is known of the two labels -/

/-- What the executor may use of the message. -/
def messageFacts : Facts := notAbove 1024 LENGTH :: known 0x6302e0e4

/-- The read of the length of the old label. -/
def reads (X : W → Facts) : List Known := [⟨0x4fc0, .sload slot, fun i => X (.var i)⟩]

/-- The old label has at least as many words as the new one. -/
def longer (v : W) : Facts := (.bin .gt (wordsOf LENGTH) (wordsOf (half v)), false) :: Label.long v

/-- It has fewer words, so there is nothing to wipe. -/
def fewer (v : W) : Facts := (.bin .lt (slotAfter LENGTH) (slotAfter (half v)), false) :: Label.long v

/-- It has no words of its own. -/
def brief (v : W) : Facts := notAbove 31 (low' (half v) 0x7f) :: Label.short v

theorem made : Paced.made (paced (2 ^ 20) (2 ^ 18)) loops = true := by decide +kernel

theorem first_longer : Paced.learnTest (paced (2 ^ 20) (2 ^ 18)) loops STEPS 1700000 10000 true true [CATEGORY] (reads longer)
    { facts := messageFacts } = true := by decide +kernel

theorem first_fewer : Paced.learnTest (paced (2 ^ 20) (2 ^ 18)) loops STEPS 1700000 10000 true true [CATEGORY] (reads fewer)
    { facts := messageFacts } = true := by decide +kernel

theorem first_brief : Paced.learnTest (paced (2 ^ 20) (2 ^ 18)) loops STEPS 1700000 10000 true true [CATEGORY] (reads brief)
    { facts := messageFacts } = true := by decide +kernel

theorem doneLoop_turn : Paced.turnTest (paced (2 ^ 20) (2 ^ 18)) loops STEPS 10000 true true 0 = true := by decide +kernel

theorem wipeLoop_turn : Paced.turnTest (paced (2 ^ 20) (2 ^ 18)) loops STEPS 10000 true true 1 = true := by decide +kernel

theorem copyLoop_turn : Paced.turnTest (paced (2 ^ 20) (2 ^ 18)) loops STEPS 10000 true true 2 = true := by decide +kernel

/-! ## These facts hold -/

theorem words_of {len : W} {n : Nat} (h : len.eval M e = natWord n) (small : n < 2 ^ 255) :
    ((wordsOf len).eval M e).toNat = (n + 31) / 32 := by
  have size : (len.eval M e).toNat = n := by rw [h]; exact word_toNat (by omega)
  rw [words_nat (by rw [size]; omega), size]

theorem half_of {v : W} (h : v.eval M e = stringWord text) (long : 32 ≤ text.size) (small : text.size < 2 ^ 254) :
    (half v).eval M e = natWord text.size := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [half_toNat, h, stringWord_long long small, word_toNat (by omega)]
  omega

theorem longer_holds {v : W} {n : Nat} (hv : v.eval M e = stringWord text) (hn : LENGTH.eval M e = natWord n)
    (long : 32 ≤ text.size) (most : text.size ≤ 1024) (le : (n + 31) / 32 ≤ (text.size + 31) / 32) (small : n < 2 ^ 64) :
    (longer v).Hold M e := by
  refine (Label.long_holds hv long most).cons (Paced.not_gt ?_)
  rw [words_of hn (by omega), words_of (half_of hv long (by omega)) (by omega)]
  exact le

theorem fewer_holds {v : W} {n : Nat} (hv : v.eval M e = stringWord text) (hn : LENGTH.eval M e = natWord n)
    (long : 32 ≤ text.size) (most : text.size ≤ 1024) (le : (text.size + 31) / 32 ≤ (n + 31) / 32) (small : n < 2 ^ 64) :
    (fewer v).Hold M e := by
  have room : textAt (World.labelSlot (idOf M)) + 2 ^ 60 ≤ 2 ^ 256 := (far_apart (idOf M)).1
  refine (Label.long_holds hv long most).cons ?_
  rw [← W.true_iff]
  refine ⟨fun lt => ?_, fun h => nomatch h⟩
  have lt : ((slotAfter LENGTH).eval M e).toNat < ((slotAfter (half v)).eval M e).toNat := lt
  rw [eval_after, eval_after, words_of hn (by omega), words_of (half_of hv long (by omega)) (by omega),
    chunk_nat (by omega), chunk_nat (by omega)] at lt
  omega

theorem brief_holds {v : W} (hv : v.eval M e = stringWord text) (short : text.size < 32) : (brief v).Hold M e := by
  refine (Label.short_holds hv short).cons (Sym.gt_false (by decide) ?_)
  rw [seven_toNat, half_toNat, hv, stringWord_short short]
  omega

end Writing

open Writing in
/-- With enough gas, `configureEModeCategory` ends with STOP or REVERT. -/
theorem configure_ends {j : Job} {entry : TransactionState} {entrySubstate : Substate} (call : CallOf CODE M)
    (small : M.calldata.size ≤ 2 ^ 16) (enough : 14500000 ≤ M.gas) (live : M.isStatic = false)
    (wf : WellFormed ⟨.configureEModeCategory j.id j.ltv j.threshold j.bonus j.isolated j.new, j.old⟩ M
      (.of entry M.currentTarget)) (most : j.new.size ≤ 1024) (old : j.old.size ≤ 1024) {calls : List OutCall} {last : Frame}
    (path : Path (processRunner F M.gas) (firstFrame M entry entrySubstate) calls last) (halted : last.running = false)
    (modest : ModestInAll calls) : last.error = none ∨ last.error = some .revert := by
  have decodes := wf.decodes
  obtain ⟨_, _, A, -⟩ := wf.decodes
  have holds : (World.of entry M.currentTarget).HoldsString j.slot j.old := wf.assumes.1
  have length : ∀ e : Env, LENGTH.eval M e = natWord j.new.size := fun e =>
    have ⟨_, S⟩ := struct_of (e := e) (by omega) decodes
    S.length
  have same : idOf M = j.id := by
    have a0 : calldataWord M.calldata 0 = numWord j.id := A.words 0 (Nat.zero_lt_succ _)
    unfold idOf
    rw [a0]
    exact BitVec.setWidth_setWidth_of_le _ (by decide)
  have go : ∀ {X : W → Facts}, (∀ {e : Env} {v : W}, v.eval M e = stringWord j.old → (X v).Hold M e) →
      Paced.learnTest (paced (2 ^ 20) (2 ^ 18)) loops STEPS 1700000 10000 true true [CATEGORY] (reads X)
        { facts := messageFacts } = true → last.error = none ∨ last.error = some .revert := fun {X} one first => by
    refine ends_well_knowing (writes := true) (late := true) (keys := [CATEGORY]) (ks := reads X) (total := 1700000)
      (top := 10000) (J := fun w => w.storage j.slot = stringWord j.old) call small enough (fun _ => live)
      (fun _ h => gas_inAll h) (fun _ _ h => h.gas) (fun _ h => replies_inAll h) (by decide) (by decide) made first
      (fun i hi => ?_) (fun e _ => ?_) (fun e w hJ key hk v => ?_) (fun _ _ _ h => h) (fun k hk e w i hJ h => ?_) holds.head
      path halted modest
    · match i, hi with
      | 0, _ => exact doneLoop_turn
      | 1, _ => exact wipeLoop_turn
      | 2, _ => exact copyLoop_turn
    · exact (known_hold (by decide) call wf.value (has_of_args A)).cons
        (Sym.gt_false (by decide) (by rw [length e, word_toNat (by omega)]; exact most))
    · rw [List.mem_singleton.mp hk, eval_category, same]
      exact (store_other w v (label_slot_ne j.id)).trans hJ
    · rw [List.mem_singleton.mp hk] at h ⊢
      refine one ?_
      rw [← hJ, show j.slot = LABEL.eval M e by rw [eval_label, same]]
      exact h
  by_cases size : 32 ≤ j.old.size
  · by_cases more : (j.new.size + 31) / 32 ≤ (j.old.size + 31) / 32
    · exact go (fun {e _} h => longer_holds h (length e) size old more (by omega)) first_longer
    · exact go (fun {e _} h => fewer_holds h (length e) size old (by omega) (by omega)) first_fewer
  · exact go (fun h => brief_holds h (by omega)) first_brief

theorem configuration_enough : EnoughFor ModestInAll 22 := by
  have loops : Enough ModestInAll fun request M w => request.call.requirement = 22 ∧ ¬Served request M w := by
    have only : ∀ {request : Request} {M : Msg} {w : World}, request.call.requirement = 22 → WellFormed request M w →
        ¬Served request M w → ∃ j : Job, request =
          ⟨.configureEModeCategory j.id j.ltv j.threshold j.bonus j.isolated j.new, j.old⟩ := by
      intro request M w hn wf no
      refine Classical.by_contradiction fun none => no (configuration_serves hn wf fun id ltv threshold bonus isolated label same =>
        none ⟨⟨id, ltv, threshold, bonus, isolated, request.label, label⟩, ?_⟩)
      rw [← same]
    refine lively_of_lasts ?_ ?_
    · rintro request M state entry substate entrySubstate ended call entered ⟨⟨hn, no⟩, wf, -⟩ completed
      obtain ⟨j, rfl⟩ := only hn wf no
      exact category_configured call entered wf completed
    · rintro request M state entry substate entrySubstate call enough small entered ⟨⟨hn, no⟩, wf, afford⟩ calls last path
        halted modest
      obtain ⟨j, rfl⟩ := only hn wf no
      exact configure_ends call small enough afford.1 wf afford.2.1 afford.2.2 path halted modest
  refine (enough_of_served.inAll.or loops).mono fun request M w _ _ hn => ?_
  by_cases served : Served request M w
  · exact .inl served
  · exact .inr ⟨hn, served⟩

theorem f22_configuration_complete : AavePoolEthImpl.f22_configuration_complete := configuration_enough.finishes

end AaveV3EthereumVerify.Proofs.Pool
