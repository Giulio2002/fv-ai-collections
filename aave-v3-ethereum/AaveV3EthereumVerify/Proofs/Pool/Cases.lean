import AaveV3EthereumVerify.Proofs.Pool.Functions
import AaveV3EthereumVerify.Proofs.Sym.Check

/-!
# Every message is one of these (`AaveV3EthereumVerify.Proofs.Pool.Cases`)

A message carries ether, or it has no known selector, or it calls one of `FUNCTIONS`. In the first two cases the
code reverts at once. So a statement about every run follows from tests on the trees of the functions:
`good_of_tests`.
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Base (U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Proofs.Sym
open AaveV3EthereumVerify.Code.AavePoolEthImpl

variable {M : Msg} {e : Env}

/-! ## Facts of a message -/

theorem ofNat_toNat {n : Nat} (h : n < 2 ^ 256) : (BitVec.ofNat 256 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem eval_size (h : M.calldata.size < 2 ^ 255) : (size.eval M e).toNat = M.calldata.size :=
  ofNat_toNat (Nat.lt_of_lt_of_le h (by decide))

theorem eval_sel : sel.eval M e = calldataSelector M.calldata := rfl

theorem short_iff (h : M.calldata.size < 2 ^ 255) : (W.bin .lt size (.lit 4)).eval M e ≠ 0 ↔ M.calldata.size < 4 := by
  rw [← W.true_iff]
  show (size.eval M e).toNat < 4 ↔ _
  rw [eval_size h]

theorem sel_iff {k : Nat} (hk : k < 2 ^ 256) :
    (W.bin .eq (.lit k) sel).eval M e ≠ 0 ↔ (calldataSelector M.calldata).toNat = k := by
  rw [← W.true_iff]
  show BitVec.ofNat 256 k = sel.eval M e ↔ _
  rw [eval_sel]
  constructor
  · intro h; rw [← h, ofNat_toNat hk]
  · intro h; rw [← h]; exact BitVec.ofNat_toNat _ _ |>.trans (BitVec.setWidth_eq _)

theorem value_iff : (W.env .callvalue).eval M e ≠ 0 ↔ M.value ≠ 0 := Iff.rfl

/-- A fact that does not hold. -/
theorem not_fact {p : Prop} (h : ¬p) : p ↔ false = true := ⟨fun hp => absurd hp h, fun h => nomatch h⟩

theorem fact {p : Prop} (h : p) : p ↔ true = true := ⟨fun _ => rfl, fun _ => h⟩

/-- Every selector of a function has 4 bytes. -/
theorem selector_small : ∀ f ∈ FUNCTIONS, f.selector < 2 ^ 32 := by decide +kernel

theorem known_hold {k : Nat} (hk : k < 2 ^ 256) (call : CallOf CODE M) (free : M.value = 0)
    (has : HasSelector M.calldata k) : (known k).Hold M e := by
  intro f hf
  simp only [known, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact fact ((sel_iff hk).mpr has.same)
  · exact not_fact fun h => absurd ((short_iff call.calldata).mp h) (Nat.not_lt.mpr has.size)
  · exact not_fact fun h => value_iff.mp h free

/-! ## Messages that the code refuses at once -/

/-- The tree ends in reverts, and does nothing before. -/
def _root_.AaveV3EthereumVerify.Proofs.Sym.Tree.refuses : Tree → Bool
  | .revert _ => true
  | .branch _ yes no => yes.refuses && no.refuses
  | _ => false

theorem _root_.AaveV3EthereumVerify.Proofs.Sym.Tree.holds_of_refuses {K : SFrame → Cfg → Prop} {Q : Goal}
    {log0 : Array Log} {c : Cfg} (h : ∀ b : Frame, b.running = false → b.error = some .revert → Q.stop c.done b) :
    ∀ {t : Tree}, t.refuses = true → t.holds K Q M log0 e c
  | .stuck _, hr => nomatch hr
  | .cut _, hr => nomatch hr
  | .stop _, hr => nomatch hr
  | .revert _, _ => fun b h1 h2 _ => h b h1 h2
  | .bad _, hr => nomatch hr
  | .branch _ yes no, hr => by
    simp only [Tree.refuses, Bool.and_eq_true] at hr
    exact ⟨fun _ => holds_of_refuses h hr.1, fun _ => holds_of_refuses h hr.2⟩
  | .read _ _ _, hr => nomatch hr
  | .sstore _ _ _, hr => nomatch hr
  | .tstore _ _ _, hr => nomatch hr
  | .log _ _ _, hr => nomatch hr
  | .call _ _ _ _ _ _, hr => nomatch hr

/-- The facts of a message with ether, of one with less than 4 bytes, and of one with no known selector. -/
def withEther : Facts := [(.env .callvalue, true)]
def tooShort : Facts := [(.env .callvalue, false), (.bin .lt size (.lit 4), true)]
def unknown : Facts := (.env .callvalue, false) :: (.bin .lt size (.lit 4), false) ::
  FUNCTIONS.map fun f => (.bin .eq (.lit f.selector) sel, false)

/-- The executor finds only reverts for these facts, with the limits `L` and little gas. -/
def refused (p : Par) (F : Facts) : Bool := (explore p (fun _ => false) STEPS { facts := F }).refuses

/-- The message carries ether, or it calls no function. -/
def NoFunction (M : Msg) : Prop := M.value ≠ 0 ∨ ∀ f ∈ FUNCTIONS, ¬HasSelector M.calldata f.selector

/-- The facts of a message that calls no function. -/
theorem facts_of_noFunction (call : CallOf CODE M) (h : NoFunction M) :
    ∃ F ∈ [withEther, tooShort, unknown], ∀ e, F.Hold M e := by
  by_cases free : M.value = 0
  · have h := h.resolve_left fun h => h free
    have none : ∀ e, (W.env .callvalue).eval M e ≠ 0 ↔ false = true := fun e => not_fact fun h => value_iff.mp h free
    by_cases short : M.calldata.size < 4
    · refine ⟨tooShort, by simp, fun e f hf => ?_⟩
      simp only [tooShort, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact none e
      · exact fact ((short_iff call.calldata).mpr short)
    · refine ⟨unknown, by simp, fun e f hf => ?_⟩
      simp only [unknown, List.mem_cons, List.mem_map] at hf
      rcases hf with rfl | rfl | ⟨f, hf, rfl⟩
      · exact none e
      · exact not_fact fun h => short ((short_iff call.calldata).mp h)
      · exact not_fact fun hs => h f hf ⟨Nat.le_of_not_lt short,
          (sel_iff (Nat.lt_trans (selector_small f hf) (by decide))).mp hs⟩
  · refine ⟨withEther, by simp, fun e f hf => ?_⟩
    rw [List.mem_singleton.mp hf]
    exact fact (value_iff.mpr free)

theorem refused_anySize : [withEther, tooShort, unknown].all (refused anySize) = true := by decide +kernel

/-! ## All messages -/

theorem fits_of (call : CallOf CODE M) : anySize.Fits M := ⟨by rw [call.code]; exact prog_is, call.gas⟩

theorem holds_of (call : CallOf CODE M) : anySize.Holds M :=
  ⟨Nat.le_sub_one_of_lt call.calldata, by decide, by decide⟩

/-- A message that calls no function reverts at once. -/
theorem good_of_noFunction {Q : Goal} {entry : TransactionState} {entrySubstate : Substate} (call : CallOf CODE M)
    (no : NoFunction M) (sent : ∀ s, (World.of entry M.currentTarget).Is M.currentTarget s → Q.sent [] s)
    (stop : ∀ b : Frame, b.running = false → b.error = some .revert → Q.stop [] b)
    {calls : List OutCall} {last : Frame} {runChild : MessageRunner F Nat M.gas}
    (path : Path runChild (firstFrame M entry entrySubstate) calls last)
    (real : ∀ oc ∈ calls, RealCall anySize.L oc := by real_calls) :
    Good anySize M Q calls last := by
  obtain ⟨F, hF, hold⟩ := facts_of_noFunction call no
  have tree : (explore anySize (fun _ => false) STEPS { facts := F }).refuses = true :=
    List.all_eq_true.mp refused_anySize F hF
  exact explore_sound (fits_of call) (fun _ => false) STEPS { facts := F } (fun _ _ _ => False) .start (.start M entry) _
    (sat_start (holds_of call) fun e _ => hold e) sent (fun _ e₁ _ _ sat _ h => (h e₁ (.refl sat.hold)).elim)
    (fun _ _ => Tree.holds_of_refuses stop tree) runChild calls last path real

/-- The tests of a plan on one function. -/
def Fn.passes (P : Plan) (loops : List Held) (flag : Option W) (f : Fn) : Bool :=
  f.tree.check anySize.L P loops (.start (known f.selector) flag) &&
    (f.loops.zip loops).all fun x => x.1.2.check anySize.L P loops (x.2.know (known f.selector))

/-- Every run of a message meets the goal, when the function that the message calls passes the tests. -/
theorem good_of_tests {S : Setting} {Q : Goal} {P : Plan} {entry : TransactionState} {entrySubstate : Substate}
    (call : CallOf CODE M) (loops : Nat → List Held) {flag : Option W} (fits : P.Fits S Q M entrySubstate.logs)
    (start : S.start = .of entry M.currentTarget) (inv : S.inv [])
    (sent : ∀ s, (World.of entry M.currentTarget).Is M.currentTarget s → Q.sent [] s)
    (stop : ∀ b : Frame, b.running = false → b.error = some .revert → Q.stop [] b)
    (hflag : ∀ e v, flag = some v → S.start.transient (BitVec.ofNat 256 S.slot) = v.eval M e)
    (tests : ∀ f ∈ FUNCTIONS, HasSelector M.calldata f.selector → f.passes P (loops f.selector) flag = true)
    {calls : List OutCall} {last : Frame} {runChild : MessageRunner F Nat M.gas}
    (path : Path runChild (firstFrame M entry entrySubstate) calls last)
    (real : ∀ oc ∈ calls, RealCall anySize.L oc := by real_calls) :
    Good anySize M Q calls last := by
  by_cases no : NoFunction M
  · exact good_of_noFunction call no sent stop path real
  · unfold NoFunction at no
    simp only [ne_eq, not_or, Decidable.not_not, not_forall] at no
    obtain ⟨free, f, hf, has⟩ := no
    have has := Classical.not_not.mp has
    have is := functions_are f hf
    have test := tests f hf has
    unfold Fn.passes at test
    rw [Bool.and_eq_true, List.all_eq_true] at test
    refine good_of_check (n := STEPS) (m := STEPS) (stops := f.stops) (loops := loops f.selector) (fits_of call)
      (holds_of call) (by decide) (by decide +kernel) is.dests
      (fun e _ => known_hold (Nat.lt_trans (selector_small f hf) (by decide)) call free has) fits start inv sent hflag
      (by rw [is.tree]; exact test.1) (fun i h held hi hl => ?_) path real
    have hi : (f.loops.map (·.1))[i]? = some h := hi
    rw [List.getElem?_map] at hi
    cases hx : f.loops[i]? with
    | none => rw [hx] at hi; cases hi
    | some x =>
      rw [hx] at hi
      cases hi
      rw [is.loops x (List.mem_of_getElem? hx)]
      exact test.2 (x, held) (List.mem_of_getElem? (i := i) (by rw [List.getElem?_zip_eq_some]; exact ⟨hx, hl⟩))

end AaveV3EthereumVerify.Proofs.Pool
