import AaveV3EthereumVerify.Proofs.Pool.Entry

/-!
# The reentrancy flag and the storage at each call (`AaveV3EthereumVerify.Proofs.Pool.Flag`)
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

variable {M : Msg} {start : World} {log0 : Array Log}

/-- A goal about the calls alone. -/
def calling (φ : List OutCall → Prop) : Goal where
  stop _ _ := True
  sent calls _ := φ calls
  wrote _ _ _ := True

/-- What the last call of a list meets, together with the calls before it. -/
def Lasts (φ : List OutCall → OutCall → Prop) (calls : List OutCall) : Prop :=
  ∀ earlier c, calls = earlier ++ [c] → φ earlier c

theorem lasts_nil {φ : List OutCall → OutCall → Prop} : Lasts φ [] := fun earlier c h => by simp at h

theorem lasts_append {φ : List OutCall → OutCall → Prop} {calls : List OutCall} {oc : OutCall} (h : φ calls oc) :
    Lasts φ (calls ++ [oc]) := fun earlier c he => by
  obtain ⟨rfl, h'⟩ := List.append_inj' he rfl
  cases h'
  exact h

/-- The tests of `P` on the functions in `list`, with these loops. -/
def allPass (P : Plan) (loops : Nat → List Held) (list : List Nat) : Bool :=
  FUNCTIONS.all fun f => !list.contains f.selector || f.passes P (loops f.selector) none

theorem passes_of_all {P : Plan} {loops : Nat → List Held} {list : List Nat} (h : allPass P loops list = true)
    (function : SelectorIn M.calldata list) :
    ∀ f ∈ FUNCTIONS, HasSelector M.calldata f.selector → f.passes P (loops f.selector) none = true := fun f hf has => by
  have := List.all_eq_true.mp h f hf
  rw [Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at this
  exact this.resolve_left fun h => h (selector_eq has function)

/-- `function` when `selector` is one of these, and at all other loops nothing. -/
def heldAt (l : List (Nat × List Held)) (k : Nat) : List Held := (l.lookup k).getD (nothingHeld k)

/-! ## The flag is set at each call of a guarded function -/

/-- These callees leave `G` set. -/
def LeftSet (M : Msg) (calls : List OutCall) : Prop := ∀ e ∈ calls, (e.reply M.currentTarget).world.Entered

/-- The storage flag `G` is set when the call is sent, if the callees before it left it set. -/
def SentSet (M : Msg) (earlier : List OutCall) (c : OutCall) : Prop :=
  LeftSet M earlier → (World.of c.caller.state M.currentTarget).Entered

def heldPlan : Plan where
  slot := G_SLOT
  left := some 1
  call k _ _ _ := match k.flag with
    | some v => v.same (.lit 1)
    | none => false

theorem fits_held : heldPlan.Fits { slot := G_SLOT, start, assumes := LeftSet M, inv := Lasts (SentSet M) }
    (calling (Lasts (SentSet M))) M log0 where
  slot := rfl
  assumes calls oc h := ⟨fun e he => h e (List.mem_append_left _ he), fun n hn => by
    cases hn
    exact h oc (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩
  sstore _ _ _ _ _ _ _ inv := ⟨fun _ _ _ _ => trivial, fun _ _ => inv⟩
  tstore _ _ _ _ _ _ _ inv := ⟨fun _ _ _ _ => trivial, fun _ _ => inv⟩
  call k kind dest input e c oc h known inv sends is kept := by
    have now : Lasts (SentSet M) (c.done ++ [oc]) := lasts_append fun left => by
      unfold heldPlan at h
      dsimp only at h
      split at h
      · rename_i v hv
        show transientOf oc.caller.state M.currentTarget GUARD_SLOT = 1
        rw [is.transient]
        have := known.flag left v hv
        rw [W.eq_of_same h] at this
        exact this
      · cases h
    exact ⟨now, fun _ _ => now⟩

theorem held_passes : allPass heldPlan (heldAt [(0x9cd19996, [{ flag := some 1 }])]) GUARDED = true := by decide +kernel

theorem i7_flag_held_at_calls : AavePoolEthImpl.i7_flag_held_at_calls := by
  intro M state substate earlier c evm call guarded ⟨entry, entrySubstate, entered, path⟩ left
  exact (good_of_tests call _ (flag := none) fits_held rfl lasts_nil (fun _ _ => lasts_nil) (fun _ _ _ => trivial)
    (fun _ _ h => nomatch h) (passes_of_all held_passes guarded) path).sent earlier c rfl left

/-! ## The flag is clear at each call of a flash loan and of a rescue -/

/-- `G` is not set when these calls are sent. -/
def SentClear (M : Msg) (calls : List OutCall) : Prop :=
  ∀ c ∈ calls, ¬(World.of c.caller.state M.currentTarget).Entered

def clearPlan : Plan where
  slot := G_SLOT
  call k _ _ _ := match k.flag with
    | some v => v.same (.lit 0) || k.facts.find v == some false
    | none => false

theorem fits_clear : clearPlan.Fits { slot := G_SLOT, start, inv := SentClear M } (calling (SentClear M)) M log0 where
  slot := rfl
  sstore _ _ _ _ _ _ _ inv := ⟨fun _ _ _ _ => trivial, fun _ _ => inv⟩
  tstore _ _ _ _ _ _ _ inv := ⟨fun _ _ _ _ => trivial, fun _ _ => inv⟩
  call k kind dest input e c oc h known inv sends is kept := by
    have now : SentClear M (c.done ++ [oc]) := fun c' hc => by
      rcases List.mem_append.mp hc with hc | hc
      · exact inv c' hc
      rw [List.mem_singleton.mp hc]
      unfold clearPlan at h
      dsimp only at h
      split at h
      · rename_i v hv
        show ¬transientOf oc.caller.state M.currentTarget GUARD_SLOT = 1
        rw [is.transient, show c.w.transient GUARD_SLOT = v.eval M e from known.flag trivial v hv]
        rcases Bool.or_eq_true_iff.mp h with h | h
        · rw [W.eq_of_same h]
          exact fun h => absurd h (by decide : (0 : U256) ≠ 1)
        · intro one
          have := Facts.find_sound known.facts (beq_iff_eq.mp h)
          rw [one] at this
          exact absurd (this.mp (by decide)) (by decide)
      · cases h
    exact ⟨now, fun _ _ => now⟩

theorem clear_passes : allPass clearPlan
    (heldAt [(0xab9c4b5d, [{ flag := some 0 }, { flag := some 0 }, { flag := some 0 }])]) CHECKED_ONLY = true := by
  decide +kernel

theorem i7_flag_clear_at_flash_loans : AavePoolEthImpl.i7_flag_clear_at_flash_loans := by
  intro M state substate calls evm call checked ⟨entry, entrySubstate, entered, path⟩
  exact (good_of_tests call _ (flag := none) fits_clear rfl (fun _ h => nomatch h) (fun _ _ _ h => nomatch h)
    (fun _ _ _ => trivial) (fun _ _ h => nomatch h) (passes_of_all clear_passes checked) path).sent

/-! ## No write before a call -/

/-- The storage at the call is as the last callee before it left it, or as at the start. -/
def SentClean (M : Msg) (start : World) (earlier : List OutCall) (c : OutCall) : Prop :=
  (World.of c.caller.state M.currentTarget).storage = lastStorage M start earlier

def cleanPlan : Plan where
  call k _ _ _ := k.clean

theorem fits_clean : cleanPlan.Fits { slot := 0, start, inv := Lasts (SentClean M start) }
    (calling (Lasts (SentClean M start))) M log0 where
  slot := rfl
  sstore _ _ _ _ _ _ _ inv := ⟨fun _ _ _ _ => trivial, fun _ _ => inv⟩
  tstore _ _ _ _ _ _ _ inv := ⟨fun _ _ _ _ => trivial, fun _ _ => inv⟩
  call k kind dest input e c oc h known inv sends is kept := by
    have now : Lasts (SentClean M start) (c.done ++ [oc]) :=
      lasts_append ((funext is.storage).trans (known.clean h))
    exact ⟨now, fun _ _ => now⟩

/-- The storage is clean at the loops of the functions that call after a loop. -/
def cleanLoops : Nat → List Held :=
  heldAt [(0x9cd19996, [{ clean := true }]), (0xab9c4b5d, [{ clean := true }, { clean := true }, { clean := true }]),
    (0xac9650d8, [{ clean := true }, { clean := true }, { clean := true }])]

theorem clean_passes : (FUNCTIONS.all fun f => f.passes cleanPlan (cleanLoops f.selector) none) = true := by
  decide +kernel

theorem i7_no_write_before_a_call : AavePoolEthImpl.i7_no_write_before_a_call := by
  intro M state entry substate entrySubstate earlier c evm call entered ⟨entry', entrySubstate', entered', path⟩
  obtain ⟨rfl, rfl⟩ := entered.unique entered'
  exact (good_of_tests call cleanLoops (flag := none) fits_clean rfl lasts_nil (fun _ _ => lasts_nil)
    (fun _ _ _ => trivial) (fun _ _ h => nomatch h) (fun f hf _ => List.all_eq_true.mp clean_passes f hf) path).sent
    earlier c rfl

end AaveV3EthereumVerify.Proofs.Pool
