import AaveV3EthereumVerify.Proofs.Pool.Flag

/-!
# What a run of the implementation does to the flag (`AaveV3EthereumVerify.Proofs.Pool.Steady`)

Three facts about every run, for whole runs in `Proofs/Both/Flags.lean`:
* a function that is not guarded never writes transient storage;
* with the flag set at the start, the functions that check it write nothing, call nothing and never succeed;
* a guarded function that succeeds leaves the flag clear, if its callees left it set.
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

variable {M : Msg} {start : World} {log0 : Array Log} {entry : TransactionState} {entrySubstate : Substate}
  {bound : Nat} {calls : List OutCall} {last after : Frame} {runChild : MessageRunner F Nat M.gas}

/-! ## Functions that are not guarded -/

/-- No step of the code itself changes the transient storage of its account. -/
def steady (M : Msg) : Goal where
  stop _ _ := True
  sent _ _ := True
  wrote _ s s' := (World.of s' M.currentTarget).transient = (World.of s M.currentTarget).transient

def steadyPlan : Plan where
  tstore _ _ _ := false

theorem fits_steady : steadyPlan.Fits { slot := 0, start } (steady M) M log0 where
  slot := rfl
  sstore _ _ _ _ _ _ _ _ :=
    ⟨fun _ _ h h' => funext fun k => (h'.transient k).trans (h.transient k).symm, fun _ _ => trivial⟩
  tstore _ _ _ _ _ h := nomatch h
  call _ _ _ _ _ _ _ _ _ _ _ _ _ := ⟨trivial, fun _ _ => trivial⟩

theorem steady_passes : (FUNCTIONS.all fun f => GUARDED.contains f.selector ||
    f.passes steadyPlan (nothingHeld f.selector) none) = true := by decide +kernel

/-- A step of a function that is not guarded keeps the transient storage of its account. -/
theorem steady_step (call : CallOf CODE M) (other : ¬SelectorIn M.calldata GUARDED)
    (path : Path runChild (firstFrame M entry entrySubstate) calls last) (real : ∀ oc ∈ calls, RealCall anySize.L oc)
    (running : last.running = true) (stepped : step F last = .ok (.next after)) :
    (World.of after.state M.currentTarget).transient = (World.of last.state M.currentTarget).transient := by
  have good := good_of_tests (Q := steady M) call nothingHeld (flag := none) (fits_steady (start := .of entry M.currentTarget))
    rfl trivial (fun _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ h => nomatch h) (fun f hf has => by
      have := List.all_eq_true.mp steady_passes f hf
      rw [Bool.or_eq_true, List.contains_iff_mem] at this
      exact this.resolve_left fun mem => other ⟨_, mem, has⟩) path real
  rcases good.wrote running after stepped with same | h
  · exact funext fun _ => (same.1 _ List.not_mem_nil).2.2 _
  · exact h

/-! ## The flag is set at the start -/

/-- The run writes nothing, sends nothing, and never succeeds. -/
def idle : Goal where
  stop _ b := b.error ≠ none
  sent calls _ := calls = []
  wrote _ _ _ := False

def idlePlan : Plan where
  slot := G_SLOT
  trust := true
  static := false
  stop _ _ := false
  call _ _ _ _ := false
  sstore _ _ _ := false
  tstore _ _ _ := false

theorem fits_idle : idlePlan.Fits (watchG start) idle M log0 where
  slot := rfl
  trust _ _ := trivial
  static h := nomatch h
  stop _ _ _ _ h := nomatch h
  revert _ _ _ _ _ _ _ _ h _ := by rw [show idle.stop _ _ = (_ ≠ none) from rfl, h]; exact fun h => nomatch h
  bad _ _ _ _ _ _ _ _ h := by rw [show idle.stop _ _ = (_ ≠ none) from rfl, h]; exact fun h => nomatch h
  sstore _ _ _ _ _ h := nomatch h
  tstore _ _ _ _ _ h := nomatch h
  call _ _ _ _ _ _ _ h := nomatch h

theorem idle_passes : ∀ f ∈ FUNCTIONS, f.selector ∈ GUARDED ++ CHECKED_ONLY →
    f.passes idlePlan [] (some (.lit 1)) = true := by decide +kernel

/-- With the flag set at the start, a function that checks it does nothing. -/
theorem idle_of_set (call : CallOf CODE M) (checks : SelectorIn M.calldata (GUARDED ++ CHECKED_ONLY))
    (set : (World.of entry M.currentTarget).transient GUARD_SLOT = 1)
    (path : Path runChild (firstFrame M entry entrySubstate) calls last) (real : ∀ oc ∈ calls, RealCall anySize.L oc) :
    Good anySize M idle calls last :=
  good_of_tests call (fun _ => []) (flag := some (.lit 1)) (fits_idle (start := .of entry M.currentTarget)) rfl rfl
    (fun _ _ => rfl) (fun _ _ h => by rw [show idle.stop _ _ = (_ ≠ none) from rfl, h]; exact fun h => nomatch h)
    (fun _ _ h => by cases h; exact set) (fun f hf has => idle_passes f hf (selector_eq has checks)) path real

/-! ## The end of a guarded function -/

/-- A success leaves the flag clear, if each callee left it set. -/
def clearing (M : Msg) : Goal where
  stop calls b := LeftSet M calls → b.error = none → (World.of b.state M.currentTarget).transient GUARD_SLOT = 0
  sent _ _ := True
  wrote _ _ _ := True

def clearingPlan : Plan where
  slot := G_SLOT
  left := some 1
  stop k _ := match k.flag with
    | some v => v.same (.lit 0)
    | none => false

theorem fits_clearing : clearingPlan.Fits { slot := G_SLOT, start, assumes := LeftSet M } (clearing M) M log0 where
  slot := rfl
  assumes calls oc h := ⟨fun e he => h e (List.mem_append_left _ he), fun n hn => by
    cases hn
    exact h oc (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩
  stop k out e c h known b _ _ _ is _ left _ := by
    unfold clearingPlan at h
    dsimp only at h
    split at h
    · rename_i v hv
      refine (is.transient _).trans ?_
      have := known.flag left v hv
      rw [W.eq_of_same h] at this
      exact this
    · cases h
  revert _ _ _ _ _ _ _ _ h _ _ h' := by rw [h'] at h; cases h
  bad _ _ _ _ _ _ _ _ h _ h' := by rw [h'] at h; cases h
  sstore _ _ _ _ _ _ _ _ := ⟨fun _ _ _ _ => trivial, fun _ _ => trivial⟩
  tstore _ _ _ _ _ _ _ _ := ⟨fun _ _ _ _ => trivial, fun _ _ => trivial⟩
  call _ _ _ _ _ _ _ _ _ _ _ _ _ := ⟨trivial, fun _ _ => trivial⟩

theorem clearing_passes : allPass clearingPlan (heldAt [(0x9cd19996, [{ flag := some 1 }])]) GUARDED = true := by
  decide +kernel

/-- A guarded function that succeeds leaves the flag clear. -/
theorem clear_of_success (call : CallOf CODE M) (guarded : SelectorIn M.calldata GUARDED)
    (path : Path runChild (firstFrame M entry entrySubstate) calls last) (real : ∀ oc ∈ calls, RealCall anySize.L oc)
    (left : LeftSet M calls) (stopped : last.running = false) (success : last.error = none) :
    (World.of last.state M.currentTarget).transient GUARD_SLOT = 0 := by
  have good := good_of_tests call _ (flag := none) (fits_clearing (start := .of entry M.currentTarget)) rfl trivial
    (fun _ _ => trivial) (fun _ _ h _ h' => by rw [h'] at h; cases h) (fun _ _ h => nomatch h)
    (passes_of_all clearing_passes guarded) path real
  rcases good.stop stopped with early | h
  · rcases early with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [success] at h <;> cases h
  · exact h left success

/-- A guarded function sends each call with the flag set, if each callee before it left it set. -/
theorem set_at_call (call : CallOf CODE M) (guarded : SelectorIn M.calldata GUARDED) {oc : OutCall}
    (path : Path runChild (firstFrame M entry entrySubstate) (calls ++ [oc]) last)
    (real : ∀ c ∈ calls ++ [oc], RealCall anySize.L c) (left : LeftSet M calls) :
    (World.of oc.caller.state M.currentTarget).Entered :=
  have good := good_of_tests call _ (flag := none) (fits_held (start := .of entry M.currentTarget)) rfl lasts_nil
    (fun _ _ => lasts_nil) (fun _ _ _ => trivial) (fun _ _ h => nomatch h) (passes_of_all held_passes guarded) path real
  good.sent calls oc rfl left

end AaveV3EthereumVerify.Proofs.Pool
