import AaveV3EthereumVerify.Proofs.Pool.Cases
import AaveV3EthereumVerify.Proofs.Sym.Refuse

/-!
# Calls that the implementation refuses, and functions that call nobody (`AaveV3EthereumVerify.Proofs.Pool.Entry`)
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

variable {M : Msg} {e : Env} {k : Nat}

/-! ## Functions by their selectors -/

theorem selector_eq {f : Fn} {list : List Nat} (has : HasSelector M.calldata f.selector)
    (h : SelectorIn M.calldata list) : f.selector ∈ list := by
  obtain ⟨k, hk, has'⟩ := h
  rw [← has.same, has'.same]
  exact hk

/-- The limits for liveness: calldata and replies of at most 64 KiB, and little gas. -/
def quick : Par := { pr := prog, L := ⟨2 ^ 16, 2 ^ 16, none⟩, A := 2 ^ 20, B := 2 ^ 17 }

theorem refused_quick : [withEther, tooShort, unknown].all (refused quick) = true := by decide +kernel

/-! ## Ether -/

/-- A message that calls no function is refused. -/
theorem rejects_noFunction {covers : Msg → World → Prop} (h : ∀ M w, CallOf CODE M → covers M w → NoFunction M) :
    Rejects CODE covers :=
  rejects_of fun _ _ _ _ _ _ _ call _ hc path => ⟨anySize, good_of_noFunction call (h _ _ call hc) (fun _ _ => rfl)
    (fun _ _ h => h) path⟩

theorem reverts_noFunction {covers : Msg → World → Prop} (h : ∀ M w, CallOf CODE M → covers M w → NoFunction M) :
    RevertsWithGas CODE covers := by
  refine reverts_of (p := quick) STEPS prog_is rfl (by decide) fun M _ _ _ _ call _ hc => ?_
  obtain ⟨F, hF, hold⟩ := facts_of_noFunction call (h _ _ call hc)
  have tree : (explore quick (fun _ => false) STEPS { facts := F }).refuses = true :=
    List.all_eq_true.mp refused_quick F hF
  exact ⟨F, fun e _ => hold e, fun e _ => Tree.holds_of_refuses (fun _ _ h => h) tree⟩

theorem nonpayable : AavePoolEthImpl.nonpayable := rejects_noFunction fun _ _ _ h => .inl h

theorem nonpayable_reverts : AavePoolEthImpl.nonpayable_reverts := reverts_noFunction fun _ _ _ h => .inl h

/-! ## Quiet functions -/

/-- Every test but the one for calls is met. -/
def silentPlan : Plan where
  call _ _ _ _ := false

/-- The run sends nothing. -/
def silent : Goal where
  stop _ _ := True
  sent calls _ := calls = []
  wrote _ _ _ := True

theorem fits_silent {start : World} {log0 : Array Log} :
    silentPlan.Fits { slot := 0, start, inv := fun calls => calls = [] } silent M log0 where
  slot := rfl
  sstore _ _ _ _ _ _ _ inv := ⟨fun _ _ _ _ => trivial, fun _ _ => inv⟩
  tstore _ _ _ _ _ _ _ inv := ⟨fun _ _ _ _ => trivial, fun _ _ => inv⟩
  call _ _ _ _ _ _ _ h := nomatch h

/-- At the loops of the function nothing need hold. -/
def nothingHeld (k : Nat) : List Held := (FUNCTIONS.find? (·.selector == k)).elim [] fun f => f.loops.map fun _ => {}

theorem silent_passes : ∀ f ∈ FUNCTIONS, f.selector ∈ QUIET →
    f.passes silentPlan (nothingHeld f.selector) none = true := by decide +kernel

theorem quiet_functions_never_call : AavePoolEthImpl.quiet_functions_never_call := by
  intro M state substate calls evm call quiet ⟨entry, entrySubstate, entered, path⟩
  exact (good_of_tests call nothingHeld (flag := none) fits_silent rfl rfl (fun _ _ => rfl) (fun _ _ _ => trivial)
    (fun _ _ h => nomatch h) (fun f hf has => silent_passes f hf (selector_eq has quiet)) path).sent

/-! ## Guarded functions in a static call -/

/-- The function reverts, or it comes to a write, before it sends anything. The message is a static call. -/
def writePlan : Plan where
  only := true
  stop _ _ := false
  bad _ _ := false
  call _ _ _ _ := false

theorem fits_write {start : World} {log0 : Array Log} (static : M.isStatic = true) :
    writePlan.Fits { slot := 0, start, inv := fun calls => calls = [] } (refusing True) M log0 where
  slot := rfl
  only _ := static
  stop _ _ _ _ h := nomatch h
  revert _ _ _ _ _ _ _ _ h _ := h
  bad _ _ _ _ h := nomatch h
  sstore _ _ _ _ _ _ _ inv := ⟨fun _ _ _ _ => trivial, fun _ _ => inv⟩
  tstore _ _ _ _ _ _ _ inv := ⟨fun _ _ _ _ => trivial, fun _ _ => inv⟩
  call _ _ _ _ _ _ _ h := nomatch h

theorem write_passes : ∀ f ∈ FUNCTIONS, f.selector ∈ GUARDED →
    f.passes writePlan [] none = true := by decide +kernel

theorem guarded_functions_need_writes : AavePoolEthImpl.guarded_functions_need_writes :=
  rejects_of fun _ _ _ _ _ _ _ call _ hc path => ⟨anySize, good_of_tests call (fun _ => []) (flag := none)
    (fits_write hc.1) rfl rfl (fun _ _ => rfl) (fun _ _ h => h) (fun _ _ h => nomatch h)
    (fun f hf has => write_passes f hf (selector_eq has hc.2)) path⟩

/-! ## Reentrancy -/

/-- The slot of the reentrancy flag `G`, as a number. -/
abbrev G_SLOT : Nat := 0x9b779b17422d0df92223018b32b4d1fa46e071723d6817e2486d003becc55f00

/-- The setting for the reentrancy flag, before any call. -/
def watchG (start : World) : Setting where
  slot := G_SLOT
  start := start
  inv calls := calls = []

/-- The function reverts before it writes or sends anything. The watched slot is `G`. -/
def lockedPlan : Plan where
  slot := G_SLOT
  trust := true
  static := false
  stop _ _ := false
  bad _ _ := false
  call _ _ _ _ := false

theorem fits_locked {start : World} {static : Prop} {log0 : Array Log} :
    lockedPlan.Fits (watchG start) (refusing static) M log0 where
  slot := rfl
  trust _ _ := trivial
  static h := nomatch h
  stop _ _ _ _ h := nomatch h
  revert _ _ _ _ _ _ _ _ h _ := h
  bad _ _ _ _ h := nomatch h
  sstore _ _ _ _ _ _ _ inv := ⟨fun _ _ _ _ => trivial, fun _ _ => inv⟩
  tstore _ _ _ _ _ _ _ inv := ⟨fun _ _ _ _ => trivial, fun _ _ => inv⟩
  call _ _ _ _ _ _ _ h := nomatch h

theorem locked_passes : ∀ f ∈ FUNCTIONS, f.selector ∈ GUARDED ++ CHECKED_ONLY →
    f.passes lockedPlan [] (some (.lit 1)) = true := by decide +kernel

theorem i7_reentry_rejected : AavePoolEthImpl.i7_reentry_rejected :=
  rejects_of fun _ _ _ _ _ _ _ call _ hc path => ⟨anySize, good_of_tests call (fun _ => []) (flag := some (.lit 1))
    fits_locked rfl rfl (fun _ _ => rfl) (fun _ _ h => h) (fun _ _ h => by cases h; exact hc.2)
    (fun f hf has => locked_passes f hf (selector_eq has hc.1)) path⟩

/-- The tests of a plan that must fail before any loop, on what the executor finds with little gas. -/
def quickPasses (P : Plan) (flag : Option W) (k : Nat) : Bool :=
  (explore quick (fun _ => false) STEPS { facts := known k }).check quick.L P [] (.start (known k) flag)

/-- With enough gas the code reverts, when the functions pass the tests of a plan that refuses. -/
theorem reverts_of_tests {covers : Msg → World → Prop} {P : Plan} {flag : Option W} {list : List Nat}
    {slot : Nat} (listed : ∀ k ∈ list, k < 2 ^ 256)
    (fits : ∀ (M : Msg) (w : World) (log0 : Array Log), covers M w →
      P.Fits { slot, start := w, inv := fun calls => calls = [] } (refusing False) M log0)
    (hflag : ∀ (M : Msg) (w : World) (e : Env) (v : W), covers M w → flag = some v →
      w.transient (BitVec.ofNat 256 slot) = v.eval M e)
    (functions : ∀ M w, covers M w → SelectorIn M.calldata list)
    (tests : ∀ k ∈ list, quickPasses P flag k = true) : RevertsWithGas CODE covers := by
  refine reverts_of (p := quick) STEPS prog_is rfl (by decide) fun M _ entry _ entrySubstate call _ hc => ?_
  by_cases free : M.value = 0
  · obtain ⟨k, hk, has⟩ := functions _ _ hc
    refine ⟨known k, fun e _ => known_hold (listed k hk) call free has, fun e hold => ?_⟩
    have facts : ∀ e, quick.L.Hold M e → (known k).Hold M e := fun e _ => known_hold (listed k hk) call free has
    have tree := Tree.holds_of_check (fits M _ entrySubstate.logs hc) facts hold (tests k hk)
      (knows_start rfl (facts e hold) fun v hv => hflag M _ e v hc hv) rfl
    exact tree.mono fun _ _ ⟨_, _, h, _⟩ => by simp at h
  · obtain ⟨F, hF, hold⟩ := facts_of_noFunction call (.inl free)
    have tree : (explore quick (fun _ => false) STEPS { facts := F }).refuses = true :=
      List.all_eq_true.mp refused_quick F hF
    exact ⟨F, fun e _ => hold e, fun e _ => Tree.holds_of_refuses (fun _ _ h => h) tree⟩

theorem locked_quick : ∀ k ∈ GUARDED ++ CHECKED_ONLY, quickPasses lockedPlan (some (.lit 1)) k = true := by
  decide +kernel

theorem i7_reentry_reverts : AavePoolEthImpl.i7_reentry_reverts :=
  reverts_of_tests (slot := G_SLOT) (by decide) (fun _ _ _ _ => fits_locked)
    (fun _ _ _ _ hc h => by cases h; exact hc.2) (fun _ _ hc => hc.1) locked_quick

end AaveV3EthereumVerify.Proofs.Pool
