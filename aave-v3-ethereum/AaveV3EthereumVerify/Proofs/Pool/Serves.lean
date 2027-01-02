import AaveV3EthereumVerify.Proofs.Pool.Does

/-!
# From the trees to the requirements (`AaveV3EthereumVerify.Proofs.Pool.Serves`)

`Serves n` says that each request of F-`n` calls a function without a loop, whose tree does what the reference model
says. This one fact gives both `Implements n` and `Completes n`. `Enough` is a stronger form of `Completes`: it names the gas.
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

variable {M : Msg} {e : Env} {F : Facts}

/-- The function `f` serves the request. With `static`, it may stop at a write in a static call. -/
def Fn.Serves (f : Fn) (request : Request) (M : Msg) (w : World) : Prop :=
  HasSelector M.calldata f.selector ∧ ∀ (static : Prop) (state : TransactionState) (substate : Substate)
    (whole : Script) (e : Env), static ∨ request.Affordable M w → Small M e →
      Does (fun _ _ => False) static M state substate whole e f.tree ⟨w, #[], []⟩ (poolScript request M w)

/-- Each request of F-`n` is served by a function without a loop. -/
def Serves (n : Nat) : Prop :=
  ∀ (request : Request) (M : Msg) (w : World), M.calldata.size < 2 ^ 255 → request.call.requirement = n →
    WellFormed request M w → ∃ f ∈ FUNCTIONS, f.straight = true ∧ f.Serves request M w

theorem loops_of_straight {f : Fn} (h : f.straight = true) : f.loops = [] := List.isEmpty_iff.mp h

theorem implements_of_serves {n : Nat} (h : Serves n) : Implements n := by
  intro request M state entry substate entrySubstate ended call entered ⟨hn, wf⟩ completed
  obtain ⟨rfl, rfl⟩ := entry_eq entered wf.value
  obtain ⟨f, hf, straight, has, does⟩ := h request M _ call.calldata hn wf
  obtain ⟨calls, stopped, runs, sent, ends, why⟩ := outcome_of_good
    (Q := doing True M entry entrySubstate (poolScript request M (.of entry M.currentTarget))) call entered completed
    fun calls last path => good_of_fn hf call wf.value has doing_start (fun _ _ _ => False)
      (fun e hold => does True entry entrySubstate _ e (.inl trivial) (small_of call hold (by decide) (by decide)) .all)
      (fun i x hx => by rw [loops_of_straight straight] at hx; simp at hx) path
  exact ⟨calls, runs, .inl (follows_of_good sent ends why)⟩

/-- With 14,500,000 gas, each such request gets to its end. -/
def Enough (modest : List OutCall → Prop) (covers : Request → Msg → World → Prop) : Prop :=
  Lively 14500000 modest CODE (fun request M w => covers request M w ∧ WellFormed request M w ∧
    request.Affordable M w) poolScript

/-- The same for the requests of F-`n`. -/
abbrev EnoughFor (modest : List OutCall → Prop) (n : Nat) : Prop := Enough modest fun request _ _ => request.call.requirement = n

/-- A function without a loop serves the request. -/
def Served (request : Request) (M : Msg) (w : World) : Prop := ∃ f ∈ FUNCTIONS, f.straight = true ∧ f.Serves request M w

theorem enough_of_served : Enough Modest Served := by
  refine lively_of_facts (p := quick) STEPS prog_is rfl (by decide) ?_
  intro request M state entry substate entrySubstate call entered ⟨⟨f, hf, straight, has, does⟩, wf, afford⟩
  obtain ⟨rfl, rfl⟩ := entry_eq entered wf.value
  refine ⟨known f.selector,
    fun e _ => known_hold (Nat.lt_trans (selector_small f hf) (by decide)) call wf.value has, fun e hold => ?_⟩
  rw [quick_are hf straight]
  exact does False entry entrySubstate _ e (.inr afford) (small_of call hold (by decide) (by decide)) .all

/-- Fewer requests get to their end too. -/
theorem Enough.mono {modest : List OutCall → Prop} {c1 c2 : Request → Msg → World → Prop} (h : Enough modest c2)
    (less : ∀ r M w, M.calldata.size ≤ 2 ^ 16 → WellFormed r M w → c1 r M w → c2 r M w) : Enough modest c1 :=
  fun request M state entry substate entrySubstate ended call enough small entered hc =>
    h request M state entry substate entrySubstate ended call enough small entered ⟨less _ _ _ small hc.2.1 hc.1, hc.2⟩

/-- Two kinds of requests. -/
theorem Enough.or {modest : List OutCall → Prop} {c1 c2 : Request → Msg → World → Prop} (h1 : Enough modest c1)
    (h2 : Enough modest c2) : Enough modest fun request M w => c1 request M w ∨ c2 request M w :=
  fun request M state entry substate entrySubstate ended call enough small entered hc =>
    hc.1.elim (fun h => h1 request M state entry substate entrySubstate ended call enough small entered ⟨h, hc.2⟩)
      fun h => h2 request M state entry substate entrySubstate ended call enough small entered ⟨h, hc.2⟩

theorem enough_of_serves {n : Nat} (h : Serves n) : EnoughFor Modest n :=
  enough_of_served.mono fun request M w small wf hn => h request M w (by omega) hn wf

theorem completes_of_serves {n : Nat} (h : Serves n) : Completes n := (enough_of_serves h).finishes

/-! ## Requests -/

/-- The function number `i`. -/
theorem member {f : Fn} (i : Nat) (h : FUNCTIONS[i]? = some f) : f ∈ FUNCTIONS := List.mem_of_getElem? h

/-- The flag of a well-formed call of a function that looks at it. -/
theorem flag_of {request : Request} {w : World} (wf : WellFormed request M w) {n : Nat} (has : HasSelector M.calldata n)
    (hn : n ∈ GUARDED ++ CHECKED_ONLY := by decide) : (w.transient GUARD_SLOT).toNat ≤ 1 := wf.flag ⟨n, hn, has⟩

/-- A function that writes is only claimed to finish outside static calls. -/
theorem may_of {static : Prop} {request : Request} {w : World} (afford : static ∨ request.Affordable M w)
    (writes : request.Affordable M w → M.isStatic = false) : M.isStatic = true → static :=
  fun hs => afford.elim id fun no => absurd (hs.symm.trans (writes no)) (by decide)

/-! ## Words of the model -/

/-- The selector of a well-formed call. -/
theorem has_of_args {sel : Nat} {heads : List U256} (A : Args M.calldata sel heads) : HasSelector M.calldata sel :=
  ⟨by have := A.size; omega, A.same⟩

/-- The slot of a mapping from addresses. -/
theorem slot_eq (hF : F.Hold M e) {a b : W} {p : Nat} {x : Address} (h : a.like F (.hash2 b (.lit p)) = true)
    (hb : b.eval M e = x.toU256) : a.eval M e = addrMappingSlot (BitVec.ofNat 256 p) x := by
  rw [W.like_sound hF h]
  show keccak (wordBytes (b.eval M e) ++ _) = _
  rw [hb]
  rfl

/-- The words of an input, one after the other. -/
theorem vals_cons {a : W} {ws : List W} {v : U256} {vs : List U256} (h : a.eval M e = v)
    (t : ws.map (W.eval M e) = vs) : (a :: ws).map (W.eval M e) = v :: vs := by rw [List.map_cons, h, t]

theorem vals_nil : ([] : List W).map (W.eval M e) = [] := rfl

/-- The slot of a user in a mapping, as a word of an input. -/
theorem val_slot {b : W} {p : Nat} {x : Address} (hb : b.eval M e = x.toU256) :
    (W.hash2 b (.lit p)).eval M e = addrMappingSlot (BitVec.ofNat 256 p) x := by
  show keccak (wordBytes (b.eval M e) ++ _) = _
  rw [hb]
  rfl

theorem val_strategy : (W.lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb).eval M e = STRATEGY.toU256 := by
  show BitVec.ofNat 256 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb = _
  decide

/-- The lowest byte, masked on the right. -/
theorem field_low' (x : U256) : x &&& BitVec.ofNat 256 0xff = field x 0 1 := by
  rw [field_low, BitVec.and_comm]

/-- The eMode of a user, from the slot that holds it. -/
theorem val_eMode {i : Nat} {w : World} {x : Address} (h : e.w i = w.storage (addrMappingSlot USERS_EMODE x)) :
    (low' (.var i) 0xff).eval M e = w.eMode x := by
  show e.w i &&& BitVec.ofNat 256 0xff = _
  rw [h, field_low']
  rfl

/-! ## Members of packed words -/

/-- Division by a power of 2 is a shift. -/
theorem div_shift (x : U256) {d b : Nat} (hd : d = 2 ^ (8 * b)) (hb : 8 * b < 256) :
    EthLib.Execution.Evm.div x (BitVec.ofNat 256 d) = x >>> (8 * b) := by
  have small : d < 2 ^ 256 := by rw [hd]; exact Nat.pow_lt_pow_right (by decide) hb
  have pos : 0 < d := by rw [hd]; exact Nat.two_pow_pos _
  have nat : (BitVec.ofNat 256 d : U256).toNat = d := ofNat_toNat small
  have nonzero : (BitVec.ofNat 256 d : U256) ≠ 0 := fun h => by
    rw [h] at nat
    have : (0 : U256).toNat = 0 := rfl
    omega
  unfold EthLib.Execution.Evm.div
  rw [ite_eq_right nonzero, nat]
  apply BitVec.eq_of_toNat_eq
  rw [ofNat_toNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt), BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, hd]

/-- The member at the low end of a word. -/
theorem val_low {a : W} {m n : Nat} {x : U256} (h : a.eval M e = x) (hm : m = 2 ^ (8 * n) - 1 := by rfl) :
    (low' a m).eval M e = field x 0 n := by
  show a.eval M e &&& BitVec.ofNat 256 m = _
  rw [h, hm]
  unfold field byteMask
  rw [Nat.mul_zero, BitVec.ushiftRight_zero]

/-- A member further up. -/
theorem val_field {a : W} {d m b n : Nat} {x : U256} (h : a.eval M e = x) (hd : d = 2 ^ (8 * b) := by rfl)
    (hm : m = 2 ^ (8 * n) - 1 := by rfl) (hb : 8 * b < 256 := by decide) :
    (low' (.bin .div a (.lit d)) m).eval M e = field x b n := by
  show EthLib.Execution.Evm.div (a.eval M e) (BitVec.ofNat 256 d) &&& BitVec.ofNat 256 m = _
  rw [h, div_shift x hd hb, hm]
  rfl

/-- A slot of a struct in a mapping from addresses. -/
theorem slot_plus (hF : F.Hold M e) {a b : W} {n p : Nat} {x : Address}
    (h : a.like F (plus n (.hash2 b (.lit p))) = true) (hb : b.eval M e = x.toU256) :
    a.eval M e = addrMappingSlot (BitVec.ofNat 256 p) x + BitVec.ofNat 256 n := by
  rw [W.like_sound hF h]
  show BitVec.ofNat 256 n + (W.hash2 b (.lit p)).eval M e = _
  rw [val_slot hb, BitVec.add_comm]

/-! ## More steps -/

variable {K : SFrame → Cfg → Prop} {static : Prop} {state : TransactionState} {substate : Substate}
  {whole : Script} {c : Cfg}

/-- The library call at the end of a guarded function without a result. -/
theorem does_lastCall {lib i j k n : Nat} {input : List Piece} {dest : Address} {want : List W} {vs : List U256}
    (small : Small M e) (may : M.isStatic = true → static) (hF : F.Hold M e)
    (hd : toAddressMasked (BitVec.ofNat 256 lib) = dest) (hi : sameInput F n want input = true)
    (vals : want.map (W.eval M e) = vs) :
    Does K static M state substate whole e
      (.read (.codesize (.lit lib)) i <| need (.var i) <| .call .delegatecall (.lit lib) input j k <|
        .branch (.var j) (.tstore G (.lit 0) <| .stop []) (passOn k)) c
      (library c.w dest n (words vs) (closing c.logs)) :=
  does_library small hd (sameInput_sound hF hi vals) fun _ _ _ _ => does_closing may

/-- An address is the caller. -/
theorem is_caller_iff {x : W} {a : Address} (h : x.eval M e = a.toU256) :
    (W.bin .eq (low B160 x) (low B160 caller)).eval M e ≠ 0 ↔ a = M.caller := by
  rw [← W.true_iff]
  show BitVec.ofNat 256 B160 &&& x.eval M e = BitVec.ofNat 256 B160 &&& M.caller.toU256 ↔ _
  rw [h, BitVec.and_comm, BitVec.and_comm _ M.caller.toU256, mask_address, mask_address]
  exact ⟨fun h => EthLib.Base.Address.toU256_injective h, fun h => by rw [h]⟩

/-- F-20: only the pool configurator goes on. -/
theorem does_configuring {i j k : Nat} {next : Tree} {body : World → Script} (small : Small M e)
    (may : M.isStatic = true → static) (flag : (c.w.transient GUARD_SLOT).toNat ≤ 1)
    (go : ∀ done, Does K static M state substate whole e next ⟨c.w.enter, c.logs, done⟩ (body c.w.enter)) :
    Does K static M state substate whole e
      (.read (.tload G) i <| .branch (.var i) (error 0x3ee5aeb5) <| .tstore G (.lit 1) <|
        .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0x631adfca] j k <|
        .branch (.var j) (refuse (.bin .slt (.rsize k) (.lit 0x20)) <| need (fits (.rload k (.lit 0)) B160) <|
          .branch (.bin .eq (low B160 (.rload k (.lit 0))) (low B160 caller)) next (error 0x44ff885f)) <| passOn k) c
      (configuring M c.w body) := by
  refine does_guarded may flag (does_askProvider small input_configurator fun a done h => ?_)
  refine .branch (fun yes => ?_) fun no => ?_
  · rw [ite_eq_left ((is_caller_iff h).mp yes)]
    exact go done
  · rw [ite_eq_right fun yes => (is_caller_iff h).mpr yes no]
    exact .reverts (error_bytes (by decide))

/-- F-13 and F-14 for another user: only a position manager goes on. -/
theorem does_managing {i : Nat} {slot u : W} {next : Tree} {user : Address} {script : Script} (hF : F.Hold M e)
    (hs : slot.like F (.hash2 caller (.hash2 u (.lit 0x3c))) = true) (hu : u.eval M e = user.toU256)
    (go : Does K static M state substate whole e next c script) :
    Does K static M state substate whole e (.read (.sload slot) i <| .branch (low 0xff (.var i)) next (error 0xabd80224))
      c (managing M c.w user script) := by
  have at_ : slot.eval M e = managerSlot user M.caller := by
    rw [W.like_sound hF hs]
    show keccak (wordBytes M.caller.toU256 ++ wordBytes ((W.hash2 u (.lit 0x3c)).eval M e)) = _
    rw [val_slot hu]
    rfl
  refine .read fun h => ?_
  have h : e.w i = c.w.storage (managerSlot user M.caller) := h.trans (congrArg c.w.storage at_)
  have byte : (low 0xff (.var i)).eval M e = c.w.managerByte user M.caller := by
    show BitVec.ofNat 256 0xff &&& e.w i = _
    rw [h, ← field_low]
    rfl
  unfold managing
  refine .branch (fun yes => ?_) fun no => ?_
  · have yes : c.w.Manages user M.caller := fun h => yes (byte.trans h)
    rw [ite_eq_left yes]
    exact go
  · have no : ¬c.w.Manages user M.caller := fun h => h (byte.symm.trans no)
    rw [ite_eq_right no]
    exact .reverts (error_bytes (by decide))

theorem panic_bytes {n : Nat} : bytesOf M e [head 0x4e487b71, .word (.lit n)] = panic n := bytesOf_call (by decide) [_]

/-- F-10 and F-11: a mode above 2 is refused. -/
theorem does_checkingMode {m : W} {next : Tree} {mode : U256} {data : Option ByteArray} {script : Script}
    (hm : m.eval M e = mode) (hd : ∀ d, data = some d → d = panic 0x21)
    (go : mode.toNat ≤ 2 → Does K static M state substate whole e next c script) :
    Does K static M state substate whole e
      (.branch (.bin .gt m (.lit 2)) (.revert [head 0x4e487b71, .word (.lit 0x21)]) next) c
      (checkingMode mode data script) := by
  have iff : (W.bin .gt m (.lit 2)).eval M e ≠ 0 ↔ 2 < mode.toNat := by
    rw [← W.true_iff, ← hm]
    exact Iff.rfl
  unfold checkingMode
  refine .branch (fun big => ?_) fun fine => ?_
  · rw [ite_eq_right (Nat.not_le.mpr (iff.mp big))]
    exact .one (.revert fun d h => panic_bytes.trans (hd d h).symm)
  · have : mode.toNat ≤ 2 := Nat.le_of_not_lt fun h => iff.mpr h fine
    rw [ite_eq_left this]
    exact go this

end AaveV3EthereumVerify.Proofs.Pool
