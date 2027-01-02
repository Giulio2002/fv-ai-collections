import AaveV3EthereumVerify.Proofs.Sym.Start

/-!
# Loops (`AaveV3EthereumVerify.Proofs.Sym.Loop`)

`explore` cannot follow a loop to its end when the calldata says how often it turns. Many goals do not need that. A
`Place` is a jump destination with the words of the stack that are fixed there, such as return addresses. All else
is unknown: the other words, the memory and the return data.

`Place.tree` lets the executor run from a place, up to the next places of a list. When each of these trees keeps an
invariant, every run from a place meets the goal, whatever the gas and however often it turns: `covers_of_places`.
The gas goes down with every turn, and the proof is an induction over it. `Place.closed` is the simple case, for
goals about writes only: no tree writes.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Spec

variable {p : Par} {M : Msg} {bound : Nat} {Q : Goal} {log0 : Array Log} {s : SFrame} {e e₀ : Env} {c : Cfg}
  {evm : Frame}

/-! ## Goals about writes only -/

/-- The goal asks for nothing but the writes. -/
structure Goal.Free (Q : Goal) : Prop where
  stop : ∀ calls b, Q.stop calls b
  sent : ∀ calls s, Q.sent calls s
  static : Q.static

/-- The tree has no write to storage, and stops on purpose only where `ok` allows it. -/
def Tree.free (ok : SFrame → Bool) : Tree → Bool
  | .stuck _ => false
  | .cut s => ok s
  | .stop _ => true
  | .revert _ => true
  | .bad _ => true
  | .branch _ yes no => yes.free ok && no.free ok
  | .read _ _ next => next.free ok
  | .sstore _ _ _ => false
  | .tstore _ _ _ => false
  | .log _ _ next => next.free ok
  | .call _ _ _ _ _ next => next.free ok

theorem Tree.holds_of_free {ok : SFrame → Bool} {K : SFrame → Cfg → Prop} (free : Q.Free)
    (hK : ∀ s c, ok s = true → K s c) : ∀ {t : Tree} {c : Cfg}, t.free ok = true → t.holds K Q M log0 e c
  | .stuck _, _, h => nomatch h
  | .cut s, c, h => hK s c h
  | .stop _, _, _ => fun _ _ _ _ _ _ => free.stop ..
  | .revert _, _, _ => fun _ _ _ _ => free.stop ..
  | .bad _, _, _ => fun _ _ _ => free.stop ..
  | .branch _ yes no, _, h => by
    simp only [Tree.free, Bool.and_eq_true] at h
    exact ⟨fun _ => holds_of_free free hK h.1, fun _ => holds_of_free free hK h.2⟩
  | .read _ _ next, _, h => fun _ => holds_of_free (t := next) free hK h
  | .sstore _ _ _, _, h => nomatch h
  | .tstore _ _ _, _, h => nomatch h
  | .log _ _ next, _, h => ⟨fun _ => free.static, fun _ => holds_of_free (t := next) free hK h⟩
  | .call _ _ _ _ _ next, _, h =>
    ⟨fun _ _ _ _ _ _ => ⟨fun _ _ => free.sent .., holds_of_free (t := next) free hK h⟩,
      fun _ _ _ => holds_of_free (t := next) free hK h⟩

/-! ## Places -/

/-- A jump destination, and what is fixed of the stack there: for each word its value, or nothing. -/
structure Place where
  pc : Nat
  stack : List (Option Nat)

/-- The words of the stack. A word that is not fixed is the variable with the number of its place. -/
def Place.words : List (Option Nat) → Nat → List W
  | [], _ => []
  | some n :: hs, i => .lit n :: words hs (i + 1)
  | none :: hs, i => .var i :: words hs (i + 1)

/-- The frame just after the jump destination. The last variable is the gas that is left there. -/
def Place.frame (h : Place) : SFrame where
  pc := h.pc + 1
  stack := Place.words h.stack 0
  mem := [(.lit 0, .data (.ret 0) (.lit 0) (.rsize 0))]
  nw := h.stack.length + 1
  nb := 2
  ret := some 1
  gasVars := [h.stack.length]
  since := P
  top := 2 ^ 138

def Place.fitsStack : List (Option Nat) → List W → Bool
  | [], [] => true
  | some n :: hs, w :: ws => w.same (.lit n) && fitsStack hs ws
  | none :: hs, _ :: ws => fitsStack hs ws
  | _, _ => false

/-- The frame `s` is at this place. -/
def Place.fits (h : Place) (s : SFrame) : Bool := Nat.beq h.pc s.pc && Place.fitsStack h.stack s.stack

theorem Place.length_of_fits : ∀ {hs : List (Option Nat)} {ws : List W}, Place.fitsStack hs ws = true →
    ws.length = hs.length
  | [], [], _ => rfl
  | some _ :: hs, _ :: ws, h => by
    simp only [Place.fitsStack, Bool.and_eq_true] at h
    exact congrArg (· + 1) (length_of_fits h.2)
  | none :: hs, _ :: ws, h => congrArg (· + 1) (length_of_fits (hs := hs) (ws := ws) h)

theorem Place.words_eval : ∀ {hs : List (Option Nat)} {ws : List W} {i : Nat}, Place.fitsStack hs ws = true →
    (∀ j x, (ws.map (W.eval M e₀))[j]? = some x → e.w (i + j) = x) →
    (Place.words hs i).map (W.eval M e) = ws.map (W.eval M e₀)
  | [], [], _, _, _ => rfl
  | some n :: hs, w :: ws, i, h, hw => by
    simp only [Place.fitsStack, Bool.and_eq_true] at h
    show W.eval M e (.lit n) :: _ = W.eval M e₀ w :: _
    rw [W.eq_of_same h.1, words_eval h.2 fun j x hx => ?_]
    · rfl
    · rw [Nat.add_assoc, Nat.add_comm 1]
      exact hw (j + 1) x hx
  | none :: hs, w :: ws, i, h, hw => by
    have h : Place.fitsStack hs ws = true := h
    show e.w i :: _ = W.eval M e₀ w :: _
    rw [words_eval h fun j x hx => ?_]
    · rw [show e.w i = W.eval M e₀ w from hw 0 _ rfl]
    · rw [Nat.add_assoc, Nat.add_comm 1]
      exact hw (j + 1) x hx

/-- The values of the variables of a place, taken from a real frame. -/
def Place.env (h : Place) (evm : Frame) : Env where
  w i := if i = h.stack.length then BitVec.ofNat 256 evm.gas else evm.stack.val[i]?.getD 0
  b k := if k = 0 then evm.memory else if k = 1 then evm.returnData else .empty

/-- The frame just after a jump destination. -/
def afterDest (evm : Frame) : Frame := { evm with gas := evm.gas - 1, pc := evm.pc + 1 }

theorem Place.sat {h : Place} (fits : p.Fits M) (all : 2 ^ 138 ≤ p.L.reply) (fit : h.fits s = true)
    (sat : Sat p M log0 s e₀ c evm) : Sat p M log0 h.frame (h.env (afterDest evm)) c (afterDest evm) := by
  unfold Place.fits at fit
  rw [Bool.and_eq_true] at fit
  obtain ⟨pc, stack⟩ := fit
  have pc := Nat.eq_of_beq_eq_true pc
  have v := sat.val e₀ (.refl sat.hold)
  have fix := sat.fix
  have gasP := fits.gas
  have paid := fix.fits
  have size : evm.memory.size < 2 ^ 138 := size_lt_of_gas (gas := M.gas) (by omega) gasP
  have ret : evm.returnData.size ≤ p.L.reply := by
    rw [v.ret]
    split
    · exact Nat.zero_le _
    · exact sat.hold.reply _
  refine ⟨⟨fix.running, fix.error, fix.output, fix.message, fix.code, fix.jumps, ?_, fix.world, fix.logs, ?_, ?_,
    fun hne => ?_, ?_, fix.depth⟩, ⟨sat.hold.calldata, fun k => ?_, sat.hold.small, sat.hold.smallCalldata⟩,
    fun e he => ⟨?_, ⟨fun i => ?_, fun w hw => ?_, v.mem.words⟩, ?_, (fun _ h => nomatch h), fun i hi => ?_⟩⟩
  · show evm.pc + 1 = h.pc + 1
    rw [fix.pc, pc]
  · show evm.gas - 1 + memoryGasCost evm.memory.size ≤ M.gas
    omega
  · show M.gas ≤ evm.gas - 1 + memoryGasCost evm.memory.size + p.slack + 0 + P + uses c.done
    omega
  · show M.gas ≤ p.slack + p.lax + 0 + uses c.done.dropLast + 64 * (evm.gas - 1 + memoryGasCost evm.memory.size + P) + 63
    omega
  · exact Nat.le_of_lt size
  · show (if k = 0 then evm.memory else if k = 1 then evm.returnData else ByteArray.empty).size ≤ p.L.reply
    split
    · omega
    · split
      · exact ret
      · exact Nat.zero_le _
  · show evm.stack.val = (Place.words h.stack 0).map (W.eval M e)
    rw [Place.words_eval stack (e₀ := e₀) fun j x hx => ?_]
    · exact v.stack
    · have hj : j < h.stack.length := by
        rw [← Place.length_of_fits stack]
        have := (List.getElem?_eq_some_iff.mp hx).1
        rwa [List.length_map] at this
      rw [Nat.zero_add]
      refine (he.w j (Nat.lt_succ_of_lt hj)).trans ?_
      show (if j = h.stack.length then _ else evm.stack.val[j]?.getD 0) = x
      rw [ite_eq_right (Nat.ne_of_lt hj), v.stack, hx]
      rfl
  · have hb : e.b 0 = evm.memory := he.b 0 (by show 0 < 2; omega)
    have hs : (W.eval M e (.rsize 0)).toNat = evm.memory.size := by rw [he.hold.rsize, hb]
    show byteAtOrZero evm.memory i = if 0 ≤ i ∧ i < 0 + (W.eval M e (.rsize 0)).toNat then
      byteAtOrZero (e.b 0) (0 + (i - 0)) else 0
    rw [hs, hb, Nat.zero_add, Nat.zero_add, Nat.sub_zero]
    split
    · rfl
    · exact EthLib.Base.byteAtOrZero_of_size_le (by omega)
  · have hb : e.b 0 = evm.memory := he.b 0 (by show 0 < 2; omega)
    rw [List.mem_singleton.mp hw]
    right
    show 0 + (W.eval M e (.rsize 0)).toNat ≤ evm.memory.size
    rw [he.hold.rsize, hb]
    omega
  · exact (he.b 1 (by show 1 < 2; omega)).symm
  · rw [List.mem_singleton.mp hi, he.w _ (Nat.lt_succ_self _)]
    show evm.gas - 1 ≤ (if h.stack.length = h.stack.length then BitVec.ofNat 256 (evm.gas - 1) else _).toNat
    rw [ite_eq_left rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold P at gasP; omega)]

/-! ## Loops -/

/-- Goes on from place number `i`, with these words on the stack. -/
abbrev Tree.goto (i : Nat) (stack : List W) : Tree := .cut { pc := i, stack }

/-- The number of the first place that `s` is at. -/
def Place.number (s : SFrame) : List Place → Nat → Option Nat
  | [], _ => none
  | h :: hs, i => bif h.fits s then some i else number s hs (i + 1)

/-- Where the executor stops, only the place and the stack are kept. With a `ghost`, the variable of the gas at
the last place, it also checks that a gas opcode or a jump destination was paid since then. -/
def Place.arrive (hs : List Place) (ghost : Option Nat) (s : SFrame) : Tree :=
  bif (match ghost with
    | none => true
    | some g => s.gasVars.contains g) then
    match Place.number s hs 0 with
    | some i => .goto i s.stack
    | none => .stuck s.pc
  else .stuck s.pc

theorem Place.number_spec {s : SFrame} : ∀ {hs : List Place} {i n : Nat}, Place.number s hs i = some n →
    ∃ h, i ≤ n ∧ hs[n - i]? = some h ∧ h.fits s = true
  | h :: hs, i, n, hn => by
    unfold Place.number at hn
    cases hf : h.fits s with
    | true =>
      rw [hf] at hn
      cases hn
      exact ⟨h, Nat.le_refl _, by rw [Nat.sub_self]; rfl, hf⟩
    | false =>
      rw [hf] at hn
      obtain ⟨h', h1, h2, h3⟩ := number_spec (hs := hs) (i := i + 1) hn
      refine ⟨h', by omega, ?_, h3⟩
      rw [show n - i = (n - (i + 1)) + 1 by omega]
      exact h2

/-- All that the code does from a place, up to the next places. -/
def Place.tree (p : Par) (hs : List Place) (n : Nat) (h : Place) : Tree :=
  (explore p (fun s => hs.any fun h => Nat.beq h.pc s.pc) n h.frame).bind (Place.arrive hs (some h.stack.length))

/-- All places are jump destinations. -/
def Place.dests (p : Par) (hs : List Place) : Bool :=
  hs.all fun h => Nat.blt h.pc p.pr.size && Nat.beq (p.pr.byte h.pc) 0x5b

/-- The words of the stack at a place. -/
def Place.vars (h : Place) (e : Env) : List U256 := (List.range h.stack.length).map e.w

/-- What the places ask of an invariant `I`, which speaks of the words on the stack, of the gas that is left, and of
the world. Each turn takes some gas. -/
def Place.KeepGas (p : Par) (M : Msg) (Q : Goal) (log0 : Array Log) (hs : List Place) (n : Nat)
    (I : Nat → List U256 → Nat → Cfg → Prop) : Prop :=
  ∀ i h, hs[i]? = some h → ∀ e c g, p.L.Hold M e → Q.At M c → I i (h.vars e) g c →
    (Place.tree p hs n h).holds (fun s c' => ∀ g' < g, I s.pc (s.stack.map (W.eval M e)) g' c') Q M log0 e c

/-- The same for an invariant that does not speak of the gas. -/
def Place.Keep (p : Par) (M : Msg) (Q : Goal) (log0 : Array Log) (hs : List Place) (n : Nat)
    (I : Nat → List U256 → Cfg → Prop) : Prop :=
  ∀ i h, hs[i]? = some h → ∀ e c, p.L.Hold M e → Q.At M c → I i (h.vars e) c →
    (Place.tree p hs n h).holds (fun s c' => I s.pc (s.stack.map (W.eval M e)) c') Q M log0 e c

theorem Place.Keep.gas {hs : List Place} {n : Nat} {I : Nat → List U256 → Cfg → Prop}
    (keep : Place.Keep p M Q log0 hs n I) : Place.KeepGas p M Q log0 hs n fun i l _ c => I i l c :=
  fun i h hi e c _ hold sent inv => (keep i h hi e c hold sent inv).mono fun _ _ now _ _ => now

theorem Place.vars_eq {h : Place} (fit : h.fits s = true) (sat : Sat p M log0 s e₀ c evm)
    (he : ∀ i < h.stack.length, e.w i = (h.env (afterDest evm)).w i) : h.vars e = evm.stack.val := by
  have len : evm.stack.val.length = h.stack.length := by
    rw [sat.stk, List.length_map, Place.length_of_fits (Bool.and_eq_true_iff.mp fit).2]
  refine List.ext_getElem? fun i => ?_
  unfold Place.vars
  rw [List.getElem?_map]
  by_cases hi : i < h.stack.length
  · rw [List.getElem?_range hi, Option.map_some, he i hi]
    show some (if i = h.stack.length then _ else evm.stack.val[i]?.getD 0) = _
    rw [ite_eq_right (Nat.ne_of_lt hi), List.getElem?_eq_getElem (by omega)]
    rfl
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega), List.getElem?_eq_none (by omega)]
    rfl

/-- Every run from one of the places meets the goal, if the invariant holds there. -/
theorem covers_of_places (fits : p.Fits M) (all : 2 ^ 138 ≤ p.L.reply) (big : P ≤ p.B)
    {hs : List Place} {n : Nat} (dests : Place.dests p hs = true) {I : Nat → List U256 → Nat → Cfg → Prop}
    (keep : Place.KeepGas p M Q log0 hs n I) :
    ∀ (g : Nat) {i : Nat} {h : Place} {s : SFrame} {e₀ : Env} {c : Cfg} {evm : Frame}, evm.gas = g →
      hs[i]? = some h → h.fits s = true → Sat p M log0 s e₀ c evm → Q.At M c → I i evm.stack.val evm.gas c →
      Covers p M bound Q c.done evm := by
  intro g
  induction g using Nat.strongRecOn with
  | ind g ih =>
  intro i h s e₀ c evm hg hi fit sat sent inv
  have check := List.all_eq_true.mp dests h (List.mem_of_getElem? hi)
  rw [Bool.and_eq_true] at check
  obtain ⟨inside, dest⟩ := check
  have pc : h.pc = s.pc := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp fit).1
  have at_ : At p s .jumpdest := by
    refine ⟨pc ▸ Nat.le_of_ble_eq_true inside, ?_⟩
    rw [← pc, Nat.eq_of_beq_eq_true dest]
    rfl
  have hstep := sat.step_eq fits at_ (run := jumpdestStep) rfl
  rw [jumpdestStep_eq, charge_next, show GasCosts.OPCODE_JUMPDEST = 1 from rfl] at hstep
  have gasP := fits.gas
  have paid := sat.fix.fits
  by_cases less : evm.gas < 1
  · rw [ite_eq_left less] at hstep
    refine Covers.halt sat.fix.running hstep (sent _ sat.fix.world) (.inl (.inl ⟨rfl, ?_, fun _ => ?_⟩)) <;> omega
  · rw [ite_eq_right less] at hstep
    refine Covers.next (after := afterDest evm) sat.fix.running hstep (.inl (.refl _)) (sent _ sat.fix.world) ?_
    have sat' := Place.sat fits all fit sat
    refine explore_sound fits (fun s => hs.any fun h => Nat.beq h.pc s.pc) n h.frame
      (fun s' e' c' => (Place.arrive hs (some h.stack.length) s').holds
          (fun s c' => ∀ g' < evm.gas, I s.pc (s.stack.map (W.eval M e')) g' c') Q M log0 e' c' ∧
        (e'.w h.stack.length).toNat = evm.gas - 1) _ c _ sat' sent
      (fun s' e₁ c' evm' sat'' sent' known => ?_) fun e he => ?_
    · obtain ⟨back, value⟩ := known e₁ (.refl sat''.hold)
      have back : (bif s'.gasVars.contains h.stack.length then
          (match Place.number s' hs 0 with
            | some i => .goto i s'.stack
            | none => .stuck s'.pc)
          else .stuck s'.pc : Tree).holds (fun s c' => ∀ g' < evm.gas, I s.pc (s.stack.map (W.eval M e₁)) g' c') Q M
            log0 e₁ c' := back
      cases ghost : s'.gasVars.contains h.stack.length with
      | false => rw [ghost] at back; exact back.elim
      | true =>
        rw [ghost, Bool.cond_true] at back
        split at back
        · rename_i k hk
          obtain ⟨h', -, hh, fit'⟩ := Place.number_spec hk
          have := (sat''.val e₁ (.refl sat''.hold)).gasVars _ (List.contains_iff_mem.mp ghost)
          refine ih evm'.gas (by omega) rfl hh fit' sat'' sent' ?_
          rw [sat''.stk]
          exact back _ (by omega)
        · exact back.elim
    · have value : (e.w h.stack.length).toNat = evm.gas - 1 := by
        rw [he.w _ (Nat.lt_succ_self _)]
        show (if h.stack.length = h.stack.length then BitVec.ofNat 256 (evm.gas - 1) else _).toNat = _
        rw [ite_eq_left rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold P at gasP; omega)]
      have vars : h.vars e = evm.stack.val := Place.vars_eq fit sat fun i hi => he.w i (Nat.lt_succ_of_lt hi)
      have tree := (Tree.holds_bind _ _ _ _).mp (keep i h hi e c _ he.hold sent (vars ▸ inv))
      exact tree.mono fun s' c' hs' => ⟨hs', value⟩

/-- Every run from the start meets the goal, when the executor starts with the facts `F0` and stops at the places. -/
theorem good_of_places_gas {entry : TransactionState} {entrySubstate : Substate}
    (fits : p.Fits M) (holds : p.Holds M) (all : 2 ^ 138 ≤ p.L.reply) (big : P ≤ p.B)
    {hs : List Place} {n m : Nat} (dests : Place.dests p hs = true) {I : Nat → List U256 → Nat → Cfg → Prop}
    (keep : Place.KeepGas p M Q entrySubstate.logs hs n I) {F0 : Facts} (hF : ∀ e, p.L.Hold M e → F0.Hold M e)
    {stops : SFrame → Bool} (sent : Q.At M (.start M entry))
    (tree : ∀ e, p.L.Hold M e → ((explore p stops m { facts := F0 }).bind (Place.arrive hs none)).holds
      (fun s c => ∀ g ≤ M.gas, I s.pc (s.stack.map (W.eval M e)) g c) Q M entrySubstate.logs e (.start M entry))
    {calls : List OutCall} {last : Frame} {runChild : MessageRunner Spec.F Nat M.gas}
    (path : Path runChild (firstFrame M entry entrySubstate) calls last) (real : ∀ oc ∈ calls, RealCall p.L oc) :
    Good p M Q calls last := by
  refine explore_sound fits stops m { facts := F0 } (fun s e c => (Place.arrive hs none s).holds
      (fun s c => ∀ g ≤ M.gas, I s.pc (s.stack.map (W.eval M e)) g c) Q M entrySubstate.logs e c) .start (.start M entry) _
    (sat_start holds hF) sent (fun s' e₁ c' evm' sat' sent' known => ?_)
    (fun e he => (Tree.holds_bind _ _ _ _).mp (tree e he.hold)) runChild calls last path real
  have back := known e₁ (.refl sat'.hold)
  unfold Place.arrive at back
  rw [Bool.cond_true] at back
  split at back
  · rename_i k hk
    obtain ⟨h', -, hh, fit'⟩ := Place.number_spec hk
    refine covers_of_places fits all big dests keep _ rfl hh fit' sat' sent' ?_
    rw [sat'.stk]
    exact back _ (by have := sat'.fix.fits; omega)
  · exact back.elim

/-- The same for an invariant that does not speak of the gas. -/
theorem good_of_places {entry : TransactionState} {entrySubstate : Substate}
    (fits : p.Fits M) (holds : p.Holds M) (all : 2 ^ 138 ≤ p.L.reply) (big : P ≤ p.B)
    {hs : List Place} {n m : Nat} (dests : Place.dests p hs = true) {I : Nat → List U256 → Cfg → Prop}
    (keep : Place.Keep p M Q entrySubstate.logs hs n I) {F0 : Facts} (hF : ∀ e, p.L.Hold M e → F0.Hold M e)
    {stops : SFrame → Bool} (sent : Q.At M (.start M entry))
    (tree : ∀ e, p.L.Hold M e → ((explore p stops m { facts := F0 }).bind (Place.arrive hs none)).holds
      (fun s c => I s.pc (s.stack.map (W.eval M e)) c) Q M entrySubstate.logs e (.start M entry))
    {calls : List OutCall} {last : Frame} {runChild : MessageRunner Spec.F Nat M.gas}
    (path : Path runChild (firstFrame M entry entrySubstate) calls last) (real : ∀ oc ∈ calls, RealCall p.L oc) :
    Good p M Q calls last :=
  good_of_places_gas fits holds all big dests keep.gas hF sent
    (fun e hold => (tree e hold).mono fun _ _ now _ _ => now) path real

/-! ## Goals about writes only -/

/-- From each place the executor finds no write, and comes back only to one of the places, with less gas. -/
def Place.closed (p : Par) (hs : List Place) (n : Nat) : Bool :=
  Place.dests p hs && hs.all fun h => (Place.tree p hs n h).free fun _ => true

theorem Place.keep_of_closed (free : Q.Free) {hs : List Place} {n : Nat} (closed : Place.closed p hs n = true) :
    Place.Keep p M Q log0 hs n fun _ _ _ => True := fun _ h hi _ _ _ _ _ =>
  Tree.holds_of_free free (fun _ _ _ => trivial)
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp closed).2 h (List.mem_of_getElem? hi))

/-- Where the executor stops at one of the places, a goal about writes has nothing left to ask. -/
def Place.reached (hs : List Place) (s : SFrame) : Tree :=
  bif hs.any (·.fits s) then .stop [] else .stuck s.pc

/-- The writes of all runs from the start, when the executor stops at the places. -/
theorem writes_of_path {entry : TransactionState} {entrySubstate : Substate}
    (fits : p.Fits M) (holds : p.Holds M) (all : 2 ^ 138 ≤ p.L.reply) (big : P ≤ p.B) (free : Q.Free)
    {hs : List Place} {n m : Nat} (closed : Place.closed p hs n = true) {stops : SFrame → Bool}
    (tree : ((explore p stops m {}).bind (Place.reached hs)).Meets p M Q entry entrySubstate.logs)
    {calls : List OutCall} {last : Frame} {runChild : MessageRunner Spec.F Nat M.gas}
    (path : Path runChild (firstFrame M entry entrySubstate) calls last) (real : ∀ oc ∈ calls, RealCall p.L oc) :
    Good p M Q calls last := by
  refine explore_sound fits stops m {} (fun s e c => (Place.reached hs s).holds (fun _ _ => False) Q M
    entrySubstate.logs e c) .start (.start M entry) _ (sat_start holds fun _ _ _ h => nomatch h)
    (fun _ _ => free.sent ..)
    (fun s' e₁ c' evm' sat' sent' known => ?_)
    (fun e he => (Tree.holds_bind _ _ _ _).mp (tree e he.hold)) runChild calls last path real
  have known := known e₁ (.refl sat'.hold)
  unfold Place.reached at known
  cases hc : hs.any (·.fits s') with
  | false => rw [hc] at known; exact known.elim
  | true =>
    obtain ⟨h, mem, fit⟩ := List.any_eq_true.mp hc
    obtain ⟨i, hi⟩ := List.getElem?_of_mem mem
    exact covers_of_places fits all big (Bool.and_eq_true_iff.mp closed).1 (Place.keep_of_closed free closed).gas _ rfl
      hi fit sat' sent' trivial

end AaveV3EthereumVerify.Proofs.Sym
