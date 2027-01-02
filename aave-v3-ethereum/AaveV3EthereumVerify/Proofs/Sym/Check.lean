import AaveV3EthereumVerify.Proofs.Sym.Loop

/-!
# Boolean tests on trees (`AaveV3EthereumVerify.Proofs.Sym.Check`)

Many statements about a run need only a little of what the executor found: which calls came before, what the path
tested, and whether storage was written since. `Know` keeps just that along a path of a tree. A `Plan` has one
boolean test for each kind of event: a write, a call, an end. `Tree.check` runs the tests on a whole tree, and
`good_of_check` gives the goal for every run, when `Plan.Fits` says what each test proves.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Spec

/-! ## What a path knows -/

/-- A call that the path has sent: variable `flag` is its flag, and return data `reply` its reply. -/
structure Ask where
  kind : CallKind
  dest : W
  input : List Piece
  flag : Nat
  reply : Nat

/-- What a path knows at one point. -/
structure Know where
  /-- The conditions that it has passed. -/
  facts : Facts := []
  /-- The value of the transient slot that the plan watches. -/
  flag : Option W := none
  /-- The storage words that it has read and that are still the same, with the variables. -/
  reads : List (W × Nat) := []
  /-- The calls that it has sent, the last one first. -/
  asks : List Ask := []
  /-- No call was sent. -/
  quiet : Bool := false
  /-- The storage is as the last callee left it, or as it was at the start. -/
  clean : Bool := false
  /-- The storage is as it was at the start, and all calls were static ones. -/
  still : Bool := false
  /-- The mark of the plan is reached. -/
  mark : Bool := false

/-- What the tests of a plan speak about. -/
structure Setting where
  /-- The transient slot that the plan watches. -/
  slot : Nat
  /-- The world at the start. -/
  start : World
  /-- What the goal assumes of the calls so far. -/
  assumes : List OutCall → Prop := fun _ => True
  /-- What the mark means. -/
  marked : List OutCall → Prop := fun _ => True
  /-- What holds of the calls at every moment. -/
  inv : List OutCall → Prop := fun _ => True

/-- The real call `oc` is the one that `a` describes. -/
structure Ask.Is (M : Msg) (e : Env) (a : Ask) (oc : OutCall) : Prop where
  sends : oc.Sends M a.kind (toAddressMasked (a.dest.eval M e)) (bytesOf M e a.input)
  flag : e.w a.flag = if oc.ended.error.isNone then 1 else 0
  reply : e.b a.reply = oc.ended.output

/-- The storage that the last of these calls left, or the first one. -/
def lastStorage (M : Msg) (start : World) (calls : List OutCall) : U256 → U256 :=
  match calls.getLast? with
  | some last => (last.reply M.currentTarget).world.storage
  | none => start.storage

/-- The call was a static one. -/
def IsStatic (M : Msg) (oc : OutCall) : Prop := ∃ dest input, oc.Sends M .staticcall dest input

/-- All that the path knows is true. -/
structure Knows (S : Setting) (M : Msg) (k : Know) (e : Env) (c : Cfg) : Prop where
  facts : k.facts.Hold M e
  flag : S.assumes c.done → ∀ v, k.flag = some v → c.w.transient (BitVec.ofNat 256 S.slot) = v.eval M e
  reads : ∀ r ∈ k.reads, e.w r.2 = c.w.storage (r.1.eval M e)
  asks : ∀ a ∈ k.asks, e.w a.flag ≠ 0 → ∃ oc ∈ c.done, a.Is M e oc
  quiet : k.quiet = true → c.done = []
  clean : k.clean = true → c.w.storage = lastStorage M S.start c.done
  still : k.still = true → c.w.storage = S.start.storage ∧ ∀ oc ∈ c.done, IsStatic M oc
  mark : k.mark = true → S.marked c.done

/-! ## Plans -/

/-- What must hold for certain at a loop. -/
structure Held where
  flag : Option Nat := none
  quiet : Bool := false
  clean : Bool := false
  still : Bool := false
  mark : Bool := false

/-- One test for each kind of event. -/
structure Plan where
  /-- The transient slot that the plan watches. -/
  slot : Nat := 0
  /-- What each callee leaves in that slot, as the goal assumes. -/
  left : Option Nat := none
  /-- The goal assumes nothing of the calls. Then the value of the slot may decide branches. -/
  trust : Bool := false
  /-- In a static call the run may end at a write. -/
  static : Bool := true
  /-- The message is a static call. -/
  only : Bool := false
  mark : Know → Bool := fun _ => false
  stop : Know → List Piece → Bool := fun _ _ => true
  revert : Know → List Piece → Bool := fun _ _ => true
  bad : Know → EvmError → Bool := fun _ _ => true
  sstore : Know → W → W → Bool := fun _ _ _ => true
  tstore : Know → W → W → Bool := fun _ _ _ => true
  call : Know → CallKind → W → List Piece → Bool := fun _ _ _ _ => true

/-- `a` is the slot number `n`. -/
def W.isNum (n : Nat) (a : W) : Bool := a.same (.lit n)

namespace Know

def learn (k : Know) (cond : W) (b : Bool) : Know := { k with facts := (cond, b) :: k.facts }

/-- After a read of storage. -/
def sload (k : Know) (slot : W) (i : Nat) : Know := { k with reads := (slot, i) :: k.reads }

/-- After a read of transient storage. -/
def tload (P : Plan) (k : Know) (slot : W) (i : Nat) : Know :=
  bif slot.isNum P.slot then
    match k.flag with
    | some (.lit n) => bif P.trust then k.learn (.bin .eq (.var i) (.lit n)) true else k
    | _ => { k with flag := some (.var i) }
  else k

def read (P : Plan) (k : Know) : Read → Nat → Know
  | .sload slot, i => k.sload slot i
  | .tload slot, i => k.tload P slot i
  | _, _ => k

def sstore (k : Know) : Know := { k with reads := [], clean := false, still := false }

def tstore (P : Plan) (k : Know) (slot v : W) : Know :=
  bif slot.isNum P.slot then { k with flag := some v } else
    match slot with
    | .lit n => bif Nat.beq (n % Sym.P) (P.slot % Sym.P) then { k with flag := none } else k
    | _ => { k with flag := none }

/-- The value of the watched slot after a call that is no static one. -/
def left (P : Plan) (k : Know) : Option W :=
  match P.left, k.flag with
  | some n, some v => bif v.same (.lit n) then some v else none
  | _, _ => none

/-- After a call, or after a call that the EVM did not start. -/
def called (P : Plan) (k : Know) (a : Ask) : Know :=
  match a.kind with
  | .staticcall => { k with asks := a :: k.asks, quiet := false }
  | _ => { k with asks := a :: k.asks, flag := k.left P, reads := [], quiet := false, still := false }

/-- What the path knows is enough for a loop. -/
def enough (L : Limits) (P : Plan) (k : Know) (h : Held) : Bool :=
  (match h.flag with
    | none => true
    | some n => match k.flag with
      | some v => v.same (.lit n) || (v.decide L k.facts == some false && Nat.beq n 0)
      | none => false) &&
    ((!h.quiet || k.quiet) && ((!h.clean || k.clean) && ((!h.still || k.still) && (!h.mark || (k.mark || P.mark k)))))

end Know

/-- What a path knows at a loop, and the facts of the message. -/
def Held.know (F0 : Facts) (h : Held) : Know :=
  { facts := F0, flag := h.flag.map .lit, quiet := h.quiet, clean := h.clean, still := h.still, mark := h.mark }

/-- Runs the tests of the plan on the tree. `cut` is the test at each place where the tree goes on. -/
def Tree.follow (L : Limits) (P : Plan) (cut : Know → SFrame → Bool) : Know → Tree → Bool
  | _, .stuck _ => false
  | k, .cut s => cut k s
  | k, .stop out => P.stop k out
  | k, .revert out => P.revert k out
  | k, .bad x => P.bad k x
  | k, .branch cond yes no => match cond.decide L k.facts with
    | some true => yes.follow L P cut k
    | some false => no.follow L P cut k
    | none => yes.follow L P cut (k.learn cond true) && no.follow L P cut (k.learn cond false)
  | k, .read r i next => next.follow L P cut (k.read P r i)
  | k, .sstore slot v next => P.static && (P.only || (P.sstore k slot v && next.follow L P cut k.sstore))
  | k, .tstore slot v next => P.static && (P.only || (P.tstore k slot v && next.follow L P cut (k.tstore P slot v)))
  | k, .log _ _ next => P.static && (P.only || next.follow L P cut k)
  | k, .call kind dest input i j next =>
    P.call k kind dest input && next.follow L P cut (k.called P ⟨kind, dest, input, i, j⟩)

/-- The same when `loops` says what holds at each place where the tree goes on. -/
def Tree.check (L : Limits) (P : Plan) (loops : List Held) (k : Know) (t : Tree) : Bool :=
  t.follow L P (fun k s => match loops[s.pc]? with
    | some h => k.enough L P h
    | none => false) k

/-! ## What the tests prove -/

variable {S : Setting} {M : Msg} {Q : Goal} {log0 : Array Log} {P : Plan} {k : Know} {e : Env} {c : Cfg}

/-- Each test of the plan proves what the goal asks for at that event. -/
structure Plan.Fits (P : Plan) (S : Setting) (Q : Goal) (M : Msg) (log0 : Array Log) : Prop where
  slot : S.slot = P.slot
  assumes : ∀ calls oc, S.assumes (calls ++ [oc]) → S.assumes calls ∧ ∀ n, P.left = some n →
    (World.of oc.ended.state M.currentTarget).transient (BitVec.ofNat 256 P.slot) = BitVec.ofNat 256 n := by
      exact fun _ _ _ => ⟨trivial, (fun _ h => nomatch h)⟩
  trust : P.trust = true → ∀ calls, S.assumes calls := by exact fun h => nomatch h
  static : P.static = true → M.isStatic = true → Q.static := by exact fun _ _ => trivial
  only : P.only = true → M.isStatic = true := by exact fun h => nomatch h
  /-- The mark stays. -/
  marked : ∀ calls oc, S.marked calls → S.marked (calls ++ [oc]) := by exact fun _ _ _ => trivial
  mark : ∀ k e c, P.mark k = true → Knows S M k e c → S.marked c.done := by exact fun _ _ _ h => nomatch h
  stop : ∀ k out e c, P.stop k out = true → Knows S M k e c → ∀ b : Frame, b.running = false → b.error = none →
    b.output = bytesOf M e out → c.w.Is M.currentTarget b.state → b.substate.logs = log0 ++ c.logs →
    Q.stop c.done b := by exact fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  revert : ∀ k out e c, P.revert k out = true → Knows S M k e c → ∀ b : Frame, b.running = false →
    b.error = some .revert → b.output = bytesOf M e out → Q.stop c.done b := by
      exact fun _ _ _ _ _ _ _ _ _ _ => trivial
  bad : ∀ k x e c, P.bad k x = true → Knows S M k e c → ∀ b : Frame, b.running = false → b.error = some x →
    Q.stop c.done b := by exact fun _ _ _ _ _ _ _ _ _ => trivial
  sstore : ∀ k slot v e c, P.sstore k slot v = true → Knows S M k e c → S.inv c.done →
    let w := c.w.store (slot.eval M e) (v.eval M e)
    (∀ s s', c.w.Is M.currentTarget s → w.Is M.currentTarget s' → Q.wrote c.done s s') ∧
      ∀ s, w.Is M.currentTarget s → Q.sent c.done s
  tstore : ∀ k slot v e c, P.tstore k slot v = true → Knows S M k e c → S.inv c.done →
    let w := c.w.tstore (slot.eval M e) (v.eval M e)
    (∀ s s', c.w.Is M.currentTarget s → w.Is M.currentTarget s' → Q.wrote c.done s s') ∧
      ∀ s, w.Is M.currentTarget s → Q.sent c.done s
  call : ∀ k kind dest input e c (oc : OutCall), P.call k kind dest input = true → Knows S M k e c → S.inv c.done →
    oc.Sends M kind (toAddressMasked (dest.eval M e)) (bytesOf M e input) → c.w.Is M.currentTarget oc.caller.state →
    (kind = .staticcall → c.w.Kept M.currentTarget oc.ended.state) →
    S.inv (c.done ++ [oc]) ∧ ∀ s, (World.of oc.ended.state M.currentTarget).Is M.currentTarget s →
      Q.sent (c.done ++ [oc]) s

theorem Knows.learn (h : Knows S M k e c) {cond : W} {b : Bool} (hc : cond.eval M e ≠ 0 ↔ b = true) :
    Knows S M (k.learn cond b) e c :=
  ⟨h.facts.cons hc, h.flag, h.reads, h.asks, h.quiet, h.clean, h.still, h.mark⟩

theorem Knows.read (h : Knows S M k e c) (fits : P.Fits S Q M log0) (r : Read) (i : Nat)
    (hr : e.w i = r.value M e c.w) : Knows S M (k.read P r i) e c := by
  cases r with
  | sload slot =>
    refine ⟨h.facts, h.flag, fun r hr' => ?_, h.asks, h.quiet, h.clean, h.still, h.mark⟩
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact hr
    · exact h.reads r hr'
  | tload slot =>
    show Knows S M (k.tload P slot i) e c
    unfold Know.tload
    cases hs : slot.isNum P.slot with
    | false => exact h
    | true =>
      have hr : e.w i = c.w.transient (BitVec.ofNat 256 S.slot) := by
        rw [hr, fits.slot]
        show c.w.transient (slot.eval M e) = _
        rw [W.eq_of_same hs]
        rfl
      rw [Bool.cond_true]
      split
      · rename_i n hn
        cases ht : P.trust with
        | false => exact h
        | true =>
          refine h.learn ⟨fun _ => rfl, fun _ => ?_⟩
          have := hr.trans (h.flag (fits.trust ht _) _ hn)
          show (if e.w i = _ then (1 : U256) else 0) ≠ 0
          rw [ite_eq_left this]
          decide
      · refine ⟨h.facts, fun _ v hv => ?_, h.reads, h.asks, h.quiet, h.clean, h.still, h.mark⟩
        cases hv
        exact hr.symm
  | codesize _ => exact h
  | codehash _ => exact h

theorem Knows.sstore (h : Knows S M k e c) (slot v : U256) :
    Knows S M k.sstore e { c with w := c.w.store slot v } :=
  ⟨h.facts, h.flag, (fun _ hr => nomatch hr), h.asks, h.quiet, (fun hc => nomatch hc), (fun hs => nomatch hs), h.mark⟩

theorem Knows.tstore (h : Knows S M k e c) (fits : P.Fits S Q M log0) (slot v : W) :
    Knows S M (k.tstore P slot v) e { c with w := c.w.tstore (slot.eval M e) (v.eval M e) } := by
  have key : ∀ f, (S.assumes c.done → ∀ v', f = some v' →
      (c.w.tstore (slot.eval M e) (v.eval M e)).transient (BitVec.ofNat 256 S.slot) = v'.eval M e) →
      Knows S M { k with flag := f } e { c with w := c.w.tstore (slot.eval M e) (v.eval M e) } := fun f hf =>
    ⟨h.facts, hf, h.reads, h.asks, h.quiet, h.clean, h.still, h.mark⟩
  unfold Know.tstore
  cases hs : slot.isNum P.slot with
  | true =>
    refine key _ fun _ v' hv => ?_
    cases hv
    show (if _ = slot.eval M e then _ else _) = _
    rw [W.eq_of_same hs, fits.slot]
    exact ite_eq_left rfl
  | false =>
    rw [Bool.cond_false]
    split
    · rename_i n
      cases hn : Nat.beq (n % Sym.P) (P.slot % Sym.P) with
      | true => exact key none fun _ _ hv => nomatch hv
      | false =>
        refine key k.flag fun ha v' hv => ?_
        show (if BitVec.ofNat 256 S.slot = BitVec.ofNat 256 n then _ else _) = _
        rw [ite_eq_right fun same => ?_]
        · exact h.flag ha v' hv
        · have := congrArg BitVec.toNat same
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, fits.slot] at this
          rw [show n % Sym.P = P.slot % Sym.P from this.symm, Nat.beq_refl] at hn
          cases hn
    · exact key none fun _ _ hv => nomatch hv

theorem Knows.called (h : Knows S M k e c) (fits : P.Fits S Q M log0) {a : Ask} {oc : OutCall} {logs : Array Log}
    (is : a.Is M e oc) (kept : a.kind = .staticcall → c.w.Kept M.currentTarget oc.ended.state) :
    Knows S M (k.called P a) e ⟨worldAfter a.kind c.w oc M.currentTarget, logs, c.done ++ [oc]⟩ := by
  have asks : ∀ a' ∈ a :: k.asks, e.w a'.flag ≠ 0 → ∃ oc' ∈ c.done ++ [oc], a'.Is M e oc' := fun a' ha hne => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨oc, List.mem_append_right _ List.mem_cons_self, is⟩
    · obtain ⟨oc', h1, h2⟩ := h.asks a' ha hne
      exact ⟨oc', List.mem_append_left _ h1, h2⟩
  have last : (World.of oc.ended.state M.currentTarget).storage = lastStorage M S.start (c.done ++ [oc]) := by
    unfold lastStorage
    rw [List.getLast?_concat]
    rfl
  have mark : k.mark = true → S.marked (c.done ++ [oc]) := fun hm => fits.marked _ _ (h.mark hm)
  have other : Knows S M { k with asks := a :: k.asks, flag := k.left P, reads := [], quiet := false, still := false } e
      ⟨.of oc.ended.state M.currentTarget, logs, c.done ++ [oc]⟩ := by
    refine ⟨h.facts, fun ha v hv => ?_, (fun _ hr => nomatch hr), asks, (fun hq => nomatch hq), fun _ => last,
      (fun hs => nomatch hs), mark⟩
    have hv : k.left P = some v := hv
    unfold Know.left at hv
    split at hv
    · rename_i n v' hn hk
      cases hs : v'.same (.lit n) with
      | false => rw [hs] at hv; cases hv
      | true =>
        rw [hs] at hv
        cases hv
        rw [W.eq_of_same hs, fits.slot]
        exact (fits.assumes _ _ ha).2 n hn
    · cases hv
  unfold Know.called
  split
  · rename_i hk
    have kept := kept hk
    have same : worldAfter a.kind c.w oc M.currentTarget = c.w := by rw [hk]; rfl
    rw [same]
    refine ⟨h.facts, fun ha v hv => h.flag (fits.assumes _ _ ha).1 v hv, h.reads, asks, (fun hq => nomatch hq),
      fun _ => kept.storage.symm.trans last, fun hs => ?_, mark⟩
    obtain ⟨h1, h2⟩ := h.still hs
    refine ⟨h1, fun oc' ho => ?_⟩
    rcases List.mem_append.mp ho with ho | ho
    · exact h2 oc' ho
    · rw [List.mem_singleton.mp ho]
      exact ⟨_, _, hk ▸ is.sends⟩
  · rename_i hk
    have new : worldAfter a.kind c.w oc M.currentTarget = .of oc.ended.state M.currentTarget := by
      unfold worldAfter
      split
      · rename_i h; exact absurd h hk
      · rfl
    rw [new]
    exact other

theorem Knows.refused (h : Knows S M k e c) (a : Ask) (flag : e.w a.flag = 0) : Knows S M (k.called P a) e c := by
  have asks : ∀ a' ∈ a :: k.asks, e.w a'.flag ≠ 0 → ∃ oc' ∈ c.done, a'.Is M e oc' := fun a' ha hne => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact absurd flag hne
    · exact h.asks a' ha hne
  unfold Know.called
  split
  · exact ⟨h.facts, h.flag, h.reads, asks, (fun hq => nomatch hq), h.clean, h.still, h.mark⟩
  · refine ⟨h.facts, fun ha v hv => ?_, (fun _ hr => nomatch hr), asks, (fun hq => nomatch hq), h.clean,
      (fun hs => nomatch hs), h.mark⟩
    have hv : k.left P = some v := hv
    unfold Know.left at hv
    split at hv
    · rename_i n v' hn hk
      cases hs : v'.same (.lit n) with
      | false => rw [hs] at hv; cases hv
      | true =>
        rw [hs] at hv
        cases hv
        exact h.flag ha _ hk
    · cases hv

/-- What holds at the places where a tree goes on. -/
def AtLoop (S : Setting) (M : Msg) (L : Limits) (F0 : Facts) (loops : List Held) (i : Nat) (c : Cfg) : Prop :=
  S.inv c.done ∧ ∃ h, loops[i]? = some h ∧ ∀ e, L.Hold M e → Knows S M (h.know F0) e c

theorem Knows.at_loop {L : Limits} {F0 : Facts} {h : Held} (hF : ∀ e, L.Hold M e → F0.Hold M e)
    (hL : L.Hold M e) (known : Knows S M k e c) (fits : P.Fits S Q M log0) (enough : k.enough L P h = true) :
    ∀ e, L.Hold M e → Knows S M (h.know F0) e c := by
  intro e' he'
  unfold Know.enough at enough
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at enough
  obtain ⟨flag, quiet, clean, still, mark⟩ := enough
  have pick : ∀ {a b : Bool} {p : Prop}, (a = false ∨ b = true) → (b = true → p) → a = true → p :=
    fun h1 h2 h3 => h1.elim (fun h => by rw [h] at h3; cases h3) h2
  refine ⟨hF e' he', fun ha v hv => ?_, (fun _ hr => nomatch hr), (fun _ hr => nomatch hr), pick quiet known.quiet,
    pick clean known.clean, pick still known.still, fun hm => ?_⟩
  · have hv : h.flag.map W.lit = some v := hv
    cases hf : h.flag with
    | none => rw [hf] at hv; cases hv
    | some n =>
      rw [hf] at hv flag
      cases hv
      simp only at flag
      cases hk : k.flag with
      | none => rw [hk] at flag; cases flag
      | some v' =>
        rw [hk] at flag
        rw [known.flag ha v' hk]
        rcases Bool.or_eq_true_iff.mp flag with flag | flag
        · rw [W.eq_of_same flag]
          rfl
        · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp flag
          have h1 := W.decide_sound hL known.facts (beq_iff_eq.mp h1)
          rw [Decidable.not_not.mp fun h => nomatch h1.mp h]
          show 0 = BitVec.ofNat 256 n
          rw [Nat.eq_of_beq_eq_true h2]
          rfl
  · rcases mark with h0 | h1 | h2
    · rw [show h.mark = true from hm] at h0; cases h0
    · exact known.mark h1
    · exact fits.mark _ _ _ h2 known

/-- A tree that passes the tests meets the goal. -/
theorem Tree.holds_of_follow {L : Limits} {cut : Know → SFrame → Bool} {K : SFrame → Cfg → Prop}
    (fits : P.Fits S Q M log0) (hL : L.Hold M e)
    (hK : ∀ k s c, cut k s = true → Knows S M k e c → S.inv c.done → K s c) :
    ∀ {t : Tree} {k : Know} {c : Cfg}, t.follow L P cut k = true → Knows S M k e c → S.inv c.done →
      t.holds K Q M log0 e c
  | .stuck _, _, _, h, _, _ => nomatch h
  | .cut s, k, c, h, known, inv => hK k s c h known inv
  | .stop out, k, c, h, known, _ => fits.stop k out e c h known
  | .revert out, k, c, h, known, _ => fits.revert k out e c h known
  | .bad x, k, c, h, known, _ => fits.bad k x e c h known
  | .branch cond yes no, k, c, h, known, sent => by
    unfold Tree.follow at h
    cases hd : cond.decide L k.facts with
    | some b =>
      have hb := W.decide_sound hL known.facts hd
      rw [hd] at h
      cases b with
      | true =>
        exact ⟨fun _ => holds_of_follow fits hL hK h known sent,
          fun hn => absurd ((W.true_iff cond).mpr (hb.mpr rfl)) hn⟩
      | false =>
        exact ⟨fun ht => (nomatch hb.mp ((W.true_iff cond).mp ht)),
          fun _ => holds_of_follow fits hL hK h known sent⟩
    | none =>
      rw [hd] at h
      simp only [Bool.and_eq_true] at h
      exact ⟨fun ht => holds_of_follow fits hL hK h.1
          (known.learn ⟨fun _ => rfl, fun _ => (W.true_iff cond).mp ht⟩) sent,
        fun hn => holds_of_follow fits hL hK h.2
          (known.learn ⟨fun h' => absurd ((W.true_iff cond).mpr h') hn, (fun h' => nomatch h')⟩) sent⟩
  | .read r i next, k, c, h, known, sent => fun hr =>
    holds_of_follow (t := next) fits hL hK h (known.read fits r i hr) sent
  | .sstore slot v next, k, c, h, known, sent => by
    unfold Tree.follow at h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    refine ⟨fits.static h.1, fun live => ?_⟩
    rcases h.2 with h | h
    · rw [fits.only h] at live; cases live
    · obtain ⟨wrote, now⟩ := fits.sstore k slot v e c h.1 known sent
      exact ⟨fun s s' h1 h2 => ⟨wrote s s' h1 h2, now s' h2⟩, holds_of_follow fits hL hK h.2 (known.sstore _ _) sent⟩
  | .tstore slot v next, k, c, h, known, sent => by
    unfold Tree.follow at h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    refine ⟨fits.static h.1, fun live => ?_⟩
    rcases h.2 with h | h
    · rw [fits.only h] at live; cases live
    · obtain ⟨wrote, now⟩ := fits.tstore k slot v e c h.1 known sent
      exact ⟨fun s s' h1 h2 => ⟨wrote s s' h1 h2, now s' h2⟩, holds_of_follow fits hL hK h.2 (known.tstore fits _ _) sent⟩
  | .log ts d next, k, c, h, known, sent => by
    unfold Tree.follow at h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    refine ⟨fits.static h.1, fun live => ?_⟩
    rcases h.2 with h | h
    · rw [fits.only h] at live; cases live
    · exact holds_of_follow fits hL hK h ⟨known.facts, known.flag, known.reads, known.asks, known.quiet, known.clean,
        known.still, known.mark⟩ sent
  | .call kind dest input i j next, k, c, h, known, sent => by
    unfold Tree.follow at h
    simp only [Bool.and_eq_true] at h
    refine ⟨fun oc sends is kept flag reply => ?_, fun _ flag _ => ?_⟩
    · have kept := fun hk => (kept.1 hk).kept
      have now := fits.call k kind dest input e c oc h.1 known sent sends is kept
      exact ⟨now.2, holds_of_follow fits hL hK h.2 (known.called fits ⟨sends, flag, reply⟩ kept) now.1⟩
    · exact holds_of_follow fits hL hK h.2 (known.refused _ flag) sent

/-- The same when `loops` says what holds at each place where the tree goes on. -/
theorem Tree.holds_of_check {L : Limits} {F0 : Facts} {loops : List Held} (fits : P.Fits S Q M log0)
    (hF : ∀ e, L.Hold M e → F0.Hold M e) (hL : L.Hold M e) {t : Tree} {k : Know} {c : Cfg}
    (h : t.check L P loops k = true) (known : Knows S M k e c) (inv : S.inv c.done) :
    t.holds (fun s c => AtLoop S M L F0 loops s.pc c) Q M log0 e c :=
  Tree.holds_of_follow fits hL (fun k s c h known inv => by
    split at h
    · rename_i held hh
      exact ⟨inv, held, hh, known.at_loop hF hL fits h⟩
    · cases h) h known inv

/-- What a path knows at the start of a message with the facts `F0`. -/
abbrev Know.start (F0 : Facts) (flag : Option W) : Know :=
  { facts := F0, flag, quiet := true, clean := true, still := true }

theorem knows_start {entry : TransactionState} {F0 : Facts} {flag : Option W}
    (start : S.start = .of entry M.currentTarget) (hF : F0.Hold M e)
    (hflag : ∀ v, flag = some v → S.start.transient (BitVec.ofNat 256 S.slot) = v.eval M e) :
    Knows S M (.start F0 flag) e (.start M entry) := by
  refine ⟨hF, fun _ v hv => ?_, (fun _ hr => nomatch hr), (fun _ hr => nomatch hr), fun _ => rfl, fun _ => ?_,
    fun _ => ⟨?_, fun _ hr => nomatch hr⟩, (fun hm => nomatch hm)⟩
  · exact (congrFun (congrArg World.transient start) _).symm.trans (hflag v hv)
  · show (World.of entry M.currentTarget).storage = S.start.storage
    rw [start]
  · show (World.of entry M.currentTarget).storage = S.start.storage
    rw [start]

/-- Every run of the message meets the goal, when the tree of the start and those of the loops pass the tests.

`F0` are facts of the message with which the executor starts, such as its selector. -/
theorem good_of_check {p : Par} {entry : TransactionState} {entrySubstate : Substate}
    (code : p.Fits M) (holds : p.Holds M) (all : 2 ^ 138 ≤ p.L.reply) (big : Sym.P ≤ p.B)
    {hs : List Place} {n m : Nat} (dests : Place.dests p hs = true) {F0 : Facts} (hF : ∀ e, p.L.Hold M e → F0.Hold M e)
    {stops : SFrame → Bool} {loops : List Held} (fits : P.Fits S Q M entrySubstate.logs)
    (start : S.start = .of entry M.currentTarget) (inv : S.inv []) (sent : ∀ s, (World.of entry M.currentTarget).Is M.currentTarget s →
      Q.sent [] s) {flag : Option W}
    (hflag : ∀ e v, flag = some v → S.start.transient (BitVec.ofNat 256 S.slot) = v.eval M e)
    (first : ((explore p stops m { facts := F0 }).bind (Place.arrive hs none)).check p.L P loops
      (.start F0 flag) = true)
    (turns : ∀ (i : Nat) (h : Place) (held : Held), hs[i]? = some h → loops[i]? = some held →
      (Place.tree p hs n h).check p.L P loops (held.know F0) = true)
    {calls : List OutCall} {last : Frame} {runChild : MessageRunner Spec.F Nat M.gas}
    (path : Path runChild (firstFrame M entry entrySubstate) calls last) (real : ∀ oc ∈ calls, RealCall p.L oc) :
    Good p M Q calls last := by
  refine good_of_places (n := n) (m := m) (stops := stops) code holds all big dests
    (I := fun i _ c => AtLoop S M p.L F0 loops i c)
    (fun i h hi e c hold _ ⟨inv, held, hh, known⟩ => ?_) hF sent (fun e hold => ?_) path real
  · exact Tree.holds_of_check fits hF hold (turns i h held hi hh) (known e hold) inv
  · exact Tree.holds_of_check fits hF hold first (knows_start start (hF e hold) (hflag e)) inv

end AaveV3EthereumVerify.Proofs.Sym
