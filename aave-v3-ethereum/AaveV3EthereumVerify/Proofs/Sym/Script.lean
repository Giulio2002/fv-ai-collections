import AaveV3EthereumVerify.Proofs.Sym.Refuse
import AaveV3EthereumVerify.Proofs.Sym.Encode
import AaveV3EthereumVerify.Proofs.Sym.Tidy

/-!
# Trees that follow a script (`AaveV3EthereumVerify.Proofs.Sym.Script`)

`Does t c s` says that a run which is at the tree `t`, with the world, the logs and the calls of `c`, does what the
script `s` says from there on. There is one lemma for each kind of node. They serve safety and liveness at once:
`static` says whether the run may stop at a write in a static call.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Spec

/-- The goal that a run does what the script `whole` says. With `static`, it may stop at a write in a static call. -/
def doing (static : Prop) (M : Msg) (state : TransactionState) (substate : Substate) (whole : Script) : Goal where
  stop calls b := ∀ ended, Ends state b ended → (ended.error = none ∨ ended.error = some .revert) ∧
    Follows M state substate ended whole calls
  sent calls _ := ∀ ended, StoppedEarly M state ended → Follows M state substate ended whole calls
  wrote _ _ _ := True
  static := static

/-- After the calls `done`, the script `s` is left of `whole`. -/
def Left (M : Msg) (state : TransactionState) (substate : Substate) (whole : Script) (done : List OutCall)
    (s : Script) : Prop :=
  ∀ ended calls, Follows M state substate ended s calls → Follows M state substate ended whole (done ++ calls)

/-- From the tree `t` on, the run does what `s` says. `K` is what holds at the places where the tree goes on. -/
def Does (K : SFrame → Cfg → Prop) (static : Prop) (M : Msg) (state : TransactionState) (substate : Substate)
    (whole : Script) (e : Env) (t : Tree) (c : Cfg) (s : Script) : Prop :=
  Left M state substate whole c.done s → t.holds K (doing static M state substate whole) M substate.logs e c

variable {K : SFrame → Cfg → Prop} {static : Prop} {M : Msg} {state : TransactionState} {substate : Substate}
  {whole : Script} {e : Env} {c : Cfg} {s : Script}

theorem Left.all : Left M state substate whole [] whole := fun _ _ h => h

/-- With nothing more to send. -/
theorem Left.last {done : List OutCall} (left : Left M state substate whole done s) {ended : Frame}
    (h : Follows M state substate ended s []) : Follows M state substate ended whole done := by
  have := left ended [] h
  rwa [List.append_nil] at this

/-- At any point the run may stop early. -/
theorem Left.sent {done : List OutCall} (left : Left M state substate whole done s) {static : Prop}
    {s' : TransactionState} : (doing static M state substate whole).sent done s' :=
  fun _ early => left.last (.early early)

/-- The same script, written in another way. -/
theorem Does.of_eq {t : Tree} {s' : Script} (h : s = s') (does : Does K static M state substate whole e t c s') :
    Does K static M state substate whole e t c s := h ▸ does

/-! ## Ends -/

theorem Does.finish {out : List Piece} {w : World} {logs : Array Log} {output : ByteArray} (world : c.w = w)
    (logged : c.logs = logs) (same : bytesOf M e out = output) :
    Does K static M state substate whole e (.stop out) c (.finish w logs output) := by
  intro left b _ hb hout is hl ended ends
  rcases ends with ⟨_, rfl⟩ | ⟨x, hx, _⟩
  · exact ⟨.inl hb, left.last (.finish hb (hout.trans same) (world ▸ is) (logged ▸ hl))⟩
  · rw [hb] at hx; cases hx

theorem Does.finishIn {out : List Piece} {post : World → Prop} {logs : Array Log} {output : ByteArray}
    (meets : post c.w) (logged : c.logs = logs) (same : bytesOf M e out = output) :
    Does K static M state substate whole e (.stop out) c (.finishIn post logs output) := by
  intro left b _ hb hout is hl ended ends
  rcases ends with ⟨_, rfl⟩ | ⟨x, hx, _⟩
  · exact ⟨.inl hb, left.last (.finishIn hb (hout.trans same) meets is (logged ▸ hl))⟩
  · rw [hb] at hx; cases hx

theorem reverted_out {stopped ended : Frame} (h : stopped.error = some .revert) (ends : Ends state stopped ended) :
    Reverted state ended ∧ ended.output = stopped.output := by
  refine ⟨reverted_of_ends h ends, ?_⟩
  rcases ends with ⟨h', -⟩ | ⟨_, _, _, h', _⟩
  · rw [h] at h'; cases h'
  · exact h'

theorem Does.revert {out : List Piece} {data : Option ByteArray} (same : ∀ d, data = some d → bytesOf M e out = d) :
    Does K static M state substate whole e (.revert out) c (.revert data) := by
  intro left b _ hb hout ended ends
  obtain ⟨r, ho⟩ := reverted_out hb ends
  exact ⟨.inr r.error, left.last (.revert r fun d hd => ho.trans (hout.trans (same d hd)))⟩

/-- A revert for which the script names the data. -/
theorem Does.reverts {out : List Piece} {data : ByteArray} (same : bytesOf M e out = data) :
    Does K static M state substate whole e (.revert out) c (.revert (some data)) :=
  .revert fun _ h => by cases h; exact same

/-- A revert with any data. -/
theorem Does.refuses {out : List Piece} : Does K static M state substate whole e (.revert out) c (.revert none) :=
  .revert fun _ h => nomatch h

/-- A revert before a call to an account without code. -/
theorem Does.noCode {out : List Piece} {kind : CallKind} {dest : Address} {input : ByteArray} {rule : CodeRule}
    {w : World} {next : Reply → Script} (checks : rule ≠ .ignored) (empty : ¬HasCode w.base dest) :
    Does K static M state substate whole e (.revert out) c (.call kind dest input rule w next) := by
  intro left b _ hb _ ended ends
  obtain ⟨r, _⟩ := reverted_out hb ends
  exact ⟨.inr r.error, left.last (.noCode checks empty r)⟩

/-- One of two ways that the script leaves open. -/
theorem Does.one {t : Tree} {one other : Script} (h : Does K static M state substate whole e t c one) :
    Does K static M state substate whole e t c (.either one other) :=
  fun left => h fun ended calls follows => left ended calls (.one follows)

theorem Does.other {t : Tree} {one other : Script} (h : Does K static M state substate whole e t c other) :
    Does K static M state substate whole e t c (.either one other) :=
  fun left => h fun ended calls follows => left ended calls (.other follows)

/-! ## Steps -/

theorem Does.branch {cond : W} {yes no : Tree} (h : cond.eval M e ≠ 0 → Does K static M state substate whole e yes c s)
    (h' : cond.eval M e = 0 → Does K static M state substate whole e no c s) :
    Does K static M state substate whole e (.branch cond yes no) c s :=
  fun left => ⟨fun t => h ((W.true_iff cond).mp t) left,
    fun n => h' (Classical.not_not.mp fun h => n ((W.true_iff cond).mpr h)) left⟩

theorem Does.yes {cond : W} {yes no : Tree} (h : cond.eval M e ≠ 0)
    (go : Does K static M state substate whole e yes c s) :
    Does K static M state substate whole e (.branch cond yes no) c s := .branch (fun _ => go) fun h' => absurd h' h

theorem Does.no {cond : W} {yes no : Tree} (h : cond.eval M e = 0)
    (go : Does K static M state substate whole e no c s) :
    Does K static M state substate whole e (.branch cond yes no) c s := .branch (fun h' => absurd h h') fun _ => go

theorem Does.read {r : Read} {i : Nat} {next : Tree}
    (go : e.w i = r.value M e c.w → Does K static M state substate whole e next c s) :
    Does K static M state substate whole e (.read r i next) c s := fun left hr => go hr left

theorem Does.tstore {k v : W} {next : Tree} (may : M.isStatic = true → static)
    (go : Does K static M state substate whole e next { c with w := c.w.tstore (k.eval M e) (v.eval M e) } s) :
    Does K static M state substate whole e (.tstore k v next) c s :=
  fun left => ⟨may, fun _ => ⟨fun _ _ _ _ => ⟨trivial, left.sent⟩, go left⟩⟩

theorem Does.sstore {k v : W} {next : Tree} (may : M.isStatic = true → static)
    (go : Does K static M state substate whole e next { c with w := c.w.store (k.eval M e) (v.eval M e) } s) :
    Does K static M state substate whole e (.sstore k v next) c s :=
  fun left => ⟨may, fun _ => ⟨fun _ _ _ _ => ⟨trivial, left.sent⟩, go left⟩⟩

theorem Does.log {topics : List W} {data : List Piece} {next : Tree} (may : M.isStatic = true → static)
    (go : Does K static M state substate whole e next { c with logs := c.logs.push (logOf M e topics data) } s) :
    Does K static M state substate whole e (.log topics data next) c s :=
  fun left => ⟨may, fun _ => go left⟩

/-! ## Calls -/

/-- The code of an account is the same in a state that the world describes. -/
theorem hasCode_of_is {w : World} {a x : Address} {s' : TransactionState} (is : w.Is a s') (h : HasCode w.base x) :
    HasCode s' x := by
  have same : s'.getAccountCode x = w.base.getAccountCode x := by
    unfold TransactionState.getAccountCode TransactionState.getAccount
    rw [is.accounts, is.codes]
  unfold HasCode at h ⊢
  rw [same]
  exact h

/-- The account has some code, of any size. -/
def HasSomeCode (s : TransactionState) (x : Address) : Prop :=
  match s.getAccountCode x with
  | .ok code => code.size ≠ 0
  | .error _ => False

/-- A code whose size is not zero as a word is not empty. -/
theorem someCode_of {s : TransactionState} {x : Address} (h : HasCode s x) : HasSomeCode s x := by
  unfold HasSomeCode
  unfold HasCode at h
  split at h
  · rename_i code hc
    rw [hc]
    intro h0
    rw [h0] at h
    exact h rfl
  · exact h.elim

/-- The premise `coded` of `Follows.call`. -/
theorem HasSomeCode.coded {s : TransactionState} {x : Address} (h : HasSomeCode s x) :
    s.getAccountCode x ≠ .ok .empty := by
  intro hc
  unfold HasSomeCode at h
  rw [hc] at h
  exact h rfl

/-- The call that the script asks for, when it is no static one. -/
theorem Does.call {kind : CallKind} {d : W} {input : List Piece} {i k : Nat} {next : Tree} {dest : Address}
    {bytes : ByteArray} {rule : CodeRule} {w : World} {rest : Reply → Script} (moves : kind ≠ .staticcall)
    (world : c.w = w) (hd : toAddressMasked (d.eval M e) = dest) (hi : bytesOf M e input = bytes)
    (coded : rule = .required → HasCode w.base dest)
    (go : ∀ (r : Reply) (done : List OutCall), e.w i = (if r.ok then 1 else 0) → e.b k = r.output →
      Does K static M state substate whole e next ⟨r.world, c.logs ++ r.logs, done⟩ (rest r)) :
    Does K static M state substate whole e (.call kind d input i k next) c (.call kind dest bytes rule w rest) := by
  subst world hd hi
  intro left
  refine ⟨fun oc sends is _ flag reply => ?_, fun deep flag reply => ?_⟩
  · have left' : Left M state substate whole (c.done ++ [oc]) (rest (oc.reply M.currentTarget)) :=
      fun ended calls h => by
        have := left ended (oc :: calls) (.call sends is (fun hr => (someCode_of (hasCode_of_is is (coded hr))).coded) h)
        rwa [List.append_cons] at this
    refine ⟨fun _ _ => left'.sent, ?_⟩
    have same : c.called kind oc M.currentTarget =
        ⟨(oc.reply M.currentTarget).world, c.logs ++ (oc.reply M.currentTarget).logs, c.done ++ [oc]⟩ := by
      cases kind <;> first | rfl | exact absurd rfl moves
    rw [same]
    exact go _ _ flag reply left'
  · have left' : Left M state substate whole c.done (rest (.refused c.w)) :=
      fun ended calls h => left ended calls (.refused deep h)
    have := go (.refused c.w) c.done (flag.trans (ite_eq_right (fun h => nomatch h)).symm) reply left'
    have same : (⟨(Reply.refused c.w).world, c.logs ++ (Reply.refused c.w).logs, c.done⟩ : Cfg) = c := by
      show (⟨c.w, c.logs ++ #[], c.done⟩ : Cfg) = c
      rw [Array.append_empty]
    rwa [same] at this

/-- The question that the script asks for. It changes nothing. -/
theorem Does.ask {d : W} {input : List Piece} {i k : Nat} {next : Tree} {dest : Address} {bytes : ByteArray}
    {rule : CodeRule} {w : World} {rest : Reply → Script} (world : c.w = w)
    (hd : toAddressMasked (d.eval M e) = dest) (hi : bytesOf M e input = bytes)
    (coded : rule = .required → HasCode w.base dest)
    (go : ∀ (r : Reply) (done : List OutCall), e.w i = (if r.ok then 1 else 0) → e.b k = r.output →
      Does K static M state substate whole e next ⟨c.w, c.logs, done⟩ (rest r)) :
    Does K static M state substate whole e (.call .staticcall d input i k next) c
      (.call .staticcall dest bytes rule w rest) := by
  subst world hd hi
  intro left
  refine ⟨fun oc sends is _ flag reply => ?_, fun deep flag reply => ?_⟩
  · have left' : Left M state substate whole (c.done ++ [oc]) (rest (oc.reply M.currentTarget)) :=
      fun ended calls h => by
        have := left ended (oc :: calls) (.call sends is (fun hr => (someCode_of (hasCode_of_is is (coded hr))).coded) h)
        rwa [List.append_cons] at this
    exact ⟨fun _ _ => left'.sent, go _ _ flag reply left'⟩
  · exact go (.refused c.w) c.done (flag.trans (ite_eq_right (fun h => nomatch h)).symm) reply
      fun ended calls h => left ended calls (.refused deep h)

/-! ## From trees to the statements -/

/-- Before the first call the goal holds: the run may stop early. -/
theorem doing_start {entry : TransactionState} : (doing static M state substate whole).At M (.start M entry) :=
  fun _ _ _ early => .early early

/-- A run whose goal is `doing` has done what the script says. -/
theorem follows_of_good {p : Par} {calls : List OutCall} {stopped ended : Frame}
    (sent : (doing static M state substate whole).sent calls stopped.state) (ends : Ends state stopped ended)
    (stop : Early p M (doing static M state substate whole) calls stopped ∨
      (doing static M state substate whole).stop calls stopped) : Follows M state substate ended whole calls :=
  stop.elim (fun early => sent ended (StoppedEarly.of_early early ends)) fun stop => (stop ended ends).2

/-- With enough gas the code gets to the end of the script, if what the executor finds for the facts of the message
does. -/
theorem lively_of_facts {α : Type} {p : Par} {code : ByteArray} {covers : α → Msg → World → Prop}
    {script : α → Msg → World → Script} (n : Nat) (is : p.pr.Is code) (limits : p.L = { calldata := 2 ^ 16, reply := 2 ^ 16 })
    (gas : p.slack + p.lax + p.A + 64 * p.B + 2 ^ 22 + 64 ≤ 14500000)
    (h : ∀ (request : α) (M : Msg) (state entry : TransactionState) (substate entrySubstate : Substate),
      CallOf code M → Entered F M state substate entry entrySubstate → covers request M (.of entry M.currentTarget) →
      ∃ F0 : Facts, (∀ e, p.L.Hold M e → F0.Hold M e) ∧ ∀ e, p.L.Hold M e →
        (explore p (fun _ => false) n { facts := F0 }).holds (fun _ _ => False)
          (doing False M state substate (script request M (.of entry M.currentTarget))) M entrySubstate.logs e
          (.start M entry)) : Lively 14500000 Modest code covers script := by
  intro request M state entry substate entrySubstate ended call enough small entered hc completed
  have holds : p.Holds M := by
    constructor <;> rw [limits]
    · exact small
    · decide
    · decide
  obtain ⟨calls, stopped, runs, path, halted, rolled⟩ := stopped_of_completed call.noPrecompile entered completed
  refine ⟨calls, runs, fun modest => ?_⟩
  obtain ⟨F0, hF, tree⟩ := h request M state entry substate entrySubstate call entered hc
  have good := good_of_facts ⟨by rw [call.code]; exact is, call.gas⟩ holds n hF doing_start tree path
    (Runs.real_of runs (by rw [limits]; exact modest.replies) (by rw [limits]))
  rcases good.stop halted with early | stop
  · exact absurd early (not_early modest (by omega) fun _ h => h)
  · exact stop ended (ends_of_completed completed rolled)

end AaveV3EthereumVerify.Proofs.Sym
