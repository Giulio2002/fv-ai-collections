import AaveV3EthereumVerify.Proofs.Sym.Mem

/-!
# Symbolic frames (`AaveV3EthereumVerify.Proofs.Sym.Frame`)

`SFrame` describes a frame by words with variables. `Sat` says that a real frame is as an `SFrame` describes it.

`Covers Q done evm` is what the executor proves: whatever the run does from the frame `evm`, which has sent the
calls `done`, it meets the goal `Q`. A goal has a part for the end of the run, a part for the calls sent so far,
which must hold at every moment, and a part for every write to storage.

`Tree` is what the executor finds: the branches, the reads, the writes, the calls and the ends of all runs.
`Tree.holds` says what a tree asks for, so that every run meets the goal.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Spec

/-! ## Worlds -/

theorem _root_.AaveV3EthereumVerify.Spec.World.Is.of_readsAs {w : World} {a : Address}
    {s s' : TransactionState} (h : w.Is a s) (hs : s'.ReadsAs s) : w.Is a s' where
  storage k := ((hs.1 a List.not_mem_nil).2.1 _).trans (h.storage k)
  transient k := ((hs.1 a List.not_mem_nil).2.2 _).trans (h.transient k)
  otherStorage o k ho := ((hs.1 o List.not_mem_nil).2.1 _).trans (h.otherStorage o k ho)
  otherTransient o k ho := ((hs.1 o List.not_mem_nil).2.2 _).trans (h.otherTransient o k ho)
  accounts o := (hs.1 o List.not_mem_nil).1.trans (h.accounts o)
  codes x := (hs.2 x).trans (h.codes x)

/-- Two states that one world describes read alike. -/
theorem _root_.AaveV3EthereumVerify.Spec.World.Is.both {w : World} {a : Address} {s s' : TransactionState}
    (h : w.Is a s) (h' : w.Is a s') : (World.of s a).Is a s' where
  storage k := (h'.storage k).trans (h.storage k).symm
  transient k := (h'.transient k).trans (h.transient k).symm
  otherStorage o k ho := (h'.otherStorage o k ho).trans (h.otherStorage o k ho).symm
  otherTransient o k ho := (h'.otherTransient o k ho).trans (h.otherTransient o k ho).symm
  accounts o := (h'.accounts o).trans (h.accounts o).symm
  codes x := (h'.codes x).trans (h.codes x).symm

theorem _root_.AaveV3EthereumVerify.Spec.World.Is.store {w : World} {a : Address}
    {s s' : TransactionState} {k v : U256} (h : w.Is a s)
    (hs : s.setStorage a (EthLib.Base.U256.toBeBytes k) v = .ok s') : (w.store k v).Is a s' where
  storage k' := by
    show s'.getStorage a _ = if k' = k then v else w.storage k'
    by_cases hk : k' = k
    · subst hk
      rw [ite_eq_left rfl]
      exact TransactionState.getStorage_setStorage_self hs
    · rw [ite_eq_right hk, TransactionState.getStorage_setStorage_of_ne hs
        (.inr fun h => hk (EthLib.Base.U256.toBeBytes_inj h))]
      exact h.storage k'
  transient k' := (TransactionState.getTransientStorage_setStorage hs _ _).trans (h.transient k')
  otherStorage o k' ho :=
    (TransactionState.getStorage_setStorage_of_ne hs (.inl ho)).trans (h.otherStorage o k' ho)
  otherTransient o k' ho :=
    (TransactionState.getTransientStorage_setStorage hs _ _).trans (h.otherTransient o k' ho)
  accounts o := (TransactionState.getAccountOptional_setStorage hs).trans (h.accounts o)
  codes x := (TransactionState.getCode_setStorage hs x).trans (h.codes x)

theorem _root_.AaveV3EthereumVerify.Spec.World.Is.tstore {w : World} {a : Address}
    {s : TransactionState} {k v : U256} (h : w.Is a s) :
    (w.tstore k v).Is a (s.setTransientStorage a (EthLib.Base.U256.toBeBytes k) v) where
  storage k' := h.storage k'
  transient k' := by
    show TransactionState.getTransientStorage _ a _ = if k' = k then v else w.transient k'
    by_cases hk : k' = k
    · subst hk
      rw [ite_eq_left rfl]
      exact TransactionState.getTransientStorage_setTransientStorage_self ..
    · rw [ite_eq_right hk, TransactionState.getTransientStorage_setTransientStorage_of_ne _ _
        (.inr fun h => hk (EthLib.Base.U256.toBeBytes_inj h))]
      exact h.transient k'
  otherStorage o k' ho := h.otherStorage o k' ho
  otherTransient o k' ho :=
    (TransactionState.getTransientStorage_setTransientStorage_of_ne _ _ (.inl ho)).trans
      (h.otherTransient o k' ho)
  accounts o := h.accounts o
  codes x := h.codes x

/-- What a static call leaves as it is, for the code of `a`. -/
structure _root_.AaveV3EthereumVerify.Spec.World.Kept (a : Address) (w : World) (s : TransactionState) : Prop where
  storage : (World.of s a).storage = w.storage
  transient : (World.of s a).transient = w.transient

theorem _root_.AaveV3EthereumVerify.Spec.World.Is.kept {w : World} {a : Address} {s : TransactionState}
    (h : w.Is a s) : w.Kept a s := ⟨funext h.storage, funext h.transient⟩

/-! ## What a run may use -/

/-- The code, and the limits of the runs that the executor looks at. -/
structure Par where
  pr : Prog
  L : Limits
  /-- The code itself takes at most this much gas up to its last call, with the price of that call. -/
  A : Nat
  /-- After its last call, or in a run without a call, it needs less than this much. -/
  B : Nat
  /-- Take unknown words and bytes where the executor cannot tell what it reads from memory. -/
  loose : Bool := false
  /-- The code used at most this much gas before the executor started, memory and calls apart. The executor does not look at
  it. -/
  slack : Nat := 0
  /-- As much more may be missing where only the last call counts. -/
  lax : Nat := 0

/-- The gas that these calls used. -/
def uses (calls : List OutCall) : Nat := (calls.map fun c => c.message.gas - c.ended.gas).sum

theorem uses_append (calls : List OutCall) (oc : OutCall) :
    uses (calls ++ [oc]) = uses calls + (oc.message.gas - oc.ended.gas) := by
  simp [uses]

/-- The message had too little gas for the code and these calls. -/
structure GasShort (p : Par) (M : Msg) (calls : List OutCall) : Prop where
  all : M.gas < p.slack + p.A + p.B + uses calls
  last : calls ≠ [] → M.gas ≤ p.slack + p.lax + p.A + uses calls.dropLast + 64 * p.B + 63

/-! ## Goals -/

/-- What every run must meet. -/
structure Goal where
  /-- The run ends with this frame, after these calls, and did not stop early. -/
  stop : List OutCall → Frame → Prop
  /-- What holds at every moment: the run has sent these calls so far, and this is the state. -/
  sent : List OutCall → TransactionState → Prop
  /-- After these calls, a step of the code itself changes the first state to the second one. -/
  wrote : List OutCall → TransactionState → TransactionState → Prop
  /-- In a static call, the run may stop at a write. -/
  static : Prop := True

/-- The run stopped before its end: for lack of gas, or at a write in a static call. -/
def Early (p : Par) (M : Msg) (Q : Goal) (calls : List OutCall) (evm : Frame) : Prop :=
  (evm.error = some .outOfGas ∧ GasShort p M calls) ∨
    (evm.error = some .writeInStaticContext ∧ M.isStatic = true ∧ Q.static)

/-- What a goal asks of one moment of a run. -/
structure Good (p : Par) (M : Msg) (Q : Goal) (calls : List OutCall) (evm : Frame) : Prop where
  sent : Q.sent calls evm.state
  stop : evm.running = false → Early p M Q calls evm ∨ Q.stop calls evm
  wrote : evm.running = true → ∀ after, step F evm = .ok (.next after) →
    after.state.ReadsAs evm.state ∨ Q.wrote calls evm.state after.state

/-- What holds of each call of a real run, whatever the callee does. -/
structure Natural (oc : OutCall) : Prop where
  /-- Without code, without value and to an address that is no precompile, a call does nothing: it succeeds, returns
  nothing and leaves the state. -/
  bare : oc.message.code = .empty → oc.message.target.isSome = true → precompileAddress F oc.message = none →
    ¬(oc.message.shouldTransferValue = true ∧ oc.message.value ≠ 0) →
    oc.ended.error = none ∧ oc.ended.output = .empty ∧ oc.ended.state.ReadsAs oc.caller.state
  /-- A call that fails changes nothing. -/
  undone : oc.message.target.isSome = true → oc.ended.error.isSome = true → oc.ended.state.ReadsAs oc.caller.state
  /-- An account that has code before a call has some after it. -/
  coded : oc.message.target.isSome = true → ∀ a, HasCode oc.caller.state a → HasCode oc.ended.state a

/-- What the executor may use of a call of a real run: the reply keeps to the limit, a STATICCALL changes
nothing and logs nothing, and what `Natural` says. -/
structure RealCall (L : Limits) (oc : OutCall) : Prop where
  small : oc.ended.output.size ≤ L.reply
  short : ∀ n ∈ L.callee, oc.ended.output.size ≤ n
  static : ∀ frame dest input, oc.Sends frame .staticcall dest input → oc.ended.state.ReadsAs oc.caller.state ∧
    (oc.ended.error.isNone = true → oc.ended.substate.logs = #[])
  natural : Natural oc

/-- Every run from `evm`, which has sent the calls `done`, meets the goal at every moment.

This is about the runs whose calls are as real ones, whoever runs them. That all calls of the interpreter are is a fact
of its own. -/
def Covers (p : Par) (M : Msg) (bound : Nat) (Q : Goal) (done : List OutCall) (evm : Frame) : Prop :=
  ∀ (runChild : MessageRunner F Nat bound) calls last, Path runChild evm calls last →
    (∀ oc ∈ calls, RealCall p.L oc) → Good p M Q (done ++ calls) last

variable {p : Par} {M : Msg} {bound : Nat} {Q : Goal} {done : List OutCall} {evm after : Frame}

theorem Covers.stopped (stopped : evm.running = false) (sent : Q.sent done evm.state)
    (stop : Early p M Q done evm ∨ Q.stop done evm) : Covers p M bound Q done evm := by
  intro runChild calls last path small
  have key : ∀ {b}, evm.running = b → b = false := fun h => h ▸ stopped
  cases path with
  | here => rw [List.append_nil]; exact ⟨sent, fun _ => stop, fun h => nomatch key h⟩
  | own first _ => cases first with
    | next h => exact nomatch key h
    | halt h => exact nomatch key h
  | call h => exact nomatch key h
  | callHalt h => exact nomatch key h

theorem Covers.next (running : evm.running = true) (hstep : step F evm = .ok (.next after))
    (wrote : after.state.ReadsAs evm.state ∨ Q.wrote done evm.state after.state) (sent : Q.sent done evm.state)
    (h : Covers p M bound Q done after) : Covers p M bound Q done evm := by
  intro runChild calls last path small
  cases path with
  | here =>
    rw [List.append_nil]
    refine ⟨sent, fun h => (nomatch running.symm.trans h), fun _ a ha => ?_⟩
    rw [hstep] at ha
    cases ha
    exact wrote
  | own first tail => cases first with
    | next _ h' => rw [hstep] at h'; cases h'; exact h _ _ _ tail small
    | halt _ h' => rw [hstep] at h'; cases h'
  | call _ h' => rw [hstep] at h'; cases h'
  | callHalt _ h' => rw [hstep] at h'; cases h'

theorem Covers.abort {x : EvmError} (running : evm.running = true) (hstep : step F evm = .error x)
    (aborts : x.aborts = true) (sent : Q.sent done evm.state) : Covers p M bound Q done evm := by
  intro runChild calls last path small
  cases path with
  | here =>
    rw [List.append_nil]
    refine ⟨sent, fun h => (nomatch running.symm.trans h), fun _ a ha => ?_⟩
    rw [hstep] at ha
    cases ha
  | own first tail => cases first with
    | next _ h' => rw [hstep] at h'; cases h'
    | halt _ h' keep => rw [hstep] at h'; cases h'; rw [aborts] at keep; cases keep
  | call _ h' => rw [hstep] at h'; cases h'
  | callHalt _ h' => rw [hstep] at h'; cases h'

theorem Covers.halt {x : EvmError} (running : evm.running = true) (hstep : step F evm = .error x)
    (sent : Q.sent done evm.state) (stop : Early p M Q done (exceptionalHalt evm x) ∨
      Q.stop done (exceptionalHalt evm x)) : Covers p M bound Q done evm := by
  intro runChild calls last path small
  cases path with
  | here =>
    rw [List.append_nil]
    refine ⟨sent, fun h => (nomatch running.symm.trans h), fun _ a ha => ?_⟩
    rw [hstep] at ha
    cases ha
  | own first tail => cases first with
    | next _ h' => rw [hstep] at h'; cases h'
    | halt _ h' _ =>
      rw [hstep] at h'; cases h'
      exact Covers.stopped (evm := exceptionalHalt evm x) rfl sent stop _ _ _ tail small
  | call _ h' => rw [hstep] at h'; cases h'
  | callHalt _ h' => rw [hstep] at h'; cases h'

/-- A step that sends a call. The frame goes on for each child that the interpreter gives. -/
theorem Covers.child {caller : Frame} {message : Msg} {resume : Frame → Except EvmError Frame}
    (running : evm.running = true) (hstep : step F evm = .ok (.child caller message resume))
    (sent : Q.sent done evm.state)
    (h : ∀ child : Frame, child.gas ≤ message.gas → RealCall p.L ⟨caller, message, child⟩ →
      ∃ after, resume child = .ok after ∧ Covers p M bound Q (done ++ [⟨caller, message, child⟩]) after) :
    Covers p M bound Q done evm := by
  intro runChild calls last path small
  cases path with
  | here =>
    rw [List.append_nil]
    refine ⟨sent, fun h => (nomatch running.symm.trans h), fun _ a ha => ?_⟩
    rw [hstep] at ha
    cases ha
  | own first tail => cases first with
    | next _ h' => rw [hstep] at h'; cases h'
    | halt _ h' _ => rw [hstep] at h'; cases h'
  | @call _ _ _ _ _ _ child _ _ h' _ _ resumed tail =>
    rw [hstep] at h'
    cases h'
    obtain ⟨after, h1, h2⟩ := h child.1 child.2 (small _ List.mem_cons_self)
    rw [h1] at resumed
    cases resumed
    have := h2 _ _ _ tail fun oc hoc => small oc (List.mem_cons_of_mem _ hoc)
    rwa [List.append_assoc] at this
  | @callHalt _ _ _ _ child _ _ h' _ _ failed _ =>
    rw [hstep] at h'
    cases h'
    obtain ⟨after, h1, -⟩ := h child.1 child.2 (small _ (List.mem_singleton.mpr rfl))
    rw [h1] at failed
    cases failed

/-! ## Symbolic frames -/

/-- A frame, with words that have variables. -/
structure SFrame where
  pc : Nat := 0
  stack : List W := []
  mem : Mem := []
  /-- The variables below this number are known. -/
  nw : Nat := 0
  /-- The return data below this number is known. -/
  nb : Nat := 0
  /-- The number of the last return data, once there is any. -/
  ret : Option Nat := none
  facts : Facts := []
  /-- The words that `GAS` pushed. -/
  gasVars : List Nat := []
  /-- The code took at most this much gas up to its last call. -/
  before : Nat := 0
  /-- And this much since then, without the memory. -/
  since : Nat := 0
  /-- Memory has at most this size. -/
  top : Nat := 0
  /-- Only at the head of a loop: what some ranges of memory hold. -/
  out : List (List Piece) := []

/-- The part of a frame that no word describes: the world, the new logs and the calls. -/
structure Cfg where
  w : World
  logs : Array Log
  done : List OutCall

/-- The world after the call `oc`: a static call leaves the one before it. -/
def worldAfter (kind : CallKind) (w : World) (oc : OutCall) (a : Address) : World :=
  match kind with
  | .staticcall => w
  | _ => .of oc.ended.state a

/-- The logs after the call `oc`. -/
def logsAfter (kind : CallKind) (logs : Array Log) (oc : OutCall) : Array Log :=
  match kind with
  | .staticcall => logs
  | _ => logs ++ (if oc.ended.error.isNone then oc.ended.substate.logs else #[])

/-- After the call `oc`. -/
abbrev Cfg.called (c : Cfg) (kind : CallKind) (oc : OutCall) (a : Address) : Cfg :=
  ⟨worldAfter kind c.w oc a, logsAfter kind c.logs oc, c.done ++ [oc]⟩

/-- `e` agrees with `e₀` on all that is known at `s`, and keeps to the limits. -/
structure Agree (L : Limits) (M : Msg) (s : SFrame) (e₀ e : Env) : Prop where
  w : ∀ i < s.nw, e.w i = e₀.w i
  b : ∀ k < s.nb, e.b k = e₀.b k
  hold : L.Hold M e

/-- What a symbolic frame says about a real one, whatever the variables are. -/
structure Fix (p : Par) (M : Msg) (log0 : Array Log) (s : SFrame) (c : Cfg) (evm : Frame) : Prop where
  running : evm.running = true
  error : evm.error = none
  output : evm.output = .empty
  message : evm.message = M
  code : evm.code = M.code
  jumps : evm.validJumpDestinations = validJumpDestinations M.code
  pc : evm.pc = s.pc
  world : c.w.Is M.currentTarget evm.state
  logs : evm.substate.logs = log0 ++ c.logs
  fits : evm.gas + memoryGasCost evm.memory.size ≤ M.gas
  spent : M.gas ≤ evm.gas + memoryGasCost evm.memory.size + p.slack + s.before + s.since + uses c.done
  spentLast : c.done ≠ [] → M.gas ≤ p.slack + p.lax + s.before + uses c.done.dropLast +
    64 * (evm.gas + memoryGasCost evm.memory.size + s.since) + 63
  top : evm.memory.size ≤ s.top
  /-- At the limit of the depth no call is sent. -/
  depth : c.done ≠ [] → M.depth < STACK_DEPTH_LIMIT

/-- What a symbolic frame says about the words and bytes of a real one. -/
structure Val (M : Msg) (s : SFrame) (e : Env) (evm : Frame) : Prop where
  stack : evm.stack.val = s.stack.map (W.eval M e)
  mem : Mem.Is M e s.mem evm.memory
  ret : evm.returnData = match s.ret with
    | none => .empty
    | some k => e.b k
  facts : Facts.Hold M e s.facts
  gasVars : ∀ i ∈ s.gasVars, evm.gas ≤ (e.w i).toNat

/-- The real frame `evm` is as `s` describes it, with the values of `e₀` for the variables. -/
structure Sat (p : Par) (M : Msg) (log0 : Array Log) (s : SFrame) (e₀ : Env) (c : Cfg) (evm : Frame) :
    Prop where
  fix : Fix p M log0 s c evm
  hold : p.L.Hold M e₀
  val : ∀ e, Agree p.L M s e₀ e → Val M s e evm

/-- The goal allows this moment of the run. -/
def Goal.At (Q : Goal) (M : Msg) (c : Cfg) : Prop := ∀ s, c.w.Is M.currentTarget s → Q.sent c.done s

theorem Agree.refl {L : Limits} {s : SFrame} {e₀ : Env} (h : L.Hold M e₀) : Agree L M s e₀ e₀ :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, h⟩

/-! ## Gas -/

/-- What a step costs, against what the symbolic frame books for it. -/
structure Bill (p : Par) (s s' : SFrame) (size size' price : Nat) : Prop where
  /-- The growth of memory is paid. -/
  paid : memoryGasCost size' ≤ price + memoryGasCost size
  /-- The rest of the price is booked. -/
  booked : price + memoryGasCost size + s.since ≤ memoryGasCost size' + s'.since
  before : s'.before = s.before
  capA : s.before ≤ p.A
  capB : s'.since + memoryGasCost s'.top ≤ p.B
  top : size' ≤ s'.top

variable {log0 : Array Log} {s s' : SFrame} {e e₀ e₁ : Env} {c : Cfg}

theorem Fix.short {price size' : Nat} (h : Fix p M log0 s c evm)
    (bill : Bill p s s' evm.memory.size size' price) (less : evm.gas < price) :
    GasShort p M c.done := by
  have h1 := h.spent
  have h2 := h.spentLast
  have h3 := bill.booked
  have h4 := bill.capA
  have h5 := bill.capB
  have h6 := memoryGasCost_mono bill.top
  refine ⟨by omega, fun hne => ?_⟩
  have h2 := h2 hne
  omega

/-- The fields that an ordinary step keeps. -/
structure Same (evm after : Frame) : Prop where
  running : after.running = evm.running
  error : after.error = evm.error
  output : after.output = evm.output
  message : after.message = evm.message
  code : after.code = evm.code
  jumps : after.validJumpDestinations = evm.validJumpDestinations

theorem Fix.next {price size' : Nat} {c' : Cfg} (h : Fix p M log0 s c evm)
    (bill : Bill p s s' evm.memory.size size' price) (enough : price ≤ evm.gas)
    (same : Same evm after) (gas : after.gas = evm.gas - price) (size : after.memory.size = size')
    (pc : after.pc = s'.pc) (world : c'.w.Is M.currentTarget after.state)
    (logs : after.substate.logs = log0 ++ c'.logs) (calls : c'.done = c.done) :
    Fix p M log0 s' c' after := by
  have h1 := h.spent
  have h2 := h.spentLast
  have h3 := bill.booked
  have h4 := bill.paid
  have h5 := h.fits
  have h6 := bill.before
  refine ⟨same.running.trans h.running, same.error.trans h.error, same.output.trans h.output,
    same.message.trans h.message, same.code.trans h.code, same.jumps.trans h.jumps, pc, world, logs,
    ?_, ?_, fun hne => ?_, ?_, calls ▸ h.depth⟩
  · rw [gas, size]; omega
  · rw [gas, size, calls]; omega
  · rw [calls] at hne ⊢
    have h2 := h2 hne
    rw [gas, size]
    omega
  · rw [size]; exact bill.top

/-! ## Outcomes -/

/-- What an opcode reads from the state. -/
inductive Read where
  | sload (k : W)
  | tload (k : W)
  | codesize (a : W)
  | codehash (a : W)
  deriving Repr

/-- The word that EXTCODESIZE pushes. -/
def codeSizeWord (state : TransactionState) (a : Address) : U256 :=
  match state.getAccountCode a with
  | .ok code => BitVec.ofNat 256 code.size
  | .error _ => 0

def Read.value (M : Msg) (e : Env) (w : World) : Read → U256
  | .sload k => w.storage (k.eval M e)
  | .tload k => w.transient (k.eval M e)
  | .codesize a => codeSizeWord w.base (toAddressMasked (a.eval M e))
  | .codehash a => codeHashWord (w.base.getAccount (toAddressMasked (a.eval M e)))

/-- All that the code can do from one point on. -/
inductive Tree where
  /-- The executor gave up here. -/
  | stuck (pc : Nat)
  /-- The executor stopped here on purpose. -/
  | cut (s : SFrame)
  | stop (out : List Piece)
  | revert (out : List Piece)
  /-- The frame halts with this error. -/
  | bad (x : EvmError)
  | branch (cond : W) (yes no : Tree)
  /-- Variable `i` is the word that the code reads. -/
  | read (r : Read) (i : Nat) (next : Tree)
  | sstore (k v : W) (next : Tree)
  | tstore (k v : W) (next : Tree)
  | log (topics : List W) (data : List Piece) (next : Tree)
  /-- A call without value, with all the gas. Variable `i` is its flag, and return data `k` its reply. -/
  | call (kind : CallKind) (dest : W) (input : List Piece) (i k : Nat) (next : Tree)

/-- The log that LOG writes. -/
def logOf (M : Msg) (e : Env) (topics : List W) (data : List Piece) : Log where
  address := M.currentTarget
  topics := topics.map fun t => EthLib.Base.U256.toBeBytes (t.eval M e)
  data := bytesOf M e data

/-- What is left to show, for every run that the tree describes to meet the goal.

`K` says it for the places where the executor stopped on purpose. -/
def Tree.holds (K : SFrame → Cfg → Prop) (Q : Goal) (M : Msg) (log0 : Array Log) (e : Env) :
    Tree → Cfg → Prop
  | .stuck _, _ => False
  | .cut s, c => K s c
  | .stop out, c => ∀ b : Frame, b.running = false → b.error = none → b.output = bytesOf M e out →
      c.w.Is M.currentTarget b.state → b.substate.logs = log0 ++ c.logs → Q.stop c.done b
  | .revert out, c => ∀ b : Frame, b.running = false → b.error = some .revert →
      b.output = bytesOf M e out → Q.stop c.done b
  | .bad x, c => ∀ b : Frame, b.running = false → b.error = some x → Q.stop c.done b
  | .branch cond yes no, c =>
      (cond.True M e → yes.holds K Q M log0 e c) ∧ (¬cond.True M e → no.holds K Q M log0 e c)
  | .read r i next, c => e.w i = r.value M e c.w → next.holds K Q M log0 e c
  | .sstore k v next, c => (M.isStatic = true → Q.static) ∧ (M.isStatic = false →
      (∀ s s', c.w.Is M.currentTarget s →
        (c.w.store (k.eval M e) (v.eval M e)).Is M.currentTarget s' → Q.wrote c.done s s' ∧ Q.sent c.done s') ∧
      next.holds K Q M log0 e { c with w := c.w.store (k.eval M e) (v.eval M e) })
  | .tstore k v next, c => (M.isStatic = true → Q.static) ∧ (M.isStatic = false →
      (∀ s s', c.w.Is M.currentTarget s →
        (c.w.tstore (k.eval M e) (v.eval M e)).Is M.currentTarget s' → Q.wrote c.done s s' ∧ Q.sent c.done s') ∧
      next.holds K Q M log0 e { c with w := c.w.tstore (k.eval M e) (v.eval M e) })
  | .log topics data next, c => (M.isStatic = true → Q.static) ∧ (M.isStatic = false →
      next.holds K Q M log0 e { c with logs := c.logs.push (logOf M e topics data) })
  | .call kind dest input i k next, c =>
      (∀ oc : OutCall, oc.Sends M kind (toAddressMasked (dest.eval M e)) (bytesOf M e input) →
        c.w.Is M.currentTarget oc.caller.state →
        (kind = .staticcall → c.w.Is M.currentTarget oc.ended.state) ∧ Natural oc ∧ M.depth < STACK_DEPTH_LIMIT →
        e.w i = (if oc.ended.error.isNone then 1 else 0) → e.b k = oc.ended.output →
        (∀ s, (World.of oc.ended.state M.currentTarget).Is M.currentTarget s → Q.sent (c.done ++ [oc]) s) ∧
        next.holds K Q M log0 e (c.called kind oc M.currentTarget)) ∧
      (STACK_DEPTH_LIMIT ≤ M.depth → e.w i = 0 → e.b k = .empty → next.holds K Q M log0 e c)

/-- Goes on from every place where the tree stopped on purpose. -/
def Tree.bind (f : SFrame → Tree) : Tree → Tree
  | .cut s => f s
  | .branch cond yes no => .branch cond (yes.bind f) (no.bind f)
  | .read r i next => .read r i (next.bind f)
  | .sstore k v next => .sstore k v (next.bind f)
  | .tstore k v next => .tstore k v (next.bind f)
  | .log ts data next => .log ts data (next.bind f)
  | .call kind dest input i k next => .call kind dest input i k (next.bind f)
  | t => t

theorem Tree.holds_bind (f : SFrame → Tree) (K : SFrame → Cfg → Prop) :
    ∀ (t : Tree) (c : Cfg), (t.bind f).holds K Q M log0 e c ↔
      t.holds (fun s c => (f s).holds K Q M log0 e c) Q M log0 e c
  | .stuck _, _ => Iff.rfl
  | .cut _, _ => Iff.rfl
  | .stop _, _ => Iff.rfl
  | .revert _, _ => Iff.rfl
  | .bad _, _ => Iff.rfl
  | .branch _ yes no, c =>
    and_congr (imp_congr Iff.rfl (holds_bind f K yes c)) (imp_congr Iff.rfl (holds_bind f K no c))
  | .read _ _ next, c => imp_congr Iff.rfl (holds_bind f K next c)
  | .sstore _ _ next, _ => and_congr Iff.rfl (imp_congr Iff.rfl (and_congr Iff.rfl (holds_bind f K next _)))
  | .tstore _ _ next, _ => and_congr Iff.rfl (imp_congr Iff.rfl (and_congr Iff.rfl (holds_bind f K next _)))
  | .log _ _ next, _ => and_congr Iff.rfl (imp_congr Iff.rfl (holds_bind f K next _))
  | .call _ _ _ _ _ next, c =>
    and_congr
      (forall_congr' fun _ => imp_congr Iff.rfl (imp_congr Iff.rfl (imp_congr Iff.rfl (imp_congr Iff.rfl
        (imp_congr Iff.rfl (and_congr Iff.rfl (holds_bind f K next _)))))))
      (imp_congr Iff.rfl (imp_congr Iff.rfl (imp_congr Iff.rfl (holds_bind f K next c))))

theorem Tree.holds.mono {K K' : SFrame → Cfg → Prop} (hK : ∀ s c, K s c → K' s c) :
    ∀ {t : Tree} {c : Cfg}, t.holds K Q M log0 e c → t.holds K' Q M log0 e c
  | .stuck _, _, h => h
  | .cut _, _, h => hK _ _ h
  | .stop _, _, h => h
  | .revert _, _, h => h
  | .bad _, _, h => h
  | .branch _ _ _, _, h => ⟨fun t => mono hK (h.1 t), fun t => mono hK (h.2 t)⟩
  | .read _ _ _, _, h => fun r => mono hK (h r)
  | .sstore _ _ _, _, h => ⟨h.1, fun live => ⟨(h.2 live).1, mono hK (h.2 live).2⟩⟩
  | .tstore _ _ _, _, h => ⟨h.1, fun live => ⟨(h.2 live).1, mono hK (h.2 live).2⟩⟩
  | .log _ _ _, _, h => ⟨h.1, fun live => mono hK (h.2 live)⟩
  | .call _ _ _ _ _ _, _, h =>
    ⟨fun oc h1 h2 h3 h4 h5 => ⟨(h.1 oc h1 h2 h3 h4 h5).1, mono hK (h.1 oc h1 h2 h3 h4 h5).2⟩,
      fun h1 h2 h3 => mono hK (h.2 h1 h2 h3)⟩

/-- The tree `t` tells all that a run can do from a frame as `s` describes it. -/
def Sound (p : Par) (M : Msg) (log0 : Array Log) (bound : Nat) (Q : Goal) (s : SFrame) (t : Tree) : Prop :=
  ∀ (K : SFrame → Env → Cfg → Prop) (e₀ : Env) (c : Cfg) (evm : Frame), Sat p M log0 s e₀ c evm →
    Q.At M c →
    (∀ s' e₁ c' evm', Sat p M log0 s' e₁ c' evm' → Q.At M c' →
      (∀ e, Agree p.L M s' e₁ e → K s' e c') → Covers p M bound Q c'.done evm') →
    (∀ e, Agree p.L M s e₀ e → t.holds (fun s' c' => K s' e c') Q M log0 e c) →
    Covers p M bound Q c.done evm

/-- A step that pays first: it is out of gas, or it goes on with `result`. -/
theorem Sat.charge {price size' : Nat} {result : Except EvmError (StepResult F Nat)}
    (h : Sat p M log0 s e₀ c evm) (sent : Q.At M c)
    (hstep : step F evm = if evm.gas < price then .error .outOfGas else result)
    (bill : Bill p s s' evm.memory.size size' price)
    (cont : price ≤ evm.gas → step F evm = result → Covers p M bound Q c.done evm) :
    Covers p M bound Q c.done evm := by
  by_cases less : evm.gas < price
  · rw [ite_eq_left less] at hstep
    exact Covers.halt h.fix.running hstep (sent _ h.fix.world) (.inl (.inl ⟨rfl, h.fix.short bill less⟩))
  · rw [ite_eq_right less] at hstep
    exact cont (Nat.le_of_not_lt less) hstep

/-- An ordinary step: it pays, and then the frame is as `s'` says, or it is out of gas. -/
theorem Sat.own {price size' : Nat} (h : Sat p M log0 s e₀ c evm) (sent : Q.At M c)
    (hstep : step F evm = if evm.gas < price then .error .outOfGas else .ok (.next after))
    (bill : Bill p s s' evm.memory.size size' price)
    (same : Same evm after) (gas : after.gas = evm.gas - price)
    (size : price ≤ evm.gas → after.memory.size = size')
    (state : after.state.ReadsAs evm.state) (logs : after.substate.logs = evm.substate.logs)
    (pc : after.pc = s'.pc) (hold : p.L.Hold M e₁)
    (val : price ≤ evm.gas → ∀ e, Agree p.L M s' e₁ e → Val M s' e after)
    (cont : Sat p M log0 s' e₁ c after → Covers p M bound Q c.done after) :
    Covers p M bound Q c.done evm :=
  h.charge sent hstep bill fun enough hnext =>
    Covers.next h.fix.running hnext (.inl state) (sent _ h.fix.world)
      (cont ⟨h.fix.next bill enough same gas (size enough) pc (h.fix.world.of_readsAs state)
        (logs.trans h.fix.logs) rfl, hold, val enough⟩)

end AaveV3EthereumVerify.Proofs.Sym
