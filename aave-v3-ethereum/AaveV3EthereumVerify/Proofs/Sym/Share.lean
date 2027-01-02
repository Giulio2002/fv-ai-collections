import AaveV3EthereumVerify.Proofs.Sym.Start

/-!
# The gas of the first call (`AaveV3EthereumVerify.Proofs.Sym.Share`)

A callee gets what its caller has left, less one part in 64. So for the liveness of two contracts together one needs a lower
bound for what the first one has left. Here the executor stops at the call, where its books say how much the code has used
so far. `SFrame.delegates` is the test on the frame there.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Spec

variable {p : Par} {M : Msg} {bound : Nat} {log0 : Array Log} {s : SFrame} {e e₀ : Env} {c : Cfg} {evm : Frame}
  {calls : List OutCall} {last : Frame}

/-- The first call of the run, and what its caller keeps, have at least this much gas together. -/
def sharing (least : Nat) : Goal where
  stop _ _ := True
  sent calls _ := ∀ oc ∈ calls.head?, least ≤ oc.caller.gas + oc.message.gas
  wrote _ _ _ := True

/-- The frame is at a DELEGATECALL that asks for all the gas, and the books are within the limits. -/
def SFrame.delegates (p : Par) (s : SFrame) : Bool :=
  Nat.blt s.pc p.pr.size && (Op.ofByte Spec.F (UInt8.ofNat (p.pr.byte s.pc)) == some .delegatecall &&
    match s.stack with
    | g :: _ :: a :: n :: o :: m :: _ => s.isGas g && (Nat.ble s.before p.A &&
        Nat.ble (s.since + 5200 + memoryGasCost (topAfter p.L s.facts [(a, n), (o, m)] s.top)) p.B)
    | _ => false)

/-- What a path from a stopped frame can send. -/
theorem nothing_sent {runChild : MessageRunner F Nat bound} (halted : evm.running = false)
    (path : Path runChild evm calls last) : calls = [] := by
  have key : ∀ {b}, evm.running = b → b = false := fun h => h ▸ halted
  cases path with
  | here => rfl
  | own first _ => cases first with
    | next h => exact nomatch key h
    | halt h => exact nomatch key h
  | call h => exact nomatch key h
  | callHalt h => exact nomatch key h

/-- The first call from a frame at a DELEGATECALL gets all that is left, and the code has used no more than its books say. -/
theorem Sat.share (fits : p.Fits M) (shallow : M.depth < STACK_DEPTH_LIMIT) (test : s.delegates p = true)
    (sat : Sat p M log0 s e₀ c evm) {runChild : MessageRunner F Nat bound} (path : Path runChild evm calls last) :
    ∀ oc ∈ calls.head?, M.gas ≤ p.slack + p.A + p.B + uses c.done + (oc.caller.gas + oc.message.gas) := by
  obtain ⟨inside, test⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨decoded, test⟩ := Bool.and_eq_true_iff.mp test
  have at_ : At p s .delegatecall := ⟨Nat.le_of_ble_eq_true inside, beq_iff_eq.mp decoded⟩
  split at test
  swap
  · cases test
  rename_i g dest a n o m st hs
  obtain ⟨hg, test⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨capA, capB⟩ := Bool.and_eq_true_iff.mp test
  have capA := Nat.le_of_ble_eq_true capA
  have capB := Nat.le_of_ble_eq_true capB
  obtain ⟨stk, -⟩ := sat.pop (as := [g, dest, a, n, o, m]) hs
  let args : CallArgs := ⟨g.eval M e₀, dest.eval M e₀, a.eval M e₀, n.eval M e₀, o.eval M e₀, m.eval M e₀⟩
  have hwords : evm.stack.val = args.words .delegatecall ++ st.map (W.eval M e₀) := stk
  have hstep : step Spec.F evm = callStep .delegatecall evm := by
    have code : p.pr.Is evm.code := sat.fix.code ▸ fits.code
    have hlt : evm.pc < evm.code.size := by rw [code.size, sat.fix.pc]; exact at_.inside
    refine step_of_messageInstruction hlt ?_ instruction_delegatecall (messageInstruction_delegatecall (by decide))
    rw [code.getElem (sat.fix.pc ▸ at_.inside), sat.fix.pc]
    exact at_.decoded
  have running := sat.fix.running
  rcases callStep_cases hwords (sat.asked hg) with ⟨x, hx⟩ | ⟨extra, hextra, h⟩
  · -- The whole run aborts.
    cases path with
    | here => exact fun _ h => nomatch h
    | own first _ => cases first with
      | next _ h => rw [hstep, hx] at h; cases h
      | halt _ h keep => rw [hstep, hx] at h; cases h; cases keep
    | call _ h => rw [hstep, hx] at h; cases h
    | callHalt _ h => rw [hstep, hx] at h; cases h
  rcases h with ⟨-, halted, hh, stopped, -, -⟩ | ⟨enough, stack', sub, state', -, -, -, h⟩
  · cases path with
    | here => exact fun _ h => nomatch h
    | own first tail => cases first with
      | next _ h =>
        rw [hstep, hh] at h
        cases h
        rw [nothing_sent stopped tail]
        exact fun _ h => nomatch h
      | halt _ h _ => rw [hstep, hh] at h; cases h
    | call _ h => rw [hstep, hh] at h; cases h
    | callHalt _ h => rw [hstep, hh] at h; cases h
  rcases h with ⟨deep, -⟩ | ⟨-, callee, -, hh⟩
  · rw [show evm.message.depth = M.depth from congrArg Message.depth sat.fix.message] at deep
    exact absurd shallow (Nat.not_lt.mpr deep)
  have bill : Bill p s { s with since := s.since + 5200, top := topAfter p.L s.facts [(a, n), (o, m)] s.top }
      evm.memory.size (grow evm.memory args.ranges).size (extra + growCost evm.memory args.ranges) :=
    sat.bill [(a, n), (o, m)] (ranges := args.ranges) rfl hextra capA capB rfl rfl rfl
  have key : ∀ oc : OutCall, oc.caller.gas = (evm.gas - (extra + growCost evm.memory args.ranges)) / 64 →
      oc.message.gas = evm.gas - (extra + growCost evm.memory args.ranges) -
        (evm.gas - (extra + growCost evm.memory args.ranges)) / 64 →
      M.gas ≤ p.slack + p.A + p.B + uses c.done + (oc.caller.gas + oc.message.gas) := fun oc h1 h2 => by
    have spent := sat.fix.spent
    have booked := bill.booked
    have grown := memoryGasCost_mono bill.top
    have within := bill.capB
    simp only at within booked grown
    omega
  cases path with
  | here => exact fun _ h => nomatch h
  | own first _ => cases first with
    | next _ h => rw [hstep, hh] at h; cases h
    | halt _ h _ => rw [hstep, hh] at h; cases h
  | call _ h =>
    rw [hstep, hh] at h
    cases h
    intro oc ho
    cases ho
    exact key _ rfl rfl
  | callHalt _ h =>
    rw [hstep, hh] at h
    cases h
    intro oc ho
    cases ho
    exact key _ rfl rfl

/-- The tree sends nothing, and each place where it stopped on purpose passes the test. -/
def Tree.leads (test : SFrame → Bool) : Tree → Bool
  | .stuck _ => false
  | .cut s => test s
  | .stop _ => true
  | .revert _ => true
  | .bad _ => true
  | .branch _ yes no => yes.leads test && no.leads test
  | .read _ _ next => next.leads test
  | .sstore _ _ next => next.leads test
  | .tstore _ _ next => next.leads test
  | .log _ _ next => next.leads test
  | .call _ _ _ _ _ _ => false

theorem Tree.holds_of_leads {test : SFrame → Bool} {least : Nat} :
    ∀ {t : Tree} {c : Cfg}, t.leads test = true → c.done = [] →
      t.holds (fun s c => c.done = [] ∧ test s = true) (sharing least) M log0 e c
  | .stuck _, _, h, _ => nomatch h
  | .cut _, _, h, quiet => ⟨quiet, h⟩
  | .stop _, _, _, _ => fun _ _ _ _ _ _ => trivial
  | .revert _, _, _, _ => fun _ _ _ _ => trivial
  | .bad _, _, _, _ => fun _ _ _ => trivial
  | .branch _ _ _, _, h, quiet =>
    have h := Bool.and_eq_true_iff.mp h
    ⟨fun _ => holds_of_leads h.1 quiet, fun _ => holds_of_leads h.2 quiet⟩
  | .read _ _ next, _, h, quiet => fun _ => holds_of_leads (t := next) h quiet
  | .sstore _ _ next, _, h, quiet => ⟨fun _ => trivial, fun _ => ⟨fun _ _ _ _ => ⟨trivial, fun oc ho => by
      rw [quiet] at ho; cases ho⟩, holds_of_leads (t := next) h quiet⟩⟩
  | .tstore _ _ next, _, h, quiet => ⟨fun _ => trivial, fun _ => ⟨fun _ _ _ _ => ⟨trivial, fun oc ho => by
      rw [quiet] at ho; cases ho⟩, holds_of_leads (t := next) h quiet⟩⟩
  | .log _ _ next, _, h, quiet => ⟨fun _ => trivial, fun _ => holds_of_leads (t := next) h quiet⟩
  | .call _ _ _ _ _ _, _, h, _ => nomatch h

/-- The first call of a run gets all but one part in 64 of what the code has not used, if each path of the code comes to a
DELEGATECALL before any other call. -/
theorem share_of_path (fits : p.Fits M) (holds : p.Holds M) (shallow : M.depth < STACK_DEPTH_LIMIT) {stops : SFrame → Bool}
    (n : Nat) {F0 : Facts} (hF : ∀ e, p.L.Hold M e → F0.Hold M e)
    (tree : (explore p stops n { facts := F0 }).leads (·.delegates p) = true) {entry : TransactionState}
    {entrySubstate : Substate} {runChild : MessageRunner F Nat bound}
    (path : Path runChild (firstFrame M entry entrySubstate) calls last) (real : ∀ oc ∈ calls, RealCall p.L oc) :
    ∀ oc ∈ calls.head?, M.gas ≤ p.slack + p.A + p.B + (oc.caller.gas + oc.message.gas) := by
  have good := explore_sound (Q := sharing (M.gas - (p.slack + p.A + p.B))) fits stops n { facts := F0 }
    (fun s _ c => c.done = [] ∧ s.delegates p = true) .start (.start M entry) _ (sat_start holds hF)
    (fun _ _ _ h => nomatch h) (fun s' e₁ c' evm' sat' _ known => ?_)
    (fun e _ => Tree.holds_of_leads tree rfl) runChild calls last path real
  · intro oc ho
    have : M.gas - (p.slack + p.A + p.B) ≤ oc.caller.gas + oc.message.gas := good.sent oc ho
    omega
  · obtain ⟨quiet, test⟩ := known e₁ (.refl sat'.hold)
    intro runChild calls last path real
    rw [quiet]
    refine ⟨fun oc ho => ?_, fun _ => .inr trivial, fun _ _ _ => .inr trivial⟩
    have := sat'.share fits shallow test path oc ho
    rw [quiet] at this
    have zero : uses [] = 0 := rfl
    omega

end AaveV3EthereumVerify.Proofs.Sym
