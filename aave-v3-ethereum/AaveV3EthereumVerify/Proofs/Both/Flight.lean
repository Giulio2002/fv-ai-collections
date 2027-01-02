import AaveV3EthereumVerify.Proofs.Both.Seen
import AaveV3EthereumVerify.Proofs.Sym.Start

/-!
# A message in flight (`AaveV3EthereumVerify.Proofs.Both.Flight`)

The executor speaks about the calls that a run has sent and that came back. A statement about a message at the moment
when it is sent needs more: its run may never end, for example because the state lacks a code. So the message gets a
runner that answers in any case. The executor allows any runner whose calls are as real ones.
-/

namespace AaveV3EthereumVerify.Proofs.Both

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Proofs.Sym

variable {evm caller after child : Frame} {message M : Msg} {resume : Frame → Except EvmError Frame} {bound : Nat}
  {calls : List OutCall} {start : Frame}

/-- The caller goes on, or halts exceptionally. The run does not abort here. -/
theorem resumes (sent : step Spec.F evm = .ok (.child caller message resume)) (child : Frame) :
    (∃ after, resume child = .ok after) ∨ ∃ x, x.aborts = false ∧ resume child = .error x := by
  have push : ∀ (f : Frame) (v : U256) (g : Frame → Frame), (∃ after, (pushWord f v >>= fun f => .ok (g f)) = .ok after) ∨
      ∃ x, x.aborts = false ∧ (pushWord f v >>= fun f => .ok (g f)) = .error x := by
    intro f v g
    cases h : pushWord f v with
    | ok f' => exact .inl ⟨_, rfl⟩
    | error x =>
      refine .inr ⟨x, ?_, rfl⟩
      unfold pushWord at h
      rcases EthLib.Base.bind_eq_error h with h | ⟨_, _, h⟩
      · unfold Stack.push at h
        split at h
        · cases h; rfl
        · cases h
      · cases h
  rcases step_eq_child_resume sent with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact push _ _ _
  · exact push _ _ _

/-- A path may go on with a message that its runner answers. -/
theorem path_sent {runChild : MessageRunner Spec.F Nat bound}
    {child : { child : Frame // GasMeter.gasHeld child.gas ≤ message.gas }}
    (path : Path runChild start calls evm) (running : evm.running = true)
    (sent : step Spec.F evm = .ok (.child caller message resume)) (lt : message.gas < bound)
    (ran : runChild caller message lt = .ok child) :
    ∃ last, Path runChild start (calls ++ [⟨caller, message, child.1⟩]) last := by
  rcases resumes sent child.1 with ⟨after, h⟩ | ⟨x, halts, h⟩
  · exact ⟨after, path_call path running sent lt ran h⟩
  · refine ⟨exceptionalHalt evm x, ?_⟩
    induction path with
    | here => exact .callHalt running sent lt ran h halts
    | own first _ ih => exact .own first (ih running sent)
    | call run sent' lt' ran' resumed' _ ih => exact .call run sent' lt' ran' resumed' (ih running sent)
    | callHalt => cases running

/-- The end of a message that does nothing. -/
def idle (caller : Frame) : Frame :=
  { caller with
    running := false
    error := none
    output := .empty
    gas := 0
    substate := { caller.substate with logs := #[] } }

/-- The runner of the interpreter, which lets a message do nothing that it cannot run. -/
def patient (bound : Nat) : MessageRunner Spec.F Nat bound := fun caller message lt =>
  match processRunner Spec.F bound caller message lt with
  | .ok child => .ok child
  | .error _ => .ok ⟨idle caller, Nat.zero_le _⟩

theorem path_patient (path : Path (processRunner Spec.F bound) start calls evm) : Path (patient bound) start calls evm := by
  have same : ∀ {caller : Frame} {message : Msg} {lt : message.gas < bound} {child},
      processRunner Spec.F bound caller message lt = .ok child → patient bound caller message lt = .ok child := by
    intro caller message lt child h
    unfold patient
    rw [h]
  induction path with
  | here => exact .here _
  | own first _ ih => exact .own first ih
  | call run sent lt ran resumed _ ih => exact .call run sent lt (same ran) resumed ih
  | callHalt run sent lt ran h halts => exact .callHalt run sent lt (same ran) h halts

theorem real_idle (L : Limits) : RealCall L ⟨caller, message, idle caller⟩ :=
  ⟨Nat.zero_le _, fun _ _ => Nat.zero_le _, fun _ _ _ _ => ⟨.refl _, fun _ => rfl⟩, fun _ _ _ _ => ⟨rfl, rfl, .refl _⟩, fun _ _ => .refl _,
    fun _ _ has => has⟩

/-- The message in flight is the last call of a path that the executor covers. The calls before it are those of the run. -/
theorem flight {p : Par} {entry : TransactionState} {entrySubstate : Substate} (all : 2 ^ 138 ≤ p.L.reply)
    (gas : M.gas < 2 ^ 256) (path : Path (processRunner Spec.F M.gas) (firstFrame M entry entrySubstate) calls evm)
    (running : evm.running = true) (sent : step Spec.F evm = .ok (.child caller message resume)) (lt : message.gas < M.gas)
    (any : p.L.callee = none := by rfl) : ∃ child last, Path (patient M.gas) (firstFrame M entry entrySubstate) (calls ++ [⟨caller, message, child⟩]) last ∧
      ∀ oc ∈ calls ++ [⟨caller, message, child⟩], RealCall p.L oc := by
  cases h : processRunner Spec.F M.gas caller message lt with
  | ok child =>
    obtain ⟨last, path⟩ := path_sent path running sent lt h
    exact ⟨child.1, last, path_patient path, calls_real all gas path any⟩
  | error x =>
    have ran : patient M.gas caller message lt = .ok ⟨idle caller, Nat.zero_le _⟩ := by
      unfold patient
      rw [h]
    obtain ⟨last, longer⟩ := path_sent (path_patient path) running sent lt ran
    refine ⟨idle caller, last, longer, fun oc hoc => ?_⟩
    rcases List.mem_append.mp hoc with hoc | hoc
    · exact calls_real all gas path any oc hoc
    · rw [List.mem_singleton.mp hoc]
      exact real_idle _

/-- What the caller and the message say of a call does not depend on how it ends. -/
theorem sends_of_flight {kind : CallKind} {dest : Address} {input : ByteArray} {ended ended' : Frame}
    (h : OutCall.Sends ⟨caller, message, ended⟩ M kind dest input) : OutCall.Sends ⟨caller, message, ended'⟩ M kind dest input :=
  ⟨h.sender, h.currentTarget, h.target, h.value, h.shouldTransferValue, h.calldata, h.isStatic, h.isCallCode, h.depth,
    h.blockEnv, h.txEnv, h.gas, h.callee⟩

end AaveV3EthereumVerify.Proofs.Both
