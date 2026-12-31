import EthLib.Execution.Proofs.Evm.Logic
import Weth9Verify.Proofs.Exec.Machine

/-!
# One opcode of the real EVM (`Weth9Verify.Proofs.Exec.Step`)

`Rel ρ a evm` says that the real frame `evm` matches the symbolic frame `a`. For each opcode of
WETH9 but `CALL`, this file shows that the step of `evm` does what `astep` says about `a`, or fails
because the gas is short.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (Address U256 toAddressMasked)
open EthLib.Execution.Blocks (Log)
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.Evm.Logic
open Weth9Verify.Evm
open Weth9Verify.Code.Weth9
open Weth9Verify.Spec.Weth9

/-! ## States and substates -/

theorem setsStorage_refl (s : TransactionState) : SetsStorage (storeOf s) s s :=
  ⟨.refl _ _, fun _ _ => rfl⟩

theorem SetsStorage.trans {σ τ : Store} {s t u : TransactionState}
    (h : SetsStorage σ s t) (h' : SetsStorage τ t u) : SetsStorage τ s u :=
  ⟨h.1.trans h'.1, fun account key => (h'.2 account key).trans (h.2 account key)⟩

theorem SetsStorage.store {σ : Store} {s t : TransactionState} (h : SetsStorage σ s t) :
    storeOf t = σ := funext h.1.1

theorem SetsStorage.account {σ : Store} {s t : TransactionState} (h : SetsStorage σ s t)
    (who : Address) : t.getAccount who = s.getAccount who := by
  unfold TransactionState.getAccount
  rw [h.1.2.2.1]

/-- A state that reads as `s` has the storage of `s`. -/
theorem setsStorage_of_readsAs {s t : TransactionState} (h : t.ReadsAs s) :
    SetsStorage (storeOf s) s t := by
  obtain ⟨same, code⟩ := h
  refine ⟨⟨fun slot => ?_, fun other key _ => ?_, fun other => ?_, code⟩, fun other key => ?_⟩
  · exact (same WETH (by simp)).2.1 _
  · exact (same other (by simp)).2.1 _
  · exact (same other (by simp)).1
  · exact (same other (by simp)).2.2 _

/-- With the storage of `s`, a state reads as `s`. -/
theorem SetsStorage.readsAs {s t : TransactionState} (h : SetsStorage (storeOf s) s t) :
    t.ReadsAs s := by
  refine ⟨fun other _ => ⟨h.1.2.2.1 other, fun key => ?_, h.2 other⟩, h.1.2.2.2⟩
  by_cases who : other = WETH
  · subst who
    have same := h.1.1 (EthLib.Base.U256.fromBeBytes key)
    simpa only [storeOf, storageOf, EthLib.Base.U256.toBeBytes_fromBeBytes] using same
  · exact h.1.2.1 other key who

/-- From the substate `s` to `t`, exactly the logs `added` were added. What is warm may differ. The
refund may differ too, if something was written. -/
structure Adds (wrote : Bool) (added : List Log) (s t : Substate) : Prop where
  logs : t.logs = s.logs ++ added.toArray
  simulatedLogs : t.simulatedLogs = s.simulatedLogs ++ added.toArray
  accountsToDelete : t.accountsToDelete = s.accountsToDelete
  touchedAccounts : t.touchedAccounts = s.touchedAccounts
  refundCounter : wrote = false → t.refundCounter = s.refundCounter

theorem Adds.refl (wrote : Bool) (s : Substate) : Adds wrote [] s s :=
  ⟨by simp, by simp, rfl, rfl, fun _ => rfl⟩

theorem Adds.trans {w w' : Bool} {l l' : List Log} {s t u : Substate} (h : Adds w l s t)
    (h' : Adds w' l' t u) : Adds (w || w') (l ++ l') s u where
  logs := by rw [h'.logs, h.logs]; simp [Array.append_assoc]
  simulatedLogs := by rw [h'.simulatedLogs, h.simulatedLogs]; simp [Array.append_assoc]
  accountsToDelete := h'.accountsToDelete.trans h.accountsToDelete
  touchedAccounts := h'.touchedAccounts.trans h.touchedAccounts
  refundCounter hw := by
    simp only [Bool.or_eq_false_iff] at hw
    exact (h'.refundCounter hw.2).trans (h.refundCounter hw.1)

/-! ## Frames -/

/-- The real frame `evm` matches the symbolic frame `a`. -/
structure Rel (ρ : Env) (a : A) (evm : Frame) : Prop where
  running : evm.running = true
  error : evm.error = none
  output : evm.output = .empty
  code : evm.code = CODE
  dests : evm.validJumpDestinations = validJumpDestinations CODE
  message : evm.message = ρ.msg
  pc : evm.pc = a.pc
  stack : evm.stack.val = a.stack.map (E.den ρ)
  memory : evm.memory = bytesOf (a.mem.map (E.den ρ))
  facts : ∀ f ∈ a.facts, (f.1.den ρ = 0 ↔ f.2 = false)

/-- The step of `evm` fails, and then `evm` had less than `c` gas. Or it gives a frame that `P` holds
of, and takes at most `c` gas. -/
def Steps (c : Nat) (evm : Frame) (P : Frame → Prop) : Prop :=
  (evm.gas < c ∧ StepFails (step TARGET_FORK evm)) ∨
    ∃ after, step TARGET_FORK evm = .ok (.next after) ∧
      after.gas ≤ evm.gas ∧ evm.gas ≤ after.gas + c ∧ P after

theorem Steps.imp {c : Nat} {evm : Frame} {P Q : Frame → Prop} (h : Steps c evm P)
    (imp : ∀ after, P after → Q after) : Steps c evm Q := by
  rcases h with h | ⟨after, hs, h1, h2, hp⟩
  · exact .inl h
  · exact .inr ⟨after, hs, h1, h2, imp _ hp⟩

/-- `after` matches `a'`. On the way from `evm`, the storage of WETH9 became `σ`, and `logs` were
added. -/
structure Moves (ρ : Env) (a' : A) (wrote : Bool) (σ : Store) (logs : List Log)
    (evm after : Frame) : Prop where
  rel : Rel ρ a' after
  state : SetsStorage σ evm.state after.state
  sub : Adds wrote logs evm.substate after.substate

/-- `after` has stopped, with nothing written since `evm`. -/
structure Halts (error : Option EvmError) (output : ByteArray) (evm after : Frame) : Prop where
  running : after.running = false
  error : after.error = error
  output : after.output = output
  message : after.message = evm.message
  state : SetsStorage (storeOf evm.state) evm.state after.state
  sub : Adds false [] evm.substate after.substate

section

variable {ρ : Env} {a : A} {evm : Frame}

theorem Rel.byte (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE) :
    ∃ lt : evm.pc < evm.code.size, evm.code[evm.pc] = codeByte a.pc := by
  have lt : evm.pc < evm.code.size := by rw [h.code, size_CODE, h.pc]; exact inside
  refine ⟨lt, ?_⟩
  have key : ∀ (c : ByteArray) (p : Nat) (lt : p < c.size), c = CODE → p = a.pc →
      c[p] = codeByte a.pc := by
    rintro c p lt rfl rfl
    exact getElem_CODE _ _
  exact key _ _ lt h.code h.pc

theorem Rel.step_eq (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE) {op : Op}
    (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some op)
    {run : Frame → Except EvmError Frame} (table : instruction TARGET_FORK op = some run) :
    step TARGET_FORK evm = .next <$> run evm := by
  obtain ⟨lt, byte⟩ := h.byte inside
  exact step_of_instruction lt (by rw [byte]; exact decoded) table

/-- An instruction that only pays `cost` and changes the frame. -/
theorem Rel.paid (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE) {op : Op}
    (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some op)
    {run : Frame → Except EvmError Frame} (table : instruction TARGET_FORK op = some run)
    {cost c : Nat} {next : Nat → Frame} {gas : Nat} (hgas : gas = evm.gas)
    (paid : run evm = (GasMeter.charge gas cost).map next) (le : cost ≤ c) {P : Frame → Prop}
    (good : ∀ gas, (next gas).gas = gas ∧ P (next gas)) : Steps c evm P := by
  subst hgas
  have s := h.step_eq inside decoded table
  rw [paid] at s
  by_cases short : evm.gas < cost
  · refine .inl ⟨by omega, .inl ⟨.outOfGas, ?_⟩⟩
    rw [s]
    simp [GasMeter.charge, short, Except.map]
  · refine .inr ⟨next (evm.gas - cost), ?_, ?_, ?_, (good _).2⟩
    · rw [s]
      simp [GasMeter.charge, short, Except.map]
    · rw [(good _).1]; omega
    · rw [(good _).1]; omega

theorem Rel.room (h : Rel ρ a evm) (room : a.stack.length < 1000) :
    evm.stack.val.length < STACK_LIMIT := by
  rw [h.stack, List.length_map]
  exact Nat.lt_trans room (by decide)

/-- A frame with the state and the substate of `evm` moved nothing. -/
theorem Moves.of_same {ρ : Env} {a' : A} {evm after : Frame} (rel : Rel ρ a' after)
    (state : after.state = evm.state) (sub : after.substate = evm.substate) :
    Moves ρ a' false (storeOf evm.state) [] evm after :=
  ⟨rel, by rw [state]; exact setsStorage_refl _, by rw [sub]; exact .refl _ _⟩

/-! ## Words -/

theorem instruction_bin {op : Op} {f : BinOp} {cost : Nat} (h : binOf op = some (f, cost)) :
    instruction (Meter := Nat) TARGET_FORK op = some (binaryOp cost f.run) := by
  unfold binOf at h
  split at h <;> cases h <;> rfl

theorem instruction_un {op : Op} {f : UnOp} (h : unOf op = some f) :
    instruction (Meter := Nat) TARGET_FORK op = some (unaryOp 3 f.run) := by
  unfold unOf at h
  split at h <;> cases h <;> rfl

theorem step_bin (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE) {op : Op} {f : BinOp} {cost : Nat}
    (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some op) (hop : binOf op = some (f, cost))
    {x y : E} {s : List E} (hs : a.stack = x :: y :: s) :
    Steps cost evm (Moves ρ { a with pc := a.pc + 1, stack := mkBin f x y :: s } false
      (storeOf evm.state) [] evm) := by
  have st : evm.stack.val = x.den ρ :: y.den ρ :: s.map (E.den ρ) := by rw [h.stack, hs]; rfl
  refine h.paid inside decoded (instruction_bin hop) rfl (binaryOp_cons st) (Nat.le_refl _)
    fun gas => ⟨rfl, .of_same ?_ rfl rfl⟩
  exact { h with
    pc := by simp only [h.pc]
    stack := by simp only [List.map_cons, den_mkBin] }

theorem step_un (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE) {op : Op} {f : UnOp}
    (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some op) (hop : unOf op = some f)
    {x : E} {s : List E} (hs : a.stack = x :: s) :
    Steps 3 evm (Moves ρ { a with pc := a.pc + 1, stack := mkUn f x :: s } false
      (storeOf evm.state) [] evm) := by
  have st : evm.stack.val = x.den ρ :: s.map (E.den ρ) := by rw [h.stack, hs]; rfl
  refine h.paid inside decoded (instruction_un hop) rfl (unaryOp_cons st) (Nat.le_refl _)
    fun gas => ⟨rfl, .of_same ?_ rfl rfl⟩
  exact { h with
    pc := by simp only [h.pc]
    stack := by simp only [List.map_cons, den_mkUn] }

theorem step_read (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE) (room : a.stack.length < 1000)
    {op : Op} {e : E} (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some op)
    (hop : readOf op = some e) :
    Steps 2 evm (Moves ρ { a with pc := a.pc + 1, stack := e :: a.stack } false
      (storeOf evm.state) [] evm) := by
  have table : ∃ value : Frame → U256, instruction TARGET_FORK op = some (readFrame 2 value) ∧
      ∀ gas : Nat, value { evm with gas } = e.den ρ := by
    unfold readOf at hop
    split at hop <;> cases hop
    · exact ⟨_, rfl, fun _ => by simp only [h.message]; rfl⟩
    · exact ⟨_, rfl, fun _ => by simp only [h.message]; rfl⟩
    · exact ⟨_, rfl, fun _ => by simp only [h.message]; rfl⟩
    · exact ⟨_, rfl, fun _ => by simp only [h.message]; rfl⟩
  obtain ⟨value, table, same⟩ := table
  refine h.paid inside decoded table rfl (readFrame_of_length_lt (h.room room)) (Nat.le_refl _)
    fun gas => ⟨rfl, .of_same ?_ rfl rfl⟩
  exact { h with
    pc := by simp only [h.pc]
    stack := by simp only [List.map_cons, same, h.stack] }

theorem step_pop (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE)
    (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some .pop)
    {x : E} {s : List E} (hs : a.stack = x :: s) :
    Steps 2 evm (Moves ρ { a with pc := a.pc + 1, stack := s } false
      (storeOf evm.state) [] evm) := by
  have st : evm.stack.val = x.den ρ :: s.map (E.den ρ) := by rw [h.stack, hs]; rfl
  refine h.paid inside decoded rfl rfl (popStep_cons st) (Nat.le_refl _)
    fun gas => ⟨rfl, .of_same ?_ rfl rfl⟩
  exact { h with pc := by simp only [h.pc], stack := rfl }

theorem step_push (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE) (room : a.stack.length < 1000)
    {k : Fin 33} (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some (.push k))
    (hk : k.val ≠ 0) (fits : a.pc + k.val < CODE_SIZE) :
    Steps 3 evm (Moves ρ { a with pc := a.pc + (1 + k.val),
                                  stack := .lit (pushLit a.pc k.val) :: a.stack }
      false (storeOf evm.state) [] evm) := by
  refine h.paid inside decoded rfl rfl (pushN_of_length_lt (h.room room))
    (by rw [ite_eq_right hk]; decide) fun gas => ⟨rfl, .of_same ?_ rfl rfl⟩
  have word : pushData evm.code evm.pc k.val = BitVec.ofNat 256 (pushLit a.pc k.val) := by
    rw [h.code, h.pc, pushData_CODE, NatCode.pushData_ofNat _ _ _ _ fits]
    rfl
  exact { h with
    pc := by simp only [h.pc]
    stack := by simp only [List.map_cons, word, h.stack]; rfl }

theorem step_dup (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE) (room : a.stack.length < 1000)
    {k : Fin 16} (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some (.dup k))
    {x : E} (hx : a.stack[k.val]? = some x) :
    Steps 3 evm (Moves ρ { a with pc := a.pc + 1, stack := x :: a.stack }
      false (storeOf evm.state) [] evm) := by
  have at' : evm.stack.val[k.val]? = some (x.den ρ) := by
    rw [h.stack, List.getElem?_map, hx]
    rfl
  refine h.paid inside decoded rfl rfl (dupN_of_getElem? at' (h.room room)) (Nat.le_refl _)
    fun gas => ⟨rfl, .of_same ?_ rfl rfl⟩
  exact { h with
    pc := by simp only [h.pc]
    stack := by simp only [List.map_cons, h.stack] }

theorem step_swap (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE)
    {k : Fin 16} (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some (.swap k))
    {top x : E} {rest : List E} (hs : a.stack = top :: rest) (hx : rest[k.val]? = some x) :
    Steps 3 evm (Moves ρ { a with pc := a.pc + 1, stack := x :: rest.set k.val top }
      false (storeOf evm.state) [] evm) := by
  have st : evm.stack.val = top.den ρ :: rest.map (E.den ρ) := by rw [h.stack, hs]; rfl
  have at' : (rest.map (E.den ρ))[k.val]? = some (x.den ρ) := by
    rw [List.getElem?_map, hx]
    rfl
  refine h.paid inside decoded rfl rfl (swapN_of_getElem? st at') (Nat.le_refl _)
    fun gas => ⟨rfl, .of_same ?_ rfl rfl⟩
  exact { h with
    pc := by simp only [h.pc]
    stack := by simp only [List.map_cons, List.map_set] }

theorem step_exp (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE)
    (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some .exp)
    {x y : E} {s : List E} (hs : a.stack = x :: y :: s) :
    Steps (10 + 50 * exponentBytes (y.den ρ)) evm
      (Moves ρ { a with pc := a.pc + 1, stack := mkBin .exp x y :: s }
        false (storeOf evm.state) [] evm) := by
  have st : evm.stack.val = x.den ρ :: y.den ρ :: s.map (E.den ρ) := by rw [h.stack, hs]; rfl
  refine h.paid inside decoded rfl rfl (expStep_cons (by decide) st) (Nat.le_refl _)
    fun gas => ⟨rfl, .of_same ?_ rfl rfl⟩
  exact { h with
    pc := by simp only [h.pc]
    stack := by simp only [List.map_cons, den_mkBin]; rfl }

theorem step_calldataload (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE)
    (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some .calldataload)
    {o : Nat} {s : List E} (hs : a.stack = .lit o :: s) :
    Steps 3 evm (Moves ρ { a with pc := a.pc + 1, stack := .cdload o :: s }
      false (storeOf evm.state) [] evm) := by
  have st : evm.stack.val = BitVec.ofNat 256 o :: s.map (E.den ρ) := by rw [h.stack, hs]; rfl
  refine h.paid inside decoded rfl rfl (calldataloadStep_cons st) (Nat.le_refl _)
    fun gas => ⟨rfl, .of_same ?_ rfl rfl⟩
  exact { h with
    pc := by simp only [h.pc]
    stack := by simp only [List.map_cons, h.message]; rfl }

theorem step_jumpdest (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE)
    (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some .jumpdest) :
    Steps 1 evm (Moves ρ { a with pc := a.pc + 1 } false (storeOf evm.state) [] evm) := by
  refine h.paid inside decoded rfl rfl (jumpdestStep_eq evm) (Nat.le_refl _)
    fun gas => ⟨rfl, .of_same ?_ rfl rfl⟩
  exact { h with pc := by simp only [h.pc] }

/-! ## Jumps -/

/-- A charge above the gas left fails. The gas is given apart, as frames here have changed fields. -/
theorem chargeGas_short {frame : Frame} {gas cost : Nat} (hgas : frame.gas = gas)
    (short : gas < cost) : chargeGas frame cost = .error .outOfGas :=
  chargeGas_eq_error_iff.mpr ⟨by rw [hgas]; exact short, rfl⟩

/-- The destinations of the code are all jump destinations, by the scan of the kernel. -/
theorem valid_dest {d : Nat} (h : DESTS.elem d = true) :
    isValidJumpDest (validJumpDestinations CODE) d = true := by
  rw [isValidJumpDest_CODE]
  have all : DESTS.all (fun d => (NatCode.jumpDests CODE_NAT CODE_SIZE).elem d) = true := by
    decide +kernel
  have := List.all_eq_true.mp all d (List.elem_iff.mp h)
  exact List.elem_iff.mp this

theorem dest_lt {d : Nat} (h : DESTS.elem d = true) : (BitVec.ofNat 256 d).toNat = d := by
  have all : DESTS.all (fun d => Nat.blt d (2 ^ 256)) = true := by decide +kernel
  have := List.all_eq_true.mp all d (List.elem_iff.mp h)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.blt_eq.mp this)]

theorem step_jump (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE)
    (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some .jump)
    {d : Nat} {s : List E} (hs : a.stack = .lit d :: s) (hd : DESTS.elem d = true) :
    Steps 8 evm (Moves ρ { a with pc := d, stack := s } false (storeOf evm.state) [] evm) := by
  have st : evm.stack.val = BitVec.ofNat 256 d :: s.map (E.den ρ) := by rw [h.stack, hs]; rfl
  have valid : isValidJumpDest evm.validJumpDestinations (BitVec.ofNat 256 d).toNat = true := by
    rw [h.dests, dest_lt hd]
    exact valid_dest hd
  have s' := h.step_eq inside decoded (run := jumpStep) rfl
  by_cases short : evm.gas < 8
  · refine .inl ⟨short, .inl ⟨.outOfGas, ?_⟩⟩
    rw [s']
    simp only [jumpStep, popWord_of_cons st, bind, Except.bind]
    rw [chargeGas_short (cost := OPCODE_JUMP) ?_ short]
    · rfl
    · rfl
  · have paid : GasMeter.charge evm.gas OPCODE_JUMP = .ok (evm.gas - 8) := by
      simp only [GasMeter.charge, OPCODE_JUMP, MID, short, ite_false]
    rw [jumpStep_of_isValidJumpDest st paid valid] at s'
    refine .inr ⟨_, s', Nat.sub_le _ _, ?_, .of_same ?_ rfl rfl⟩
    · show evm.gas ≤ evm.gas - 8 + 8
      omega
    · exact { h with pc := dest_lt hd, stack := rfl }

/-- JUMPI, with the side that the condition takes. -/
theorem step_jumpi (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE)
    (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some .jumpi)
    {d : Nat} {c : E} {s : List E} (hs : a.stack = .lit d :: c :: s)
    (hd : DESTS.elem d = true) :
    Steps 10 evm (Moves ρ (if c.den ρ = 0 then { a with pc := a.pc + 1, stack := s }
      else { a with pc := d, stack := s }) false (storeOf evm.state) [] evm) := by
  have st : evm.stack.val = BitVec.ofNat 256 d :: c.den ρ :: s.map (E.den ρ) := by
    rw [h.stack, hs]; rfl
  have valid : isValidJumpDest evm.validJumpDestinations (BitVec.ofNat 256 d).toNat = true := by
    rw [h.dests, dest_lt hd]
    exact valid_dest hd
  by_cases zero : c.den ρ = 0
  · rw [ite_eq_left zero]
    rw [zero] at st
    refine h.paid inside decoded rfl rfl (jumpiStep_zero st) (Nat.le_refl _)
      fun gas => ⟨rfl, .of_same ?_ rfl rfl⟩
    exact { h with pc := by simp only [h.pc], stack := rfl }
  · rw [ite_eq_right zero]
    have s' := h.step_eq inside decoded (run := jumpiStep) rfl
    by_cases short : evm.gas < 10
    · refine .inl ⟨short, .inl ⟨.outOfGas, ?_⟩⟩
      rw [s']
      have pop1 := popWord_of_cons st
      have pop2 := popWord_of_cons (evm := { evm with stack := ⟨c.den ρ :: s.map (E.den ρ), by
        have bounded := evm.stack.property
        rw [st, List.length_cons] at bounded
        omega⟩ }) (word := c.den ρ) (rest := s.map (E.den ρ)) rfl
      simp only [jumpiStep, pop1, bind, Except.bind]
      simp only [pop2]
      rw [chargeGas_short (cost := OPCODE_JUMPI) ?_ short]
      · rfl
      · rfl
    · have paid : GasMeter.charge evm.gas OPCODE_JUMPI = .ok (evm.gas - 10) := by
        simp only [GasMeter.charge, OPCODE_JUMPI, HIGH, short, ite_false]
      rw [jumpiStep_of_isValidJumpDest st zero paid valid] at s'
      refine .inr ⟨_, s', Nat.sub_le _ _, ?_, .of_same ?_ rfl rfl⟩
      · show evm.gas ≤ evm.gas - 10 + 10
        omega
      · exact { h with pc := dest_lt hd, stack := rfl }

end

end Weth9Verify.Proofs.Exec
