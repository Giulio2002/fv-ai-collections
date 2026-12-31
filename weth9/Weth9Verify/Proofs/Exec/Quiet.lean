import Weth9Verify.Proofs.Exec.Effects

/-!
# Code that only reads (`Weth9Verify.Proofs.Exec.Quiet`)

`name()` and `symbol()` copy a string in loops whose length comes from storage. The executor gives up
there, because the length is unknown. This file shows that this code only reads, whatever its slot
holds. It writes nothing, logs nothing and sends no message, until it halts.

`pointStep` follows the program counter, and the words of the stack that `PUSH` put there. `POINTS` is
a set of program points that no step leaves, and the kernel checks that.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (Address U256 toAddressMasked)
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.Evm.Logic
open Weth9Verify.Evm
open Weth9Verify.Code.Weth9
open Weth9Verify.Spec.Weth9

/-! ## Program points -/

/-- The words of a stack fit what is known of them. -/
def Fits : List (Option Nat) → List U256 → Prop
  | [], [] => True
  | o :: os, w :: ws => (∀ n, o = some n → w = BitVec.ofNat 256 n) ∧ Fits os ws
  | _, _ => False

theorem Fits.length_eq : ∀ {os : List (Option Nat)} {ws : List U256}, Fits os ws →
    ws.length = os.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by rw [List.length_cons, List.length_cons, Fits.length_eq h.2]

/-- The words below the first `k`. -/
theorem Fits.drop : ∀ (k : Nat) {os : List (Option Nat)} {ws : List U256}, Fits os ws →
    Fits (os.drop k) (ws.drop k)
  | 0, _, _, h => h
  | _ + 1, [], [], h => h
  | k + 1, _ :: _, _ :: _, h => Fits.drop k h.2

/-- A word at an index. -/
theorem Fits.get : ∀ (k : Nat) {os : List (Option Nat)} {ws : List U256} {o : Option Nat},
    Fits os ws → os[k]? = some o → ∃ w, ws[k]? = some w ∧ ∀ n, o = some n → w = BitVec.ofNat 256 n
  | 0, _ :: _, w :: _, _, h, ho => ⟨w, rfl, by cases ho; exact h.1⟩
  | k + 1, _ :: _, _ :: _, _, h, ho => by
    obtain ⟨w, hw, fits⟩ := Fits.get k h.2 (by simpa using ho)
    exact ⟨w, by simpa using hw, fits⟩
  | _, [], [], _, _, ho => by simp at ho

/-- One word replaced. -/
theorem Fits.set : ∀ (k : Nat) {os : List (Option Nat)} {ws : List U256} {o : Option Nat} {w : U256},
    Fits os ws → (∀ n, o = some n → w = BitVec.ofNat 256 n) → Fits (os.set k o) (ws.set k w)
  | 0, _ :: _, _ :: _, _, _, h, ho => ⟨ho, h.2⟩
  | k + 1, _ :: _, _ :: _, _, _, h, ho => ⟨h.1, Fits.set k h.2 ho⟩
  | _, [], [], _, _, _, _ => trivial

/-- The running frame `evm` is at the point `p`. -/
structure At (p : Point) (evm : Frame) : Prop where
  running : evm.running = true
  code : evm.code = CODE
  dests : evm.validJumpDestinations = validJumpDestinations CODE
  pc : evm.pc = p.pc
  stack : Fits p.stack evm.stack.val

/-- From `evm` to `after`, nothing changed but records of what was read. -/
structure Reads (evm after : Frame) : Prop where
  state : SetsStorage (storeOf evm.state) evm.state after.state
  sub : Adds false [] evm.substate after.substate
  message : after.message = evm.message

theorem Reads.refl (evm : Frame) : Reads evm evm := ⟨setsStorage_refl _, .refl _ _, rfl⟩

theorem Reads.trans {a b c : Frame} (h : Reads a b) (h' : Reads b c) : Reads a c where
  state := by
    have := SetsStorage.trans h.state h'.state
    rwa [SetsStorage.store h.state] at this
  sub := h.sub.trans h'.sub
  message := h'.message.trans h.message

/-- A frame with the same state, substate and message. -/
theorem Reads.of_same {evm after : Frame} (state : after.state = evm.state)
    (sub : after.substate = evm.substate) (message : after.message = evm.message) :
    Reads evm after :=
  ⟨by rw [state]; exact setsStorage_refl _, by rw [sub]; exact .refl _ _, message⟩

/-! ## The steps -/

/-- The opcodes that only take words from the stack and push one word, with the number of words that
they take. -/
def takes : Op → Option Nat
  | .add | .mul | .sub | .div | .lt | .gt | .eq | .and | .or | .exp | .keccak256 => some 2
  | .iszero | .not | .mload | .sload | .calldataload => some 1
  | .caller | .address | .callvalue | .calldatasize => some 0
  | _ => none

/-- The points after one opcode, or none for an opcode that may do more than read. -/
def opPoints (p : Point) (op : Op) : Option (List Point) :=
  match takes op with
  | some k => if k ≤ p.stack.length then some [⟨p.pc + 1, none :: p.stack.drop k⟩] else none
  | none =>
  match op with
  | .stop => some []
  | .jumpdest => some [⟨p.pc + 1, p.stack⟩]
  | .pop =>
    match p.stack with
    | _ :: s => some [⟨p.pc + 1, s⟩]
    | _ => none
  | .mstore =>
    match p.stack with
    | _ :: _ :: s => some [⟨p.pc + 1, s⟩]
    | _ => none
  | .push k =>
    if k.val = 0 ∨ CODE_SIZE ≤ p.pc + k.val then none
    else some [⟨p.pc + (1 + k.val), some (pushLit p.pc k.val) :: p.stack⟩]
  | .dup k =>
    match p.stack[k.val]? with
    | some x => some [⟨p.pc + 1, x :: p.stack⟩]
    | none => none
  | .swap k =>
    match p.stack with
    | top :: rest =>
      match rest[k.val]? with
      | some x => some [⟨p.pc + 1, x :: rest.set k.val top⟩]
      | none => none
    | _ => none
  | .jump =>
    match p.stack with
    | some d :: s => if DESTS.elem d then some [⟨d, s⟩] else none
    | _ => none
  | .jumpi =>
    match p.stack with
    | some d :: _ :: s => if DESTS.elem d then some [⟨d, s⟩, ⟨p.pc + 1, s⟩] else none
    | _ => none
  | .«return» | .revert =>
    match p.stack with
    | _ :: _ :: _ => some []
    | _ => none
  | _ => none

/-- The points after one step from `p`. -/
def pointStep (p : Point) : Option (List Point) :=
  if p.pc < CODE_SIZE ∧ p.stack.length < 1000 then
    match Op.ofByte TARGET_FORK (codeByte p.pc) with
    | some op => opPoints p op
    | none => none
  else none

/-- The step of `evm` fails, or it only reads and leads to one of the points, or it halts. -/
def Goes (evm : Frame) (next : List Point) : Prop :=
  (∃ e, step TARGET_FORK evm = .error e) ∨
    ∃ after, step TARGET_FORK evm = .ok (.next after) ∧ Reads evm after ∧
      (after.running = false ∨ ∃ p ∈ next, At p after)

section

variable {p : Point} {evm : Frame}

theorem At.step_eq (h : At p evm) (inside : p.pc < CODE_SIZE) {op : Op}
    (decoded : Op.ofByte TARGET_FORK (codeByte p.pc) = some op)
    {run : Frame → Except EvmError Frame} (table : instruction TARGET_FORK op = some run) :
    step TARGET_FORK evm = .next <$> run evm := by
  have lt : evm.pc < evm.code.size := by rw [h.code, size_CODE, h.pc]; exact inside
  have key : ∀ (c : ByteArray) (q : Nat) (lt : q < c.size), c = CODE → q = p.pc →
      c[q] = codeByte p.pc := by
    rintro c q lt rfl rfl
    exact getElem_CODE _ _
  exact step_of_instruction lt (by rw [key _ _ lt h.code h.pc]; exact decoded) table

/-- An instruction that pays some price and then only reads. -/
theorem At.goes (h : At p evm) (inside : p.pc < CODE_SIZE) {op : Op}
    (decoded : Op.ofByte TARGET_FORK (codeByte p.pc) = some op)
    {run : Frame → Except EvmError Frame} (table : instruction TARGET_FORK op = some run)
    {cost gas : Nat} {next : Nat → Frame} (paid : run evm = (GasMeter.charge gas cost).map next)
    {points : List Point} (good : ∀ gas, Reads evm (next gas) ∧
      ((next gas).running = false ∨ ∃ q ∈ points, At q (next gas))) : Goes evm points := by
  have s := h.step_eq inside decoded table
  rw [paid] at s
  by_cases short : gas < cost
  · refine .inl ⟨.outOfGas, ?_⟩
    rw [s]
    simp [GasMeter.charge, short, Except.map]
  · refine .inr ⟨next (gas - cost), ?_, good _⟩
    rw [s]
    simp [GasMeter.charge, short, Except.map]

/-- `after` is `evm` one byte on, with one more word on top of `rest`. -/
structure Pushed (evm : Frame) (rest : List U256) (after : Frame) : Prop where
  reads : Reads evm after
  running : after.running = evm.running
  code : after.code = evm.code
  dests : after.validJumpDestinations = evm.validJumpDestinations
  pc : after.pc = evm.pc + 1
  stack : ∃ word, after.stack.val = word :: rest

theorem At.pushed (h : At p evm) {k : Nat} {rest : List U256} (fits : Fits (p.stack.drop k) rest)
    {after : Frame} (pushed : Pushed evm rest after) :
    Reads evm after ∧ (after.running = false ∨
      ∃ q ∈ [(⟨p.pc + 1, none :: p.stack.drop k⟩ : Point)], At q after) := by
  obtain ⟨word, stack⟩ := pushed.stack
  refine ⟨pushed.reads, .inr ⟨_, List.mem_singleton.mpr rfl, ?_⟩⟩
  exact {
    running := pushed.running.trans h.running
    code := pushed.code.trans h.code
    dests := pushed.dests.trans h.dests
    pc := by rw [pushed.pc, h.pc]
    stack := by rw [stack]; exact ⟨fun _ g => (by cases g), fits⟩ }

theorem At.two (h : At p evm) (len : 2 ≤ p.stack.length) :
    ∃ x y rest, evm.stack.val = x :: y :: rest ∧ Fits (p.stack.drop 2) rest := by
  have fits := h.stack
  have size := fits.length_eq
  match hw : evm.stack.val with
  | [] | [_] => rw [hw] at size; simp only [List.length_nil, List.length_cons] at size; omega
  | x :: y :: rest => rw [hw] at fits; exact ⟨x, y, rest, rfl, fits.drop 2⟩

theorem At.one (h : At p evm) (len : 1 ≤ p.stack.length) :
    ∃ x rest, evm.stack.val = x :: rest ∧ Fits (p.stack.drop 1) rest := by
  have fits := h.stack
  have size := fits.length_eq
  match hw : evm.stack.val with
  | [] => rw [hw] at size; simp only [List.length_nil] at size; omega
  | x :: rest => rw [hw] at fits; exact ⟨x, rest, rfl, fits.drop 1⟩

theorem At.room (h : At p evm) (room : p.stack.length < 1000) :
    evm.stack.val.length < STACK_LIMIT := by
  rw [h.stack.length_eq]
  exact Nat.lt_trans room (by decide)

/-- An opcode that takes `k` words and pushes one only reads. -/
theorem takes_sound (h : At p evm) (inside : p.pc < CODE_SIZE) (room : p.stack.length < 1000)
    {op : Op} (decoded : Op.ofByte TARGET_FORK (codeByte p.pc) = some op) {k : Nat}
    (hk : takes op = some k) (len : k ≤ p.stack.length) :
    Goes evm [⟨p.pc + 1, none :: p.stack.drop k⟩] := by
  -- A frame that differs in the stack, the gas, the counter and the memory.
  have same : ∀ {rest : List U256} {after : Frame}, after.state = evm.state →
      after.substate = evm.substate → after.message = evm.message → after.running = evm.running →
      after.code = evm.code → after.validJumpDestinations = evm.validJumpDestinations →
      after.pc = evm.pc + 1 → (∃ word, after.stack.val = word :: rest) →
      Pushed evm rest after :=
    fun state sub message running code dests pc stack =>
      ⟨.of_same state sub message, running, code, dests, pc, stack⟩
  have two : ∀ {run : Frame → Except EvmError Frame}, instruction TARGET_FORK op = some run →
      k = 2 → (∀ x y rest, evm.stack.val = x :: y :: rest → ∃ cost gas, ∃ next : Nat → Frame,
        run evm = (GasMeter.charge gas cost).map next ∧ ∀ gas, Pushed evm rest (next gas)) →
      Goes evm [⟨p.pc + 1, none :: p.stack.drop k⟩] := by
    rintro run table rfl eq
    obtain ⟨x, y, rest, st, fits⟩ := h.two len
    obtain ⟨cost, gas, next, paid, good⟩ := eq x y rest st
    exact h.goes inside decoded table paid fun gas => h.pushed fits (good gas)
  have one : ∀ {run : Frame → Except EvmError Frame}, instruction TARGET_FORK op = some run →
      k = 1 → (∀ x rest, evm.stack.val = x :: rest → ∃ cost gas, ∃ next : Nat → Frame,
        run evm = (GasMeter.charge gas cost).map next ∧ ∀ gas, Pushed evm rest (next gas)) →
      Goes evm [⟨p.pc + 1, none :: p.stack.drop k⟩] := by
    rintro run table rfl eq
    obtain ⟨x, rest, st, fits⟩ := h.one len
    obtain ⟨cost, gas, next, paid, good⟩ := eq x rest st
    exact h.goes inside decoded table paid fun gas => h.pushed fits (good gas)
  have zero : ∀ {value : Frame → U256}, instruction TARGET_FORK op = some (readFrame 2 value) →
      k = 0 → Goes evm [⟨p.pc + 1, none :: p.stack.drop k⟩] := by
    rintro value table rfl
    exact h.goes inside decoded table (readFrame_of_length_lt (h.room room)) fun gas =>
      h.pushed (k := 0) h.stack (same rfl rfl rfl rfl rfl rfl rfl ⟨_, rfl⟩)
  cases op <;> cases hk
  case add => exact two rfl rfl fun x y rest st => ⟨_, _, _, binaryOp_cons st, fun _ =>
    same rfl rfl rfl rfl rfl rfl rfl ⟨_, rfl⟩⟩
  case mul => exact two rfl rfl fun x y rest st => ⟨_, _, _, binaryOp_cons st, fun _ =>
    same rfl rfl rfl rfl rfl rfl rfl ⟨_, rfl⟩⟩
  case sub => exact two rfl rfl fun x y rest st => ⟨_, _, _, binaryOp_cons st, fun _ =>
    same rfl rfl rfl rfl rfl rfl rfl ⟨_, rfl⟩⟩
  case div => exact two rfl rfl fun x y rest st => ⟨_, _, _, binaryOp_cons st, fun _ =>
    same rfl rfl rfl rfl rfl rfl rfl ⟨_, rfl⟩⟩
  case lt => exact two rfl rfl fun x y rest st => ⟨_, _, _, binaryOp_cons st, fun _ =>
    same rfl rfl rfl rfl rfl rfl rfl ⟨_, rfl⟩⟩
  case gt => exact two rfl rfl fun x y rest st => ⟨_, _, _, binaryOp_cons st, fun _ =>
    same rfl rfl rfl rfl rfl rfl rfl ⟨_, rfl⟩⟩
  case eq => exact two rfl rfl fun x y rest st => ⟨_, _, _, binaryOp_cons st, fun _ =>
    same rfl rfl rfl rfl rfl rfl rfl ⟨_, rfl⟩⟩
  case and => exact two rfl rfl fun x y rest st => ⟨_, _, _, binaryOp_cons st, fun _ =>
    same rfl rfl rfl rfl rfl rfl rfl ⟨_, rfl⟩⟩
  case or => exact two rfl rfl fun x y rest st => ⟨_, _, _, binaryOp_cons st, fun _ =>
    same rfl rfl rfl rfl rfl rfl rfl ⟨_, rfl⟩⟩
  case exp => exact two rfl rfl fun x y rest st => ⟨_, _, _, expStep_cons (by decide) st, fun _ =>
    same rfl rfl rfl rfl rfl rfl rfl ⟨_, rfl⟩⟩
  case keccak256 => exact two rfl rfl fun x y rest st => ⟨_, _, _, keccak256Step_cons st, fun _ =>
    same rfl rfl rfl rfl rfl rfl rfl ⟨_, rfl⟩⟩
  case iszero => exact one rfl rfl fun x rest st => ⟨_, _, _, unaryOp_cons st, fun _ =>
    same rfl rfl rfl rfl rfl rfl rfl ⟨_, rfl⟩⟩
  case not => exact one rfl rfl fun x rest st => ⟨_, _, _, unaryOp_cons st, fun _ =>
    same rfl rfl rfl rfl rfl rfl rfl ⟨_, rfl⟩⟩
  case mload => exact one rfl rfl fun x rest st => ⟨_, _, _, mloadStep_cons st, fun _ =>
    same rfl rfl rfl rfl rfl rfl rfl ⟨_, rfl⟩⟩
  case calldataload => exact one rfl rfl fun x rest st => ⟨_, _, _, calldataloadStep_cons st,
    fun _ => same rfl rfl rfl rfl rfl rfl rfl ⟨_, rfl⟩⟩
  case sload =>
    refine one rfl rfl fun x rest st => ?_
    have paid := sloadStep_cons st
    obtain ⟨access, keys, acc⟩ := accessStorageKey_eq { evm with stack := ⟨rest, by
      have := evm.stack.property; rw [st, List.length_cons] at this; omega⟩ }
      evm.message.currentTarget (EthLib.Base.U256.toBeBytes x)
    simp only [acc] at paid
    refine ⟨_, _, _, paid, fun gas => ⟨⟨?_, ?_, rfl⟩, rfl, rfl, rfl, rfl, ⟨_, rfl⟩⟩⟩
    · exact setsStorage_of_readsAs ((TransactionState.ReadsAs.refl _).recordStorageRead _ _)
    · exact ⟨by simp, by simp, rfl, rfl, fun _ => rfl⟩
  case caller => exact zero rfl rfl
  case address => exact zero rfl rfl
  case callvalue => exact zero rfl rfl
  case calldatasize => exact zero rfl rfl

theorem opPoints_sound (h : At p evm) (inside : p.pc < CODE_SIZE) (room : p.stack.length < 1000)
    {op : Op} (decoded : Op.ofByte TARGET_FORK (codeByte p.pc) = some op) {next : List Point}
    (hn : opPoints p op = some next) : Goes evm next := by
  -- A frame that moved on, with the state, the substate, the message and the code of `evm`.
  have moved : ∀ {q : Point} {after : Frame}, q ∈ next → after.state = evm.state →
      after.substate = evm.substate → after.message = evm.message → after.running = evm.running →
      after.code = evm.code → after.validJumpDestinations = evm.validJumpDestinations →
      after.pc = q.pc → Fits q.stack after.stack.val →
      Reads evm after ∧ (after.running = false ∨ ∃ q ∈ next, At q after) :=
    fun mem state sub message running code dests pc stack =>
      ⟨.of_same state sub message, .inr ⟨_, mem, running.trans h.running, code.trans h.code,
        dests.trans h.dests, pc, stack⟩⟩
  unfold opPoints at hn
  split at hn
  · rename_i k hk
    split at hn
    · rename_i len
      cases hn
      exact takes_sound h inside room decoded hk len
    · cases hn
  split at hn
  -- STOP, JUMPDEST, POP, MSTORE
  · cases hn
    have s := h.step_eq inside decoded (run := stopStep) rfl
    exact .inr ⟨_, s, .of_same rfl rfl rfl, .inl rfl⟩
  · cases hn
    exact h.goes inside decoded rfl (jumpdestStep_eq evm) fun gas =>
      moved (List.mem_singleton.mpr rfl) rfl rfl rfl rfl rfl rfl (by simp only [h.pc]) h.stack
  · split at hn
    · rename_i o s hs
      cases hn
      obtain ⟨x, rest, st, fits⟩ := h.one (by rw [hs, List.length_cons]; omega)
      rw [hs] at fits
      exact h.goes inside decoded rfl (popStep_cons st) fun gas =>
        moved (List.mem_singleton.mpr rfl) rfl rfl rfl rfl rfl rfl (by simp only [h.pc]) fits
    · cases hn
  · split at hn
    · rename_i o o' s hs
      cases hn
      obtain ⟨x, y, rest, st, fits⟩ := h.two (by simp only [hs, List.length_cons]; omega)
      rw [hs] at fits
      exact h.goes inside decoded rfl (mstoreStep_cons st) fun gas =>
        moved (List.mem_singleton.mpr rfl) rfl rfl rfl rfl rfl rfl (by simp only [h.pc]) fits
    · cases hn
  -- PUSH, DUP, SWAP
  · rename_i k _
    split at hn
    · cases hn
    · rename_i fine
      cases hn
      have hk : k.val ≠ 0 ∧ p.pc + k.val < CODE_SIZE := by omega
      have word : pushData evm.code evm.pc k.val = BitVec.ofNat 256 (pushLit p.pc k.val) := by
        rw [h.code, h.pc, pushData_CODE, NatCode.pushData_ofNat _ _ _ _ hk.2]
        rfl
      have known : ∀ n, some (pushLit p.pc k.val) = some n →
          pushData evm.code evm.pc k.val = BitVec.ofNat 256 n := by
        intro n hn
        rw [word, Option.some.inj hn]
      exact h.goes inside decoded rfl (pushN_of_length_lt (h.room room)) fun gas =>
        moved (List.mem_singleton.mpr rfl) rfl rfl rfl rfl rfl rfl (by simp only [h.pc])
          ⟨known, h.stack⟩
  · split at hn
    · rename_i o ho
      cases hn
      obtain ⟨w, hw, known⟩ := h.stack.get _ ho
      exact h.goes inside decoded rfl (dupN_of_getElem? hw (h.room room)) fun gas =>
        moved (List.mem_singleton.mpr rfl) rfl rfl rfl rfl rfl rfl (by simp only [h.pc])
          ⟨known, h.stack⟩
    · cases hn
  · split at hn
    · rename_i top rest hs
      split at hn
      · rename_i o ho
        cases hn
        have fits := h.stack
        rw [hs] at fits
        match hw : evm.stack.val with
        | [] => rw [hw] at fits; exact fits.elim
        | t :: ws =>
          rw [hw] at fits
          obtain ⟨w, hw', known⟩ := fits.2.get _ ho
          exact h.goes inside decoded rfl (swapN_of_getElem? hw hw') fun gas =>
            moved (List.mem_singleton.mpr rfl) rfl rfl rfl rfl rfl rfl (by simp only [h.pc])
              ⟨known, fits.2.set _ fits.1⟩
      · cases hn
    · cases hn
  -- JUMP, JUMPI
  · split at hn
    · rename_i d s hs
      split at hn
      · rename_i hd
        cases hn
        have fits := h.stack
        rw [hs] at fits
        match hw : evm.stack.val with
        | [] => rw [hw] at fits; exact fits.elim
        | t :: ws =>
          rw [hw] at fits
          obtain rfl := fits.1 d rfl
          have valid : isValidJumpDest evm.validJumpDestinations (BitVec.ofNat 256 d).toNat =
              true := by
            rw [h.dests, dest_lt hd]
            exact valid_dest hd
          have s' := h.step_eq inside decoded (run := jumpStep) rfl
          by_cases short : evm.gas < 8
          · refine .inl ⟨.outOfGas, ?_⟩
            rw [s']
            simp only [jumpStep, popWord_of_cons hw, bind, Except.bind]
            rw [chargeGas_short (cost := OPCODE_JUMP) ?_ short]
            · rfl
            · rfl
          · have paid : GasMeter.charge evm.gas OPCODE_JUMP = .ok (evm.gas - 8) := by
              simp only [GasMeter.charge, OPCODE_JUMP, MID, short, ite_false]
            rw [jumpStep_of_isValidJumpDest hw paid valid] at s'
            exact .inr ⟨_, s', moved (List.mem_singleton.mpr rfl) rfl rfl rfl rfl rfl rfl
              (dest_lt hd) fits.2⟩
      · cases hn
    · cases hn
  · split at hn
    · rename_i d c s hs
      split at hn
      · rename_i hd
        cases hn
        have fits := h.stack
        rw [hs] at fits
        match hw : evm.stack.val with
        | [] | [_] => rw [hw] at fits; first | exact fits.elim | exact fits.2.elim
        | t :: c :: ws =>
          rw [hw] at fits
          obtain rfl := fits.1 d rfl
          have valid : isValidJumpDest evm.validJumpDestinations (BitVec.ofNat 256 d).toNat =
              true := by
            rw [h.dests, dest_lt hd]
            exact valid_dest hd
          by_cases zero : c = 0
          · rw [zero] at hw
            exact h.goes inside decoded rfl (jumpiStep_zero hw) fun gas =>
              moved (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)) rfl rfl rfl rfl rfl rfl
                (by simp only [h.pc]) fits.2.2
          · have s' := h.step_eq inside decoded (run := jumpiStep) rfl
            by_cases short : evm.gas < 10
            · refine .inl ⟨.outOfGas, ?_⟩
              rw [s']
              have pop1 := popWord_of_cons hw
              have pop2 := popWord_of_cons (evm := { evm with stack := ⟨c :: ws, by
                have bounded := evm.stack.property
                rw [hw, List.length_cons] at bounded
                omega⟩ }) (word := c) (rest := ws) rfl
              simp only [jumpiStep, pop1, bind, Except.bind]
              simp only [pop2]
              rw [chargeGas_short (cost := OPCODE_JUMPI) ?_ short]
              · rfl
              · rfl
            · have paid : GasMeter.charge evm.gas OPCODE_JUMPI = .ok (evm.gas - 10) := by
                simp only [GasMeter.charge, OPCODE_JUMPI, HIGH, short, ite_false]
              rw [jumpiStep_of_isValidJumpDest hw zero paid valid] at s'
              exact .inr ⟨_, s', moved (List.mem_cons_self ..) rfl rfl rfl rfl rfl rfl
                (dest_lt hd) fits.2.2⟩
      · cases hn
    · cases hn
  -- RETURN, REVERT
  · split at hn
    · rename_i o o' s hs
      cases hn
      obtain ⟨x, y, rest, st, -⟩ := h.two (by simp only [hs, List.length_cons]; omega)
      exact h.goes inside decoded rfl (returnStep_cons st) fun gas =>
        ⟨.of_same rfl rfl rfl, .inl rfl⟩
    · cases hn
  · split at hn
    · rename_i o o' s hs
      cases hn
      obtain ⟨x, y, rest, st, -⟩ := h.two (by simp only [hs, List.length_cons]; omega)
      have paid := revertStep_eq evm
      rw [returnStep_cons st] at paid
      have join : ∀ (r : Except EvmError Nat) (f : Nat → Frame) (g : Frame → Frame),
          (r.map f).map g = r.map (g ∘ f) := by
        intro r f g; cases r <;> rfl
      rw [join] at paid
      exact h.goes inside decoded (run := revertStep) rfl paid fun gas =>
        ⟨.of_same rfl rfl rfl, .inl rfl⟩
    · cases hn
  · cases hn

theorem pointStep_sound (h : At p evm) {next : List Point} (hn : pointStep p = some next) :
    Goes evm next := by
  unfold pointStep at hn
  split at hn
  · rename_i inside
    split at hn
    · rename_i op decoded
      exact opPoints_sound h inside.1 inside.2 decoded hn
    · cases hn
  · cases hn

end

/-! ## Closed sets of points -/

/-- From `evm` on, the code only reads, until it halts, whatever the runner of messages is. -/
def Quiet (evm : Frame) : Prop :=
  ∀ {bound : Nat} {runChild : MessageRunner TARGET_FORK Nat bound} {after : Frame},
    Reaches (StepBy TARGET_FORK bound runChild) evm after → Reads evm after ∧
      ∀ sender sent resume, after.running = true →
        step TARGET_FORK after ≠ .ok (.child sender sent resume)

/-- Each step from a point of `set` stays in `set`. -/
def closed (set : List Point) : Bool :=
  set.all fun p => match pointStep p with
    | some next => next.all set.elem
    | none => false

theorem closed_step {set : List Point} (h : closed set = true) {p : Point} (mem : p ∈ set) :
    ∃ next, pointStep p = some next ∧ ∀ q ∈ next, q ∈ set := by
  have := List.all_eq_true.mp h p mem
  split at this
  · rename_i next eq
    exact ⟨next, eq, fun q hq => List.elem_iff.mp (List.all_eq_true.mp this q hq)⟩
  · cases this

/-- A frame at a point of a closed set only reads. -/
theorem quiet_of_closed {set : List Point} (h : closed set = true) {p : Point} (mem : p ∈ set)
    {evm : Frame} (here : At p evm) : Quiet evm := by
  intro bound runChild after path
  have keeps : Reads evm after ∧ (after.running = false ∨ ∃ q ∈ set, At q after) := by
    refine path.invariant (R := fun after => Reads evm after ∧
      (after.running = false ∨ ∃ q ∈ set, At q after)) ?_ ⟨.refl _, .inr ⟨p, mem, here⟩⟩
    intro a b s ⟨reads, place⟩
    obtain ⟨q, hq, place⟩ := place.resolve_left (by rw [s.running]; exact fun g => by cases g)
    obtain ⟨next, eq, stays⟩ := closed_step h hq
    have goes := pointStep_sound place eq
    cases s with
    | step s =>
      cases s with
      | next _ ok =>
        rcases goes with ⟨e, failed⟩ | ⟨after, ok', reads', place'⟩
        · rw [ok] at failed; cases failed
        · rw [ok] at ok'
          cases ok'
          exact ⟨reads.trans reads', place'.imp_right fun ⟨r, hr, at'⟩ => ⟨r, stays r hr, at'⟩⟩
      | halt _ _ _ => exact ⟨reads.trans (.of_same rfl rfl rfl), .inl rfl⟩
    | child _ sent _ _ _ =>
      rcases goes with ⟨e, failed⟩ | ⟨after, ok', -⟩
      · rw [sent] at failed; cases failed
      · rw [sent] at ok'; cases ok'
    | childHalt _ sent _ _ _ _ =>
      rcases goes with ⟨e, failed⟩ | ⟨after, ok', -⟩
      · rw [sent] at failed; cases failed
      · rw [sent] at ok'; cases ok'
  refine ⟨keeps.1, fun sender sent resume running eq => ?_⟩
  obtain ⟨q, hq, place⟩ := keeps.2.resolve_left (by rw [running]; exact fun g => by cases g)
  obtain ⟨next, eq', -⟩ := closed_step h hq
  rcases pointStep_sound place eq' with ⟨e, failed⟩ | ⟨after, ok', -⟩
  · rw [eq] at failed; cases failed
  · rw [eq] at ok'; cases ok'

/-! ## The string getters -/

/-- All points that the points `todo` lead to, in at most `fuel` steps of the search. -/
def reachPoints : Nat → List Point → List Point → List Point
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | fuel + 1, p :: todo, seen =>
    if seen.elem p then reachPoints fuel todo seen
    else reachPoints fuel ((pointStep p).getD [] ++ todo) (p :: seen)

/-- Where the executor stops in a string getter whose string is not empty and may be long: at the
hash of the slot of the string. `slot` is the slot, and `ret` the return address. -/
def longPoint (pc slot ret : Nat) : Point :=
  ⟨pc, [some 0, some 32, some 128, none, none, some slot, some 96, some ret, none]⟩

/-- Where the executor stops in a string getter once the string is in memory. -/
def copiedPoint (pc ret : Nat) : Point :=
  ⟨pc, [none, none, none, none, none, some 96, some ret, none]⟩

/-- The points at which the executor stops, for `name()` and for `symbol()`. -/
def STRING_POINTS : List Point :=
  [longPoint 0x0554 0 0x00cc, copiedPoint 0x00d9 0x00cc,
   longPoint 0x0ba7 1 0x02f5, copiedPoint 0x0302 0x02f5]

/-- The points of the string getters from there on. -/
def POINTS : List Point := reachPoints 2000 STRING_POINTS []

set_option maxRecDepth 100000 in
theorem closed_POINTS : closed POINTS = true := by decide +kernel

/-- Whether a point is in the closed set. Irreducible, so that only the kernel computes the set. -/
@[irreducible] def readsOnly (p : Point) : Bool := POINTS.elem p

set_option maxRecDepth 100000 in
theorem stringPoints : STRING_POINTS.all readsOnly = true := by decide +kernel

theorem quiet_of_readsOnly {p : Point} (mem : readsOnly p = true) {evm : Frame} (here : At p evm) :
    Quiet evm := by
  unfold readsOnly at mem
  exact quiet_of_closed closed_POINTS (List.elem_iff.mp mem) here

theorem fits_known {ρ : Env} : ∀ s : List E, Fits (s.map E.known) (s.map (E.den ρ))
  | [] => trivial
  | e :: s => ⟨fun n h => by cases e <;> cases h; rfl, fits_known s⟩

/-- A frame that matches a symbolic one is at its point. -/
theorem Rel.at_point {ρ : Env} {a : A} {evm : Frame} (h : Rel ρ a evm) : At a.point evm where
  running := h.running
  code := h.code
  dests := h.dests
  pc := h.pc
  stack := by rw [h.stack]; exact fits_known _

end Weth9Verify.Proofs.Exec
