import Weth9Verify.Proofs.Exec.Step

/-!
# The opcodes that touch memory, storage, balances and logs (`Weth9Verify.Proofs.Exec.Effects`)

The second half of `Weth9Verify.Proofs.Exec.Step`: memory and hashes, the three halts, `SLOAD`,
`BALANCE`, `SSTORE` and `LOG`.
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

variable {ρ : Env} {a : A} {evm : Frame}

/-! ## Memory -/

theorem wordsOf_eq {o z i m : Nat} (h : wordsOf o z = some (i, m)) :
    o = 32 * i ∧ z = 32 * m ∧ o < 2 ^ 32 ∧ z < 2 ^ 32 := by
  unfold wordsOf at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    omega
  · cases h

theorem Rel.memory_size (h : Rel ρ a evm) : evm.memory.size = 32 * a.mem.length := by
  rw [h.memory, size_bytesOf, List.length_map]

/-- The growth of memory for an access to whole words. -/
theorem Rel.growth (h : Rel ρ a evm) {o z i m : Nat} (hw : wordsOf o z = some (i, m)) :
    extendMemory evm.memory.size [(BitVec.ofNat 256 o, BitVec.ofNat 256 z)] =
      { cost := growCost a.mem.length i m,
        expandBy := 32 * (grownTo a.mem.length i m - a.mem.length) } := by
  obtain ⟨rfl, rfl, ho, hz⟩ := wordsOf_eq hw
  rw [h.memory_size]
  exact extendMemory_words (Nat.lt_trans ho (by decide)) (Nat.lt_trans hz (by decide))

/-- The memory after that growth. -/
theorem Rel.grown (h : Rel ρ a evm) (i m : Nat) :
    memoryExtend evm.memory (32 * (grownTo a.mem.length i m - a.mem.length)) =
      bytesOf ((grow (.lit 0) a.mem i m).map (E.den ρ)) := by
  rw [h.memory, memoryExtend_bytesOf, map_grow, grow, List.length_map]
  rfl

theorem toNat_offset {o z i m : Nat} (hw : wordsOf o z = some (i, m)) :
    (BitVec.ofNat 256 o).toNat = 32 * i ∧ (BitVec.ofNat 256 z).toNat = 32 * m := by
  obtain ⟨rfl, rfl, ho, hz⟩ := wordsOf_eq hw
  constructor <;> rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  · exact Nat.lt_trans ho (by decide)
  · exact Nat.lt_trans hz (by decide)

theorem step_mload (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE)
    (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some .mload)
    {o i m : Nat} {s : List E} (hs : a.stack = .lit o :: s) (hw : wordsOf o 32 = some (i, m))
    {x : E} (hx : (grow (.lit 0) a.mem i 1)[i]? = some x) :
    Steps (3 + growCost a.mem.length i 1) evm
      (Moves ρ { a with pc := a.pc + 1, stack := x :: s, mem := grow (.lit 0) a.mem i 1 }
        false (storeOf evm.state) [] evm) := by
  have st : evm.stack.val = BitVec.ofNat 256 o :: s.map (E.den ρ) := by rw [h.stack, hs]; rfl
  obtain rfl : m = 1 := by have := (wordsOf_eq hw).2.1; omega
  have hg : extendMemory evm.memory.size [(BitVec.ofNat 256 o, 32)] = _ := h.growth hw
  have paid := mloadStep_cons st
  simp only [hg, h.grown, (toNat_offset hw).1] at paid
  refine h.paid inside decoded rfl rfl paid (Nat.le_refl _) fun gas => ⟨rfl, .of_same ?_ rfl rfl⟩
  have lt : i < ((grow (.lit 0) a.mem i 1).map (E.den ρ)).length := by
    rw [List.length_map]
    exact (List.getElem?_eq_some_iff.mp hx).1
  have word := loadWord_bytesOf lt
  rw [List.getElem_map, (List.getElem?_eq_some_iff.mp hx).2] at word
  exact { h with
    pc := by simp only [h.pc]
    stack := by simp only [List.map_cons, word]
    memory := rfl }

theorem step_mstore (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE)
    (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some .mstore)
    {o i m : Nat} {v : E} {s : List E} (hs : a.stack = .lit o :: v :: s)
    (hw : wordsOf o 32 = some (i, m)) :
    Steps (3 + growCost a.mem.length i 1) evm
      (Moves ρ { a with pc := a.pc + 1, stack := s, mem := (grow (.lit 0) a.mem i 1).set i v }
        false (storeOf evm.state) [] evm) := by
  have st : evm.stack.val = BitVec.ofNat 256 o :: v.den ρ :: s.map (E.den ρ) := by
    rw [h.stack, hs]; rfl
  obtain rfl : m = 1 := by have := (wordsOf_eq hw).2.1; omega
  have hg : extendMemory evm.memory.size [(BitVec.ofNat 256 o, 32)] = _ := h.growth hw
  have paid := mstoreStep_cons st
  simp only [hg, h.grown, (toNat_offset hw).1] at paid
  refine h.paid inside decoded rfl rfl paid (Nat.le_refl _) fun gas => ⟨rfl, .of_same ?_ rfl rfl⟩
  have lt : i < ((grow (.lit 0) a.mem i 1).map (E.den ρ)).length := by
    rw [List.length_map]
    have := le_length_grow (.lit 0 : E) a.mem (i := i) (n := 1) (by decide)
    omega
  exact { h with
    pc := by simp only [h.pc]
    stack := rfl
    memory := by simp only [memoryWrite_bytesOf _ lt, List.map_set] }

theorem growCost_zero {len i m : Nat} (h : i + m ≤ len) :
    growCost len i m = 0 ∧ grownTo len i m = len := by
  have same : grownTo len i m = len := by unfold grownTo; split <;> omega
  unfold growCost
  rw [same]
  omega

theorem step_keccak (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE)
    (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some .keccak256)
    {x y : E} {s m : List E} (hs : a.stack = .lit 0 :: .lit 64 :: s) (hm : a.mem = x :: y :: m) :
    Steps 42 evm (Moves ρ { a with pc := a.pc + 1, stack := .hash x y :: s }
      false (storeOf evm.state) [] evm) := by
  have st : evm.stack.val = BitVec.ofNat 256 0 :: BitVec.ofNat 256 64 :: s.map (E.den ρ) := by
    rw [h.stack, hs]; rfl
  have hw : wordsOf 0 64 = some (0, 2) := rfl
  have len : 0 + 2 ≤ a.mem.length := by rw [hm]; simp only [List.length_cons]; omega
  have hg := h.growth hw
  rw [(growCost_zero len).1, (growCost_zero len).2, Nat.sub_self, Nat.mul_zero] at hg
  have paid := keccak256Step_of_extendMemory_eq_zero st hg
  refine h.paid inside decoded rfl rfl paid (by decide) fun gas => ⟨rfl, .of_same ?_ rfl rfl⟩
  have data : memoryReadBytes evm.memory (BitVec.ofNat 256 0 : U256).toNat
      (BitVec.ofNat 256 64 : U256).toNat = wordBytes (x.den ρ) ++ wordBytes (y.den ρ) := by
    rw [(toNat_offset hw).1, (toNat_offset hw).2, h.memory,
      memoryReadBytes_bytesOf (by rw [List.length_map]; exact len), hm]
    simp [bytesOf]
  exact { h with
    pc := by simp only [h.pc]
    stack := by simp only [List.map_cons, data]; rfl }

/-! ## Halts -/

theorem step_stop (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE)
    (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some .stop) :
    Steps 0 evm (Halts none .empty evm) := by
  have s := h.step_eq inside decoded (run := stopStep) rfl
  exact .inr ⟨_, s, Nat.le_refl _, Nat.le_refl _,
    ⟨rfl, h.error, h.output, rfl, setsStorage_refl _, .refl _ _⟩⟩

theorem step_return (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE)
    (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some .«return»)
    {o z i m : Nat} {s : List E} (hs : a.stack = .lit o :: .lit z :: s)
    (hw : wordsOf o z = some (i, m)) (fits : i + m ≤ a.mem.length) :
    Steps 0 evm (Halts none (bytesOf (((a.mem.drop i).take m).map (E.den ρ))) evm) := by
  have st : evm.stack.val = BitVec.ofNat 256 o :: BitVec.ofNat 256 z :: s.map (E.den ρ) := by
    rw [h.stack, hs]; rfl
  have hg := h.growth hw
  rw [(growCost_zero fits).1, (growCost_zero fits).2, Nat.sub_self, Nat.mul_zero] at hg
  have paid := returnStep_cons st
  simp only [hg] at paid
  refine h.paid inside decoded rfl rfl paid (Nat.le_refl _) fun gas => ⟨rfl, ?_⟩
  refine ⟨rfl, h.error, ?_, rfl, setsStorage_refl _, .refl _ _⟩
  have none' : memoryExtend evm.memory 0 = evm.memory := by
    rw [h.memory]
    have := memoryExtend_bytesOf (a.mem.map (E.den ρ)) 0
    simpa using this
  simp only [none', (toNat_offset hw).1, (toNat_offset hw).2]
  rw [h.memory, memoryReadBytes_bytesOf (by rw [List.length_map]; exact fits), ← List.map_drop,
    ← List.map_take]

theorem step_revert (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE)
    (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some .revert)
    {o : Nat} {s : List E} (hs : a.stack = .lit o :: .lit 0 :: s) :
    Steps 0 evm (Halts (some .revert) .empty evm) := by
  have st : evm.stack.val = BitVec.ofNat 256 o :: 0 :: s.map (E.den ρ) := by
    rw [h.stack, hs]; rfl
  have hg : extendMemory evm.memory.size [(BitVec.ofNat 256 o, 0)] = ⟨0, 0⟩ := by
    simp [extendMemory]
  have paid := returnStep_cons st
  simp only [hg] at paid
  have paid' := revertStep_eq evm
  rw [paid] at paid'
  have join : ∀ (r : Except EvmError Nat) (f : Nat → Frame) (g : Frame → Frame),
      (r.map f).map g = r.map (g ∘ f) := by
    intro r f g; cases r <;> rfl
  rw [join] at paid'
  refine h.paid inside decoded (run := revertStep) rfl rfl paid' (Nat.le_refl _) fun gas => ⟨rfl, ?_⟩
  refine ⟨rfl, rfl, ?_, rfl, setsStorage_refl _, .refl _ _⟩
  show memoryReadBytes (memoryExtend evm.memory 0) (BitVec.ofNat 256 o).toNat
    (BitVec.toNat (0 : U256)) = .empty
  unfold memoryReadBytes
  exact ite_eq_left rfl

/-! ## Reads of the state -/

/-- A new unknown changes nothing in a frame that does not use it. -/
theorem Rel.bind (h : Rel ρ a evm) (ok : a.ok = true) (v : U256) : Rel (ρ.bind a.n v) a evm := by
  simp only [A.ok, Bool.and_eq_true] at ok
  obtain ⟨⟨stack, mem⟩, facts⟩ := ok
  exact { h with
    stack := by rw [map_den_bind stack]; exact h.stack
    memory := by rw [map_den_bind mem]; exact h.memory
    facts := fun f hf => by
      rw [E.den_bind (List.all_eq_true.mp facts f hf)]
      exact h.facts f hf }

theorem accessStorageKey_eq (evm : Frame) (address : Address) (key : EthLib.Base.Bytes32) :
    ∃ access keys, accessStorageKey evm address key =
      (access, { evm with substate := { evm.substate with accessedStorageKeys := keys } }) :=
  ⟨_, _, rfl⟩

theorem accessAddress_eq (evm : Frame) (address : Address) :
    ∃ access addresses, accessAddress evm address =
      (access, { evm with substate := { evm.substate with accessedAddresses := addresses } }) :=
  ⟨_, _, rfl⟩

theorem sloadCost_fusaka (access : AccessKind) : sloadCost TARGET_FORK access ≤ 2100 := by
  cases access <;> decide

theorem balanceCost_fusaka (access : AccessKind) : balanceCost TARGET_FORK access ≤ 2600 := by
  cases access <;> decide

theorem step_sload (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE) (ok : a.ok = true)
    (target : ρ.msg.currentTarget = WETH)
    (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some .sload)
    {slot x : E} {s : List E} (hs : a.stack = slot :: s) {v : U256}
    (hv : storeOf evm.state (slot.den ρ) = v) (hx : x.den (ρ.bind a.n v) = v) :
    Steps 2100 evm (Moves (ρ.bind a.n v)
      { a with pc := a.pc + 1, stack := x :: s, n := a.n + 1 }
      false (storeOf evm.state) [] evm) := by
  have st : evm.stack.val = slot.den ρ :: s.map (E.den ρ) := by rw [h.stack, hs]; rfl
  have h' := h.bind ok v
  have st' : evm.stack.val = slot.den (ρ.bind a.n v) :: s.map (E.den (ρ.bind a.n v)) := by
    rw [h'.stack, hs]; rfl
  have tail : s.map (E.den ρ) = s.map (E.den (ρ.bind a.n v)) := by
    rw [st] at st'
    exact (List.cons.inj st').2
  have paid := sloadStep_cons st
  obtain ⟨access, keys, acc⟩ := accessStorageKey_eq { evm with stack := ⟨s.map (E.den ρ), by
    have := evm.stack.property; rw [st, List.length_cons] at this; omega⟩ }
    evm.message.currentTarget (EthLib.Base.U256.toBeBytes (slot.den ρ))
  simp only [acc] at paid
  refine h.paid inside decoded rfl rfl paid (sloadCost_fusaka access) fun gas => ⟨rfl, ?_⟩
  have word : evm.state.getStorage evm.message.currentTarget
      (EthLib.Base.U256.toBeBytes (slot.den ρ)) = v := by
    rw [h.message, target, ← hv]; rfl
  refine ⟨?_, ?_, ?_⟩
  · exact { h' with
      pc := by simp only [h.pc]
      stack := by simp only [List.map_cons, hx, word, tail] }
  · exact setsStorage_of_readsAs ((TransactionState.ReadsAs.refl _).recordStorageRead _ _)
  · exact ⟨by simp, by simp, rfl, rfl, fun _ => rfl⟩

theorem step_balance (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE) (ok : a.ok = true)
    (target : ρ.msg.currentTarget = WETH)
    (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some .balance)
    {s : List E} (hs : a.stack = .self :: s) :
    Steps 2600 evm (Moves (ρ.bind a.n (evm.state.getAccount WETH).balance)
      { a with pc := a.pc + 1, stack := .var a.n :: s, n := a.n + 1 }
      false (storeOf evm.state) [] evm) := by
  have st : evm.stack.val = WETH.toU256 :: s.map (E.den ρ) := by
    rw [h.stack, hs, List.map_cons, E.den, target]
  have h' := h.bind ok (evm.state.getAccount WETH).balance
  have st' : evm.stack.val = E.den (ρ.bind a.n (evm.state.getAccount WETH).balance) .self ::
      s.map (E.den (ρ.bind a.n (evm.state.getAccount WETH).balance)) := by
    rw [h'.stack, hs]; rfl
  have tail : s.map (E.den ρ) =
      s.map (E.den (ρ.bind a.n (evm.state.getAccount WETH).balance)) := by
    rw [st] at st'
    exact (List.cons.inj st').2
  have paid := balanceStep_cons st
  obtain ⟨access, addresses, acc⟩ := accessAddress_eq { evm with stack := ⟨s.map (E.den ρ), by
    have := evm.stack.property; rw [st, List.length_cons] at this; omega⟩ }
    (toAddressMasked WETH.toU256)
  simp only [acc] at paid
  refine h.paid inside decoded rfl rfl paid (balanceCost_fusaka access) fun gas => ⟨rfl, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · exact { h' with
      pc := by simp only [h.pc]
      stack := by
        simp only [List.map_cons, E.den_bind_self, EthLib.Base.toAddressMasked_toU256, tail] }
  · exact setsStorage_of_readsAs ((TransactionState.ReadsAs.refl _).recordAccountRead _)
  · exact ⟨by simp, by simp, rfl, rfl, fun _ => rfl⟩

end Weth9Verify.Proofs.Exec
