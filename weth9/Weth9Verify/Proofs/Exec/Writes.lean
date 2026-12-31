import Weth9Verify.Proofs.Exec.Effects

/-!
# `SSTORE` and `LOG` (`Weth9Verify.Proofs.Exec.Writes`)

These two opcodes can also fail in a static frame. `SSTORE` can fail in one more way: EthLib's state
has no account at the address that runs. Then the whole run aborts.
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

/-! ## SSTORE -/

/-- EthLib's write of a slot of WETH9 is the write of the specification. -/
theorem setsStorage_setStorage {s t : TransactionState} {key new : U256}
    (h : s.setStorage WETH (EthLib.Base.U256.toBeBytes key) new = .ok t) :
    SetsStorage ((storeOf s).set key new) s t := by
  refine ⟨⟨fun slot => ?_, fun other k hne => ?_, fun other => ?_, fun codeHash => ?_⟩,
    fun other k => ?_⟩
  · unfold Store.set
    split
    · rename_i same
      rw [same]
      exact TransactionState.getStorage_setStorage_self h
    · rename_i hne
      exact TransactionState.getStorage_setStorage_of_ne h
        (.inr fun same => hne (EthLib.Base.U256.toBeBytes_inj same))
  · exact TransactionState.getStorage_setStorage_of_ne h (.inl hne)
  · exact TransactionState.getAccountOptional_setStorage h
  · exact TransactionState.getCode_setStorage h codeHash
  · exact TransactionState.getTransientStorage_setStorage h other k

/-- A write that succeeds has an account to write to. -/
theorem account_of_setStorage {s t : TransactionState} {who : Address} {key : EthLib.Base.Bytes32}
    {new : U256} (h : (s.setStorage who key new).mapError EvmError.state = .ok t) :
    s.getAccountOptional who ≠ none := by
  intro missing
  rw [(TransactionState.setStorage_eq_error_iff _ _ _ _ _).mpr ⟨missing, rfl⟩] at h
  cases h

/-- The step of SSTORE fails, for one of three reasons, or it writes the slot. -/
theorem step_sstore (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE)
    (target : ρ.msg.currentTarget = WETH)
    (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some .sstore)
    {slot value : E} {s : List E} (hs : a.stack = slot :: value :: s) :
    (StepFails (step TARGET_FORK evm) ∧ (evm.gas < 22100 ∨ evm.message.isStatic = true ∨
      evm.state.getAccountOptional WETH = none)) ∨
    (evm.message.isStatic = false ∧ ∃ after, step TARGET_FORK evm = .ok (.next after) ∧
      after.gas ≤ evm.gas ∧ evm.gas ≤ after.gas + 22100 ∧
      Moves ρ { a with pc := a.pc + 1, stack := s } true
        ((storeOf evm.state).set (slot.den ρ) (value.den ρ)) [] evm after) := by
  have st : evm.stack.val = slot.den ρ :: value.den ρ :: s.map (E.den ρ) := by
    rw [h.stack, hs]; rfl
  have who : evm.message.currentTarget = WETH := by rw [h.message]; exact target
  have s' := h.step_eq inside decoded (run := sstoreStep) rfl
  -- The price of the write.
  let cost := sstoreTotalCost TARGET_FORK
    (evm.state.getStorageOriginal evm.message.currentTarget
      (EthLib.Base.U256.toBeBytes (slot.den ρ)))
    (evm.state.getStorage evm.message.currentTarget (EthLib.Base.U256.toBeBytes (slot.den ρ)))
    (value.den ρ)
    (AccessKind.of (EthLib.Base.U256.toBeBytes (slot.den ρ))
      (evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅))
  have le : cost ≤ 22100 := by
    have := sstoreTotalCost_le (fork := TARGET_FORK) (by decide)
      (evm.state.getStorageOriginal evm.message.currentTarget
        (EthLib.Base.U256.toBeBytes (slot.den ρ)))
      (evm.state.getStorage evm.message.currentTarget
        (EthLib.Base.U256.toBeBytes (slot.den ρ))) (value.den ρ)
      (AccessKind.of (EthLib.Base.U256.toBeBytes (slot.den ρ))
        (evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅))
    rw [storageGasScale_of_lt (by decide), Nat.mul_one] at this
    exact this
  by_cases good : CALL_STIPEND < evm.gas ∧ cost ≤ evm.gas ∧ evm.message.isStatic = false ∧
      evm.state.getAccountOptional evm.message.currentTarget ≠ none
  · obtain ⟨stipend, paid, dynamic, account⟩ := good
    obtain ⟨written, hw⟩ := TransactionState.exists_setStorage
      (tx := evm.state.recordStorageRead evm.message.currentTarget
        (EthLib.Base.U256.toBeBytes (slot.den ρ))) (address := evm.message.currentTarget)
      (EthLib.Base.U256.toBeBytes (slot.den ρ)) (value.den ρ)
      (Option.isSome_iff_ne_none.mpr account)
    obtain ⟨after, ok, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ :=
      sstoreStep_eq (by decide) st dynamic stipend paid hw
    refine .inr ⟨dynamic, after, by rw [s', ok]; rfl, by omega, ?_, ?_, ?_, ?_⟩
    · have same : after.gas = evm.gas - cost := h7
      omega
    · exact {
        running := h8.trans h.running
        error := h9.trans h.error
        output := h10.trans h.output
        code := h1.trans h.code
        dests := h2.trans h.dests
        message := h3.trans h.message
        pc := by rw [h4, h.pc]
        stack := h5
        memory := h6.trans h.memory
        facts := h.facts }
    · rw [h11]
      rw [who] at hw
      have write := setsStorage_setStorage hw
      exact SetsStorage.trans (setsStorage_of_readsAs
        ((TransactionState.ReadsAs.refl evm.state).recordStorageRead _ _)) write
    · rw [h12]
      exact ⟨by simp, by simp, rfl, rfl, fun hw => by cases hw⟩
  · have fails : StepFails (step TARGET_FORK evm) := by
      rw [s']
      cases ok : sstoreStep evm with
      | error e => exact .inl ⟨e, rfl⟩
      | ok after =>
        refine .inr ⟨after, rfl, ?_⟩
        obtain ⟨-, word, e1, new, e2, h1, h2, h3, h4⟩ := sstoreStep_eq_ok ok
        have pop1 := popWord_of_cons st
        rw [pop1] at h1
        cases h1
        rw [popWord_of_cons (word := value.den ρ) (rest := s.map (E.den ρ)) rfl] at h2
        cases h2
        rcases h4 with ⟨e4, e5, state, pay, pay', dynamic, set, -⟩ | ⟨e, -, rfl⟩
        · refine (good ⟨?_, ?_, ?_, ?_⟩).elim
          · simp only [GasMeter.gasLeft, not_and, Nat.not_le] at h3
            exact h3 (by decide)
          · have := (chargeGas_eq_ok_iff.mp pay).1
            show sstoreTotalCost _ _ _ _ _ ≤ _
            rw [sstoreTotalCost_of_lt (by decide)]
            exact this
          · obtain ⟨-, rfl⟩ := chargeGas_eq_ok_iff.mp pay
            unfold chargeStateGas at pay'
            obtain ⟨gas, -, pay'⟩ := EthLib.Base.bind_ok_iff.mp pay'
            cases pay'
            exact dynamic
          · obtain ⟨-, rfl⟩ := chargeGas_eq_ok_iff.mp pay
            unfold chargeStateGas at pay'
            obtain ⟨gas, -, pay'⟩ := EthLib.Base.bind_ok_iff.mp pay'
            cases pay'
            have account := account_of_setStorage set
            exact account
        · exact ⟨rfl, by simp [exceptionalHalt], rfl⟩
    refine .inl ⟨fails, ?_⟩
    have stipend : CALL_STIPEND = 2300 := rfl
    by_cases short : evm.gas < 22100
    · exact .inl short
    by_cases static : evm.message.isStatic = true
    · exact .inr (.inl static)
    refine .inr (.inr ?_)
    rw [← who]
    exact Classical.byContradiction fun account =>
      good ⟨by omega, by omega, by simpa using static, account⟩

/-! ## LOG -/

/-- The log that WETH9 emits for these symbolic topics and data. -/
def logOf (ρ : Env) (topics data : List E) : Log :=
  { address := WETH
    topics := topics.map fun t => EthLib.Base.U256.toBeBytes (t.den ρ)
    data := bytesOf (data.map (E.den ρ)) }

/-- The step of LOG fails, for one of two reasons, or it adds the log. -/
theorem step_log (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE)
    (target : ρ.msg.currentTarget = WETH) {k : Fin 5}
    (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some (.log k))
    {o z i m : Nat} {s : List E} (hs : a.stack = .lit o :: .lit z :: s)
    (hw : wordsOf o z = some (i, m)) (fits : i + m ≤ a.mem.length) (hk : k.val ≤ s.length) :
    (StepFails (step TARGET_FORK evm) ∧
      (evm.gas < 375 + 8 * z + 375 * k.val ∨ evm.message.isStatic = true)) ∨
    (evm.message.isStatic = false ∧ ∃ after, step TARGET_FORK evm = .ok (.next after) ∧
      after.gas ≤ evm.gas ∧ evm.gas ≤ after.gas + (375 + 8 * z + 375 * k.val) ∧
      Moves ρ { a with pc := a.pc + 1, stack := s.drop k.val } false (storeOf evm.state)
        [logOf ρ (s.take k.val) ((a.mem.drop i).take m)] evm after) := by
  have st : evm.stack.val = BitVec.ofNat 256 o :: BitVec.ofNat 256 z ::
      ((s.take k.val).map (E.den ρ) ++ (s.drop k.val).map (E.den ρ)) := by
    rw [h.stack, hs, ← List.map_append, List.take_append_drop]; rfl
  have who : evm.message.currentTarget = WETH := by rw [h.message]; exact target
  have len : ((s.take k.val).map (E.den ρ)).length = k.val := by
    rw [List.length_map, List.length_take, Nat.min_eq_left hk]
  have s' := h.step_eq inside decoded (run := logStep k.val) rfl
  have hg := h.growth hw
  rw [(growCost_zero fits).1, (growCost_zero fits).2, Nat.sub_self, Nat.mul_zero] at hg
  have run := logStep_cons st
  rw [len] at run
  simp only [hg, Nat.add_zero] at run
  have price : logCost k.val (BitVec.ofNat 256 z) = 375 + 8 * z + 375 * k.val := by
    obtain ⟨-, rfl, -, hz⟩ := wordsOf_eq hw
    unfold logCost
    rw [(toNat_offset hw).2]
    rfl
  rw [price] at run
  by_cases short : evm.gas < 375 + 8 * z + 375 * k.val
  · refine .inl ⟨.inl ⟨.outOfGas, ?_⟩, .inl short⟩
    rw [s', run]
    simp only [GasMeter.charge, short, ite_true]
    rfl
  · have paid : GasMeter.charge evm.gas (375 + 8 * z + 375 * k.val) =
        .ok (evm.gas - (375 + 8 * z + 375 * k.val)) := by
      simp only [GasMeter.charge, short, ite_false]
    rw [paid] at run
    by_cases static : evm.message.isStatic = true
    · refine .inl ⟨.inl ⟨.writeInStaticContext, ?_⟩, .inr static⟩
      rw [s', run]
      simp only [bind, Except.bind, static, ite_true]
      rfl
    · refine .inr ⟨by simpa using static, ?_⟩
      simp only [bind, Except.bind, static] at run
      refine ⟨_, by rw [s', run]; rfl, Nat.sub_le _ _, ?_, ?_⟩
      · show evm.gas ≤ evm.gas - (375 + 8 * z + 375 * k.val) + (375 + 8 * z + 375 * k.val)
        omega
      · have none' : memoryExtend evm.memory 0 = evm.memory := by
          rw [h.memory]
          have := memoryExtend_bytesOf (a.mem.map (E.den ρ)) 0
          simpa using this
        have data : memoryReadBytes (memoryExtend evm.memory 0) (BitVec.ofNat 256 o : U256).toNat
            (BitVec.ofNat 256 z : U256).toNat =
              bytesOf (((a.mem.drop i).take m).map (E.den ρ)) := by
          rw [none', (toNat_offset hw).1, (toNat_offset hw).2, h.memory,
            memoryReadBytes_bytesOf (by rw [List.length_map]; exact fits), ← List.map_drop,
            ← List.map_take]
        have same : (⟨evm.message.currentTarget,
            ((s.take k.val).map (E.den ρ)).map EthLib.Base.U256.toBeBytes,
            memoryReadBytes (memoryExtend evm.memory 0) (BitVec.ofNat 256 o : U256).toNat
              (BitVec.ofNat 256 z : U256).toNat⟩ : Log) =
              logOf ρ (s.take k.val) ((a.mem.drop i).take m) := by
          rw [data, who, List.map_map]
          rfl
        refine ⟨?_, setsStorage_refl _, ?_⟩
        · exact { h with
            pc := by simp only [h.pc]
            stack := rfl
            memory := none'.trans h.memory }
        · exact ⟨by simp only [same, Array.push_eq_append], by
            simp only [same, Array.push_eq_append], rfl, rfl, fun _ => rfl⟩

end Weth9Verify.Proofs.Exec
