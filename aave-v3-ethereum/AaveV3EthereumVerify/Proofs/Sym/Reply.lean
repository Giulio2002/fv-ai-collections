import AaveV3EthereumVerify.Spec.Run
import EthLib.Execution.Proofs.Evm.Call.Run
import EthLib.Execution.Proofs.Evm.Call.Halts
import EthLib.Execution.Proofs.Evm.Call.Instructions
import EthLib.Execution.Proofs.Evm.Call.MemoryPaid
import EthLib.Execution.Proofs.Evm.Instructions.Return
import EthLib.Execution.Proofs.Evm.Precompiles
import EthLib.Base.Proofs.Except

/-!
# The size of a reply (`AaveV3EthereumVerify.Proofs.Sym.Reply`)

RETURN and REVERT read their bytes from memory, and no other instruction sets the output of a frame. A precompile
returns at most 1024 bytes, or its own input, which its caller read from memory. EthLib shows that all memory is
paid for (`Call/MemoryPaid.lean`). Below `2 ^ 256` gas this is less than `2 ^ 138` bytes.

So every reply has less than `2 ^ 138` bytes. The word that RETURNDATASIZE pushes is its true size, and sums of an
address and such a size do not wrap.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib
open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## Precompiles -/

/-- Gas below `2 ^ 256` pays for less than `2 ^ 138` bytes. -/
theorem size_lt_of_gas {size gas : Nat} (paid : memoryGasCost size ≤ gas) (h : gas < 2 ^ 256) :
    size < 2 ^ 138 := by
  refine Nat.lt_of_not_le fun big => ?_
  have h1 := memoryGasCost_mono big
  have h2 : 2 ^ 256 ≤ memoryGasCost (2 ^ 138) := by decide +kernel
  omega

open Precompiles in
/-- From Fusaka on, a precompile returns at most 1024 bytes, or no more than it gets. -/
theorem size_precompile_le (new : fork ≥ .fusaka) {address : Nat} {data out : ByteArray} {gas : Nat}
    (h : Precompiles.run fork address data gas = some (.ok out)) : out.size ≤ max 1024 data.size := by
  have active : isPrecompile fork address = true := by
    rw [← run_isSome_iff fork address data gas, h]; rfl
  have few : ∀ {k : Nat}, k ≤ 1024 → out.size = k → out.size ≤ max 1024 data.size := fun h1 h2 =>
    Nat.le_trans (h2 ▸ h1) (Nat.le_max_left ..)
  have key : ∀ {ε : Type} {r : Except ε ByteArray} {f : ε → PrecompileError},
      some (r.mapError f) = some (.ok out) → r = .ok out :=
    fun h => Base.mapError_ok_iff.mp (Option.some.inj h)
  have hmem := mem_addresses_of_isPrecompile active
  simp only [ADDRESSES, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    simp only [Precompiles.run, active, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h <;>
    replace h := key h
  · have size : out.size = (Ecrecover.compute data).size := by
      unfold Ecrecover.ecrecover at h
      split at h
      · cases h
      · rw [Except.ok.inj h]
    rcases Ecrecover.compute_size data with h | h
    · exact few (k := 0) (by decide) (size.trans h)
    · exact few (k := 32) (by decide) (size.trans h)
  · exact few (by decide) (Sha256.sha256_ok_size h)
  · exact few (k := 32) (by decide) (by rw [((Ripemd160.ripemd160_eq_ok_iff _ _ _).mp h).2, Ripemd160.output_size]; rfl)
  · rw [((Identity.identity_eq_ok_iff _ _ _).mp h).2]
    exact Nat.le_max_right ..
  · exact few ((Modexp.modexp_eq_ok_iff.mp h).1 new).2.2 (Modexp.modexp_ok_size h)
  · exact few (by decide) (AltBn128.ecadd_size h)
  · exact few (by decide) (AltBn128.ecmul_size h)
  · obtain ⟨b, rfl⟩ := AltBn128.ecpairing_ok h
    refine few (k := 32) (by decide) ?_
    cases b <;> rfl
  · exact few (by decide) (Blake2f.blake2f_ok_size h)
  · obtain ⟨_, _, _, _, rfl⟩ := (PointEvaluation.pointEvaluation_eq_ok_iff _ _ _).mp h
    refine few (k := 64) (by decide) ?_
    simp [PointEvaluation.successOutput, ByteArray.size]
  · exact few (by decide) (Bls12381.bls12G1Add_size h)
  · exact few (by decide) (Bls12381.bls12G1Msm_size h)
  · exact few (by decide) (Bls12381.bls12G2Add_size h)
  · exact few (by decide) (Bls12381.bls12G2Msm_size h)
  · obtain ⟨-, -, _, _, -, -, rfl⟩ := (Bls12381.bls12Pairing_eq_ok_iff _ _ _).mp h
    refine few (k := 32) (by decide) ?_
    simp [Bls12381.boolWord, ByteArray.size]
  · exact few (by decide) (Bls12381.bls12MapFpToG1_size h)
  · exact few (by decide) (Bls12381.bls12MapFp2ToG2_size h)
  · rcases P256Verify.p256Verify_ok h with rfl | rfl
    · exact few (k := 32) (by decide) (by simp [P256Verify.VALID, ByteArray.size])
    · exact few (k := 0) (by decide) rfl

/-! ## Steps -/

/-- The second frame has the output of the first one, or one that is no longer than its memory. -/
def OutKept (a b : Evm fork Meter) : Prop := b.output = a.output ∨ b.output.size ≤ b.memory.size

/-- What a step gives keeps the output or reads it from memory, and so does the frame that resumes. The calldata
of a message that it sends comes from memory too. -/
def ResultOut (evm : Evm fork Meter) : StepResult fork Meter → Prop
  | .next after => OutKept evm after
  | .child caller message resume => message.calldata.size ≤ caller.memory.size ∧ OutKept evm caller ∧
      ∀ child after, resume child = .ok after → OutKept evm after

omit [GasMeter Meter] in
theorem ResultOut.of_output_eq {a a' : Evm fork Meter} {r : StepResult fork Meter}
    (he : a'.output = a.output) (h : ResultOut a' r) : ResultOut a r := by
  cases r with
  | next after => exact h.imp_left (·.trans he)
  | child caller message resume =>
    exact ⟨h.1, h.2.1.imp_left (·.trans he), fun c x hr => (h.2.2 c x hr).imp_left (·.trans he)⟩

theorem size_read_le (memory : ByteArray) (start size : Nat) :
    (memoryReadBytes memory start size).size ≤ memory.size := by
  unfold memoryReadBytes
  split
  · exact Nat.zero_le _
  · rw [ByteArray.size_extract]
    omega

omit [GasMeter Meter] in
theorem output_popTopics {evm : Evm fork Meter} {n : Nat}
    {r : List Base.Hash32 × Evm fork Meter} (h : popTopics evm n = .ok r) :
    r.2.output = evm.output := by
  induction n generalizing evm r with
  | zero => cases h; rfl
  | succ k ih =>
    simp only [popTopics, popWord, bind_assoc, pure_bind] at h
    obtain ⟨_, _, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
    cases h
    have := ih h1
    exact this

set_option hygiene false in
/-- Unfold an instruction into its parts, split it, and look at the output of each frame it gives. -/
local macro "out_tac" : tactic => `(tactic| (
  simp only [binaryOp, unaryOp, ternaryOp, expStep, keccak256Step, popStep, pushN, dupN, swapN,
    dupnStep, swapnStep, exchangeStep, popWord, pushWord, chargeGas, chargeStateGas,
    refillStateGas, chargeGasAndMemory, readNumber, readFrame, advance, recordAccountRead,
    recordStorageRead,
    stopStep, jumpStep, jumpiStep, jumpdestStep, mloadStep, mstoreStep, mstore8Step, mcopyStep,
    calldataloadStep, copyToMemory, returndatacopyStep, haltWithOutput, returnStep, revertStep,
    blockhashStep, blobhashStep, balanceStep, extcodesizeStep, extcodecopyStep, extcodehashStep,
    accessAddress, accessStorageKey, TransactionState.getAccountCode, sloadStep, sstoreStep, tloadStep,
    tstoreStep,
    logStep, selfdestructStep, finishSelfdestruct, checkGas, bind_assoc, pure_bind] at h
  repeat' (first
    | (obtain ⟨_, _, h⟩ := Base.bind_ok_iff.mp h)
    | (rcases keepReads_eq_ok_halt h with h | ⟨_, hrest, _, rfl⟩)
    | split at h)
  all_goals first
    | (cases h; done)
    | (cases h; exact .inl rfl)
    | (exact .inr (Nat.zero_le _))
    | (cases h; exact .inr (size_read_le _ _ _))))

set_option hygiene false in
/-- Pick the instruction of an opcode from a table, for each opcode. -/
local macro "pick_tac " table:ident : tactic => `(tactic| (
  cases op <;> simp only [$table:ident, reduceCtorEq] at hf
  all_goals (try split at hf) <;> cases hf))

/-- No instruction but RETURN and REVERT sets the output. -/
theorem outKept_instruction {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hrun : instruction fork op = some f) {evm after : Evm fork Meter}
    (h : f evm = .ok after) : OutKept evm after := by
  apply instruction_cases hrun <;> intro hf
  · pick_tac stackOnlyStep
    all_goals out_tac
  · pick_tac controlFlowStep
    all_goals out_tac
  · pick_tac memoryDataStep
    all_goals out_tac
  · pick_tac returnOpStep
    all_goals out_tac
  · pick_tac environmentStep
    all_goals out_tac
  · pick_tac accountStep
    all_goals out_tac
  · pick_tac storageStep
    all_goals out_tac
  · pick_tac transientStorageStep
    all_goals out_tac
  · pick_tac logOpStep
    simp only [logStep, popWord, chargeGasAndMemory, chargeGas, advance, bind_assoc, pure_bind] at h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, hp, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · cases h
    · cases h
      have := output_popTopics hp
      exact .inl this
  · pick_tac selfdestructOpStep
    out_tac

/-! ## Calls and creations -/

set_option hygiene false in
/-- Unfold the end of a call or a creation, split it, and look at each result and resume. -/
local macro "out_msg_tac" : tactic => `(tactic| (
  simp only [pushWord, chargeGas, chargeStateGas, refillStateGas, advance, recordAccountRead,
    accessAddress, genericCall, skipCall, bind_assoc, pure_bind, map_bind, map_pure] at h
  repeat' (first
    | (obtain ⟨_, _, h⟩ := Base.bind_ok_iff.mp h)
    | (obtain ⟨_, _, h⟩ := Base.map_ok_iff.mp h)
    | (rcases keepReads_eq_ok_halt h with h | ⟨_, hrest, _, rfl⟩)
    | split at h)
  all_goals first
    | (cases h; done)
    | (cases h; exact .inl rfl)
    | (exact .inr (Nat.zero_le _))
    | (cases h; refine ⟨by first | exact Nat.zero_le _ | exact size_read_le _ _ _, .inl rfl, fun child after h => ?_⟩
       simp only [resumeCall, resumeCreate, incorporateChild, pushWord, refillStateGas, advance,
         bind_assoc, pure_bind] at h
       repeat' (first | (obtain ⟨_, _, h⟩ := Base.bind_ok_iff.mp h) | split at h)
       all_goals first | (cases h; done) | (cases h; exact .inl rfl))))

theorem output_accessDelegation {evm : Evm fork Meter} {address : Base.Address}
    {known : Nat} {r : Callee × Evm fork Meter} (h : accessDelegation evm address known = .ok r) :
    r.2.output = evm.output := by
  obtain ⟨_, _⟩ := r
  rcases accessDelegation_steps h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rfl
  · unfold recordAccountRead accessAddress
    split <;> rfl

theorem output_payCall {kind : CallKind} {call : CallOperands} {m x n : Nat}
    {evm : Evm fork Meter} {r : Nat × Evm fork Meter}
    (h : payCall kind call m x n evm = .ok r) : r.2.output = evm.output := by
  simp only [payCall_eq, chargeGas, chargeStateGas, bind_assoc, pure_bind] at h
  repeat' (first | (obtain ⟨_, _, h⟩ := Base.bind_ok_iff.mp h) | split at h)
  all_goals first | (cases h; done) | (cases h; rfl)

theorem resultOut_finishCall [LawfulGasMeter Meter] {kind : CallKind}
    {call : CallOperands} {callee : Callee} {s n e : Nat} {evm : Evm fork Meter}
    {result : StepResult fork Meter}
    (h : finishCall kind call callee s n e evm = .ok result) : ResultOut evm result := by
  simp only [finishCall, finishCallUsing, callMessage] at h
  out_msg_tac

theorem resultOut_callStep [LawfulGasMeter Meter] {kind : CallKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : callStep kind evm = .ok result) :
    ResultOut evm result := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  have err1 : e1.output = evm.output := by rw [popCallOperands_eq_ok h1]
  dsimp only at h
  split at h
  · obtain ⟨_, h, -⟩ := Base.bind_ok_iff.mp h
    cases h
  have err2 : (accessAddress e1 call.address).2.output = e1.output := by
    unfold accessAddress
    split <;> rfl
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok_halt h with h | ⟨e, hrest, he, rfl⟩
  · obtain ⟨p3, h3, h⟩ := Base.bind_ok_iff.mp h
    have err3 := output_accessDelegation h3
    rcases keepReads_eq_ok_halt h with h | ⟨e, hrest, he, rfl⟩
    · obtain ⟨p4, h4, h⟩ := Base.bind_ok_iff.mp h
      have err4 := output_payCall h4
      exact (resultOut_finishCall h).of_output_eq (err4.trans (err3.trans (err2.trans err1)))
    · exact .inr (Nat.zero_le _)
  · exact .inr (Nat.zero_le _)

theorem resultOut_launchCreate [LawfulGasMeter Meter] {evm : Evm fork Meter}
    {value : Base.U256} {initCode : ByteArray} {scheme : CreateScheme}
    {result : StepResult fork Meter}
    (h : launchCreate evm value initCode scheme = .ok result) : ResultOut evm result := by
  simp only [launchCreate, launchCreateUsing] at h
  out_msg_tac

omit [GasMeter Meter] in
theorem output_popWord {evm : Evm fork Meter} {r : Base.U256 × Evm fork Meter}
    (h : popWord evm = .ok r) : r.2.output = evm.output := by
  simp only [popWord] at h
  obtain ⟨_, _, h⟩ := Base.bind_ok_iff.mp h
  cases h
  rfl

omit [GasMeter Meter] in
theorem output_popScheme {kind : CreateKind} {evm : Evm fork Meter}
    {r : CreateScheme × Evm fork Meter} (h : kind.popScheme evm = .ok r) :
    r.2.output = evm.output := by
  unfold CreateKind.popScheme at h
  split at h
  · cases h
    rfl
  · obtain ⟨p, hp, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact output_popWord hp

theorem output_chargeGasAndMemory {evm after : Evm fork Meter} {cost : Nat}
    {ranges : List (Base.U256 × Base.U256)} (h : chargeGasAndMemory evm cost ranges = .ok after) :
    after.output = evm.output := by
  simp only [chargeGasAndMemory, chargeGas, bind_assoc, pure_bind] at h
  obtain ⟨_, _, h⟩ := Base.bind_ok_iff.mp h
  cases h
  rfl

theorem resultOut_createStep [LawfulGasMeter Meter] {kind : CreateKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : createStep kind evm = .ok result) :
    ResultOut evm result := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h⟩ := createStepUsing_steps h
  have err := (output_chargeGasAndMemory h5).trans ((output_popScheme h4).trans
    ((output_popWord h3).trans ((output_popWord h2).trans (output_popWord h1))))
  exact (resultOut_launchCreate (genericCreateUsing_eq_ok h).2.2).of_output_eq err

/-- Each step keeps the output or sets a short one, and a message that it sends has short calldata. -/
theorem resultOut_step [LawfulGasMeter Meter] {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : step fork evm = .ok result) : ResultOut evm result := by
  rcases step_eq_ok_iff.mp h with ⟨-, rfl⟩ | ⟨_, _, _, ⟨_, _, hrun, hr, rfl⟩ | ⟨_, -, hrun, h⟩⟩
  · exact .inl rfl
  · exact outKept_instruction hrun hr
  · rcases messageInstruction_eq_some hrun with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact resultOut_callStep h
    · exact resultOut_createStep h

/-! ## Runs and messages -/

/-- What a run keeps from aligned memory: the gas and the price of the memory do not grow together, and an output
that is new was paid for. -/
def Paid (a b : Evm fork Meter) : Prop := a.memory.size % 32 = 0 → b.memory.size % 32 = 0 ∧
  framePotential b ≤ framePotential a ∧ (b.output = a.output ∨ memoryGasCost b.output.size ≤ framePotential a)

theorem Paid.of_kept {a b : Evm fork Meter} (h : PotentialKept a b) (out : OutKept a b) : Paid a b := fun ha =>
  have p := h ha
  ⟨p.1, p.2, out.imp_right fun size => Nat.le_trans (memoryGasCost_mono size)
    (Nat.le_trans (memoryGasCost_le_framePotential b) p.2)⟩

theorem Paid.trans {a b c : Evm fork Meter} (h1 : Paid a b) (h2 : Paid b c) : Paid a c := fun ha =>
  have p := h1 ha
  have q := h2 p.1
  ⟨q.1, Nat.le_trans q.2.1 p.2.1, q.2.2.elim (fun h => p.2.2.elim (fun h' => .inl (h.trans h')) fun h' =>
    .inr (h ▸ h')) fun h => .inr (Nat.le_trans h p.2.1)⟩

theorem paid_step [LawfulGasMeter Meter] {evm : Evm fork Meter} {result : StepResult fork Meter}
    (running : evm.running = true) (h : step fork evm = .ok result) :
    StepResult.Keeps Paid ChildPotential evm result := by
  have kept := potentialKept_step running h
  have out := resultOut_step h
  cases result with
  | next after => exact .of_kept kept out
  | child caller message resume =>
    exact ⟨.of_kept kept.1 out.2.1, fun child after hres c => .of_kept (kept.2 child after hres c)
      (out.2.2 child after hres)⟩

theorem size_runPrecompile_le (new : fork ≥ .fusaka) {address : Nat} {evm after : Evm fork Meter}
    (h : runPrecompile fork address evm = some after) :
    after.output.size ≤ max 1024 evm.message.calldata.size := by
  rcases runPrecompile_eq_some_iff.mp h with ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, run, _, rfl⟩
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact size_precompile_le new run

omit [GasMeter Meter] in
theorem output_rollbackOnError [GasMeter Meter] {snapshot : TransactionState} {evm : Evm fork Meter} :
    (rollbackOnError snapshot evm).output = evm.output := by
  unfold rollbackOnError
  split <;> rfl

theorem size_depositCode_le {snapshot : TransactionState} {evm after : Evm fork Meter}
    (h : depositCode fork snapshot evm = .ok after) : after.output.size ≤ evm.output.size := by
  have or_empty : ∀ (c : Prop) [Decidable c],
      (if c then ByteArray.empty else evm.output).size ≤ evm.output.size := by
    intro c _
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  unfold depositCode at h
  dsimp only at h
  split at h
  · cases h; exact Nat.le_refl _
  split at h
  · cases h; exact or_empty _
  split at h
  · cases h; exact or_empty _
  split at h
  · cases h
    split
    · exact or_empty _
    · exact Nat.zero_le _
  split at h
  · cases h; exact or_empty _
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact Nat.le_refl _

/-- How a message ends: within its gas, and with at most `N` bytes of output, when `N` is large enough for its
calldata and for all the memory that its gas can buy. -/
def MessagePaid (message : Message fork) (_state : TransactionState) (_substate : Substate) (meter : Meter)
    (ended : Evm fork Meter) : Prop :=
  framePotential ended ≤ GasMeter.gasHeld meter ∧ ∀ N, 1024 ≤ N → message.calldata.size ≤ N →
    (∀ size, memoryGasCost size ≤ GasMeter.gasHeld meter → size ≤ N) → ended.output.size ≤ N

theorem messagePaid [LawfulGasMeter Meter] (new : fork ≥ .fusaka) (n : Nat) :
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate)
      (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        MessagePaid message state substate meter ended.val) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate)
      (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        MessagePaid message state substate meter ended.val) :=
  processMessage_frame_byKind
    (F := fun a b => a.memory.size % 32 = 0 → a.output = .empty → framePotential b ≤ framePotential a ∧
      ∀ N, 1024 ≤ N → a.message.calldata.size ≤ N → (∀ size, memoryGasCost size ≤ framePotential a → size ≤ N) →
        b.output.size ≤ N)
    (Mcall := MessagePaid) (Mcreate := MessagePaid)
    (fun runs _ h aligned empty => by
      have p := (rel_runFrame (R := Paid) (C := ChildPotential) (Inv := fun evm => evm.memory.size % 32 = 0)
        (fun _ ha => ⟨ha, Nat.le_refl _, .inl rfl⟩) Paid.trans (fun ha r => (r ha).1)
        (fun _ _ _ => .of_kept (potentialKept_exceptionalHalt rfl _) (.inr (Nat.zero_le _)))
        (fun _ running h => paid_step running h)
        (fun caller message lt ended _ hran => by
          have r := runs caller message lt ended hran
          rw [childRelByKind_self] at r
          have r := r.1
          rw [LawfulGasMeter.gasHeld_start] at r
          exact r) aligned h) aligned
      refine ⟨p.2.1, fun N _ _ all => ?_⟩
      rcases p.2.2 with h | h
      · rw [h, empty]
        exact Nat.zero_le _
      · exact all _ h)
    (fun _ _ _ _ empty => ⟨Nat.le_refl _, fun N _ _ _ => by
      show ByteArray.size _ ≤ _
      rw [empty]
      exact Nat.zero_le _⟩)
    (fun _ _ h _ _ => ⟨by
      have := gasHeld_runPrecompile_le h
      unfold framePotential
      rw [memory_runPrecompile h]
      omega, fun N h1 h2 _ => Nat.le_trans (size_runPrecompile_le new h) (Nat.max_le.mpr ⟨h1, h2⟩)⟩)
    (fun {_ state _ _ _ _ ended} _ frame => by
      have f := frame rfl rfl
      rw [framePotential_startFrame] at f
      refine ⟨Nat.le_trans ?_ f.1, by rw [output_rollbackOnError]; exact f.2⟩
      unfold rollbackOnError
      split
      · unfold framePotential
        dsimp only
        split
        · have := LawfulGasMeter.gasHeld_rollback ended.gas
          omega
        · exact Nat.le_refl _
      · exact Nat.le_refl _)
    (fun _ hm hd => ⟨Nat.le_trans (by
      have := gasHeld_depositCode_le hd
      unfold framePotential
      rw [memory_depositCode hd]
      omega) hm.1, fun N h1 h2 h3 => Nat.le_trans (size_depositCode_le hd) (hm.2 N h1 h2 h3)⟩) n

open AaveV3EthereumVerify.Spec in
/-- Every message that a frame sends, and every reply that it gets, has less than `2 ^ 138` bytes. -/
theorem size_call_lt {bound : Nat} (small : bound ≤ 2 ^ 256) {evm last : Frame} {calls : List OutCall}
    (path : Path (processRunner Spec.F bound) evm calls last) (aligned : evm.memory.size % 32 = 0)
    (paid : framePotential evm < 2 ^ 256) : ∀ oc ∈ calls,
      oc.message.calldata.size < 2 ^ 138 ∧ oc.ended.output.size < 2 ^ 138 := by
  have key : ∀ {evm caller : Frame} {message : Msg} {resume : Frame → Except EvmError Frame}
      {lt : message.gas < bound}
      {child : { child : Frame // GasMeter.gasHeld child.gas ≤ message.gas }}, evm.running = true →
      evm.memory.size % 32 = 0 → framePotential evm < 2 ^ 256 →
      step Spec.F evm = .ok (.child caller message resume) →
      processRunner Spec.F bound caller message lt = .ok child →
      (message.calldata.size < 2 ^ 138 ∧ child.1.output.size < 2 ^ 138) ∧ ChildPotential caller message child.1 := by
    intro evm caller message resume lt child running aligned paid sent ran
    have input : message.calldata.size < 2 ^ 138 := by
      have kept := ((potentialKept_step running sent).1 aligned).2
      exact Nat.lt_of_le_of_lt (resultOut_step sent).1 (size_lt_of_gas (Nat.le_trans
        (memoryGasCost_le_framePotential caller) kept) paid)
    have done : ∀ {ended : Frame}, MessagePaid message caller.state caller.substate.child
        (GasMeter.start message.gas message.reservoir) ended →
        (message.calldata.size < 2 ^ 138 ∧ ended.output.size < 2 ^ 138) ∧ ChildPotential caller message ended := by
      intro ended h
      unfold MessagePaid at h
      rw [LawfulGasMeter.gasHeld_start] at h
      have := h.2 (2 ^ 138 - 1) (by decide) (by omega) fun size cost => by
        have := size_lt_of_gas cost (Nat.lt_of_lt_of_le lt small)
        omega
      exact ⟨⟨input, by omega⟩, h.1⟩
    unfold processRunner at ran
    split at ran
    · exact done ((messagePaid (by decide) message.gas).1 message _ _ _ _ rfl child ran)
    · exact done ((messagePaid (by decide) message.gas).2 message _ _ _ _ rfl child ran)
  induction path with
  | here => intro _ h; cases h
  | own first _ ih =>
    cases first with
    | next running h =>
      have p := (potentialKept_step running h) aligned
      exact ih p.1 (Nat.lt_of_le_of_lt p.2 paid)
    | halt running h keep =>
      exact ih (potentialKept_exceptionalHalt rfl _ aligned).1
        (Nat.lt_of_le_of_lt (potentialKept_exceptionalHalt rfl _ aligned).2 paid)
  | call running sent _ ran resumed _ ih =>
    have k := key running aligned paid sent ran
    intro oc hoc
    rcases List.mem_cons.mp hoc with rfl | hoc
    · exact k.1
    · have p := (potentialKept_step running sent).2 _ _ resumed k.2 aligned
      exact ih p.1 (Nat.lt_of_le_of_lt p.2 paid) oc hoc
  | callHalt running sent _ ran _ _ =>
    intro oc hoc
    obtain rfl := List.mem_singleton.mp hoc
    exact (key running aligned paid sent ran).1

open AaveV3EthereumVerify.Spec in
/-- Every reply that a frame gets has less than `2 ^ 138` bytes. -/
theorem size_reply_lt {bound : Nat} (small : bound ≤ 2 ^ 256) {evm last : Frame} {calls : List OutCall}
    (path : Path (processRunner Spec.F bound) evm calls last) (aligned : evm.memory.size % 32 = 0)
    (paid : framePotential evm < 2 ^ 256) : ∀ oc ∈ calls, oc.ended.output.size < 2 ^ 138 :=
  fun oc hoc => (size_call_lt small path aligned paid oc hoc).2

end AaveV3EthereumVerify.Proofs.Sym
