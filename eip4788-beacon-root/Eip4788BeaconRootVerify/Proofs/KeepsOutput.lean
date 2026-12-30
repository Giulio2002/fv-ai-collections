import Eip4788BeaconRootVerify.Evm.Contract
import EthLib.Execution.Proofs.Evm.Call.BurnRun

/-!
# A step stops its frame, or keeps its output

EthLib's program logic says how a frame ends, and nothing about the frames before that. The system
hypotheses (`TransactionApart`, `CallApart`) are about every frame that a run reaches. This file has
the one fact about them that EthLib lacks: a frame has no output until it stops.

It holds for every instruction of Fusaka that sends no message, so it is no fact about one contract.
-/

namespace Eip4788BeaconRootVerify.Proofs.KeepsOutput

open EthLib
open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open Eip4788BeaconRootVerify.Evm

variable {evm after : Evm TARGET_FORK Nat}

/-- The step from `evm` to `after` stopped the frame, or kept its output. -/
def StopsOrKeeps (evm after : Evm TARGET_FORK Nat) : Prop :=
  after.running = false ∨ after.output = evm.output

/-! ## The parts of an instruction -/

theorem popWord_out {x : U256} (h : popWord evm = .ok (x, after)) : after.output = evm.output := by
  obtain ⟨⟨_, _⟩, -, h⟩ := Base.bind_ok_iff.mp h
  cases h; rfl

theorem pushWord_out {x : U256} (h : pushWord evm x = .ok after) : after.output = evm.output := by
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h; rfl

theorem chargeGas_out {n : Nat} (h : chargeGas evm n = .ok after) : after.output = evm.output := by
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h; rfl

theorem chargeStateGas_out {n : Nat} (h : chargeStateGas evm n = .ok after) :
    after.output = evm.output := by
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h; rfl

theorem chargeGasAndMemory_out {n : Nat} {ranges : List (U256 × U256)}
    (h : chargeGasAndMemory evm n ranges = .ok after) : after.output = evm.output := by
  obtain ⟨paid, hc, h⟩ := Base.bind_ok_iff.mp h
  cases h
  have : paid.output = evm.output := chargeGas_out hc
  exact this

theorem accessAddress_out (a : Address) : (accessAddress evm a).2.output = evm.output := by
  unfold accessAddress
  split <;> rfl

theorem accessStorageKey_out (a : Address) (k : Base.Bytes32) :
    (accessStorageKey evm a k).2.output = evm.output := by
  unfold accessStorageKey
  split <;> rfl

theorem popTopics_out {n : Nat} {topics : List Base.Hash32}
    (h : popTopics evm n = .ok (topics, after)) : after.output = evm.output := by
  induction n generalizing evm topics with
  | zero => cases h; rfl
  | succ k ih =>
    obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact (ih h2).trans (popWord_out h1)

/-! ## The instructions -/

/-- Take the first part off the run `h` of an instruction, and note that it keeps the output. -/
local macro "part" h:ident : tactic => `(tactic| first
  | (obtain ⟨⟨_, _⟩, h1, $h:ident⟩ := Base.bind_ok_iff.mp $h
     first
      | have := popWord_out h1
      | have := popTopics_out h1
     clear h1)
  | (obtain ⟨_, h1, $h:ident⟩ := Base.bind_ok_iff.mp $h
     first
      | have := pushWord_out h1
      | have := chargeGas_out h1
      | have := chargeGasAndMemory_out h1
     clear h1))

/-- Take the run `h` of an instruction apart, down to the frame after it, and chain the parts. -/
local macro "parts" h:ident : tactic => `(tactic| (
  repeat (first | part $h | split at $h:ident)
  all_goals first
    | (cases $h:ident; done)
    | (cases $h:ident
       refine .inr ?_
       simp only [advance, recordAccountRead, recordStorageRead, accessAddress_out,
         accessStorageKey_out] at *
       simp only [*])))

theorem readFrame_out {cost : Nat} {value : Evm TARGET_FORK Nat → U256}
    (h : readFrame cost value evm = .ok after) : StopsOrKeeps evm after := by parts h

theorem readNumber_out {cost : Nat} {value : Evm TARGET_FORK Nat → Nat}
    (h : readNumber cost value evm = .ok after) : StopsOrKeeps evm after :=
  readFrame_out (readFrame_of_readNumber h)

theorem unaryOp_out {cost : Nat} {f : U256 → U256} (h : unaryOp cost f evm = .ok after) :
    StopsOrKeeps evm after := by parts h

theorem binaryOp_out {cost : Nat} {f : U256 → U256 → U256} (h : binaryOp cost f evm = .ok after) :
    StopsOrKeeps evm after := by parts h

theorem ternaryOp_out {cost : Nat} {f : U256 → U256 → U256 → U256}
    (h : ternaryOp cost f evm = .ok after) : StopsOrKeeps evm after := by parts h

theorem popStep_out (h : popStep evm = .ok after) : StopsOrKeeps evm after := by parts h

theorem expStep_out (h : expStep TARGET_FORK evm = .ok after) : StopsOrKeeps evm after := by parts h

theorem keccak256Step_out (h : keccak256Step evm = .ok after) : StopsOrKeeps evm after := by parts h

theorem pushN_out {n : Fin 33} (h : pushN n evm = .ok after) : StopsOrKeeps evm after := by parts h

theorem dupN_out {n : Fin 16} (h : dupN n evm = .ok after) : StopsOrKeeps evm after := by
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  split at h
  · cases h
  · obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact .inr ((pushWord_out h2).trans (chargeGas_out h1))

theorem swapN_out {n : Fin 16} (h : swapN n evm = .ok after) : StopsOrKeeps evm after := by parts h

theorem jumpStep_out (h : jumpStep evm = .ok after) : StopsOrKeeps evm after := by
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
  have same : e2.output = evm.output := (chargeGas_out h2).trans (popWord_out h1)
  split at h <;> cases h
  exact .inr same

theorem jumpiStep_out (h : jumpiStep evm = .ok after) : StopsOrKeeps evm after := by
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  have same : e3.output = evm.output :=
    (chargeGas_out h3).trans ((popWord_out h2).trans (popWord_out h1))
  split at h
  · cases h
    exact .inr same
  · split at h <;> cases h
    exact .inr same

theorem jumpdestStep_out (h : jumpdestStep evm = .ok after) : StopsOrKeeps evm after := by parts h

theorem mloadStep_out (h : mloadStep evm = .ok after) : StopsOrKeeps evm after := by parts h

theorem mstoreStep_out (h : mstoreStep evm = .ok after) : StopsOrKeeps evm after := by parts h

theorem mstore8Step_out (h : mstore8Step evm = .ok after) : StopsOrKeeps evm after := by parts h

theorem mcopyStep_out (h : mcopyStep evm = .ok after) : StopsOrKeeps evm after := by parts h

theorem calldataloadStep_out (h : calldataloadStep evm = .ok after) : StopsOrKeeps evm after := by
  parts h

theorem copyToMemory_out {base : Nat} {source : ByteArray}
    (h : copyToMemory base source evm = .ok after) : StopsOrKeeps evm after := by parts h

theorem returndatacopyStep_out (h : returndatacopyStep evm = .ok after) :
    StopsOrKeeps evm after := by parts h

theorem blockhashStep_out (h : blockhashStep evm = .ok after) : StopsOrKeeps evm after := by parts h

theorem blobhashStep_out {hf : Fork.dencun ≤ TARGET_FORK} (h : blobhashStep hf evm = .ok after) :
    StopsOrKeeps evm after := by parts h

theorem balanceStep_out (h : balanceStep evm = .ok after) : StopsOrKeeps evm after := by parts h

theorem extcodesizeStep_out (h : extcodesizeStep evm = .ok after) : StopsOrKeeps evm after := by
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  have a1 := popWord_out h1
  have a2 := chargeGas_out h2
  have a3 := pushWord_out h3
  exact .inr (a3.trans (a2.trans a1))

theorem extcodecopyStep_out (h : extcodecopyStep evm = .ok after) : StopsOrKeeps evm after := by
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e5, h5, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := Base.bind_ok_iff.mp h
  cases h
  have a4 := (popWord_out h4).trans ((popWord_out h3).trans ((popWord_out h2).trans (popWord_out h1)))
  have a5 := chargeGasAndMemory_out h5
  exact .inr (a5.trans a4)

theorem extcodehashStep_out (h : extcodehashStep evm = .ok after) : StopsOrKeeps evm after := by
  parts h

theorem sloadStep_out (h : sloadStep evm = .ok after) : StopsOrKeeps evm after := by parts h

theorem tloadStep_out (h : tloadStep evm = .ok after) : StopsOrKeeps evm after := by parts h

theorem tstoreStep_out (h : tstoreStep evm = .ok after) : StopsOrKeeps evm after := by parts h

theorem logStep_out {n : Nat} (h : logStep n evm = .ok after) : StopsOrKeeps evm after := by parts h

/-- SSTORE sets the slot and keeps the output, or halts the frame. -/
theorem sstoreStep_out (h : sstoreStep evm = .ok after) : StopsOrKeeps evm after := by
  obtain ⟨-, k, e1, n, e2, h1, h2, -, h⟩ := sstoreStep_eq_ok h
  rcases h with ⟨e4, e5, st, h4, h5, -, -, rfl⟩ | ⟨e, -, rfl⟩
  · have a2 := (popWord_out h2).trans (popWord_out h1)
    have a3 := accessStorageKey_out (evm := e2) e2.message.currentTarget (U256.toBeBytes k)
    have a4 := chargeGas_out h4
    have a5 := chargeStateGas_out h5
    exact .inr (a5.trans (a4.trans (a3.trans a2)))
  · exact .inl rfl

/-- RETURN stops the frame. -/
theorem haltWithOutput_stops (h : haltWithOutput evm = .ok after) : after.running = false := by
  obtain ⟨⟨_, _⟩, _, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, _, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := Base.bind_ok_iff.mp h
  cases h; rfl

/-- REVERT stops the frame. -/
theorem revertStep_stops (h : revertStep evm = .ok after) : after.running = false := by
  obtain ⟨halted, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  have : halted.running = false := haltWithOutput_stops h1
  exact this

/-- SELFDESTRUCT stops the frame. -/
theorem selfdestructStep_stops (h : selfdestructStep TARGET_FORK evm = .ok after) :
    after.running = false := by
  unfold selfdestructStep at h
  split at h
  · cases h
  obtain ⟨⟨_, _⟩, _, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨_, _, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, _, h⟩ := Base.bind_ok_iff.mp h
    exact running_finishSelfdestruct h
  · rfl

/-! ## Every instruction -/

variable {op : Op} {run : Evm TARGET_FORK Nat → Except EvmError (Evm TARGET_FORK Nat)}

theorem stackOnly_out (hf : stackOnlyStep TARGET_FORK op = some run) (h : run evm = .ok after) :
    StopsOrKeeps evm after := by
  cases op <;> simp only [stackOnlyStep, reduceCtorEq] at hf <;> (try split at hf) <;>
    cases hf <;> first
    | exact absurd ‹Fork.glamsterdam ≤ TARGET_FORK› (by decide)
    | exact binaryOp_out h
    | exact unaryOp_out h
    | exact ternaryOp_out h
    | exact expStep_out h
    | exact keccak256Step_out h
    | exact popStep_out h
    | exact pushN_out h
    | exact dupN_out h
    | exact swapN_out h

theorem controlFlow_out (hf : controlFlowStep op = some run) (h : run evm = .ok after) :
    StopsOrKeeps evm after := by
  cases op <;> simp only [controlFlowStep, reduceCtorEq, Option.some.injEq] at hf <;> subst hf
  case stop => cases h; exact .inl rfl
  case jump => exact jumpStep_out h
  case jumpi => exact jumpiStep_out h
  case jumpdest => exact jumpdestStep_out h
  all_goals exact readFrame_out h

theorem memoryData_out (hf : memoryDataStep op = some run) (h : run evm = .ok after) :
    StopsOrKeeps evm after := by
  cases op <;> simp only [memoryDataStep, reduceCtorEq, Option.some.injEq] at hf <;> subst hf
  case mload => exact mloadStep_out h
  case mstore => exact mstoreStep_out h
  case mstore8 => exact mstore8Step_out h
  case mcopy => exact mcopyStep_out h
  case calldataload => exact calldataloadStep_out h
  case calldatacopy => exact copyToMemory_out h
  case codecopy => exact copyToMemory_out h
  case returndatacopy => exact returndatacopyStep_out h
  all_goals exact readFrame_out h

theorem returnOp_out (hf : returnOpStep TARGET_FORK op = some run) (h : run evm = .ok after) :
    StopsOrKeeps evm after := by
  cases op <;> simp only [returnOpStep, reduceCtorEq] at hf <;> (try split at hf) <;> cases hf
  · exact .inl (haltWithOutput_stops h)
  · exact .inl (revertStep_stops h)

theorem environment_out (hf : environmentStep TARGET_FORK op = some run)
    (h : run evm = .ok after) : StopsOrKeeps evm after := by
  cases op <;> simp only [environmentStep, reduceCtorEq] at hf <;> (try split at hf) <;>
    cases hf <;> first
    | exact readFrame_out h
    | exact readNumber_out h
    | exact blockhashStep_out h
    | exact blobhashStep_out h

theorem account_out (hf : accountStep TARGET_FORK op = some run) (h : run evm = .ok after) :
    StopsOrKeeps evm after := by
  cases op <;> simp only [accountStep, reduceCtorEq] at hf <;> (try split at hf) <;> cases hf
  case balance => exact balanceStep_out h
  case extcodesize => exact extcodesizeStep_out h
  case extcodecopy => exact extcodecopyStep_out h
  case extcodehash => exact extcodehashStep_out h
  case selfbalance =>
    exact readFrame_out (evm := recordAccountRead evm evm.message.currentTarget) h

theorem storage_out (hf : storageStep op = some run) (h : run evm = .ok after) :
    StopsOrKeeps evm after := by
  cases op <;> simp only [storageStep, reduceCtorEq] at hf <;> cases hf
  · exact sloadStep_out h
  · exact sstoreStep_out h

theorem transientStorage_out (hf : transientStorageStep TARGET_FORK op = some run)
    (h : run evm = .ok after) : StopsOrKeeps evm after := by
  cases op <;> simp only [transientStorageStep, reduceCtorEq] at hf <;> split at hf <;> cases hf
  · exact tloadStep_out h
  · exact tstoreStep_out h

theorem logOp_out (hf : logOpStep op = some run) (h : run evm = .ok after) :
    StopsOrKeeps evm after := by
  cases op <;> simp only [logOpStep, reduceCtorEq] at hf
  cases hf
  exact logStep_out h

theorem selfdestructOp_out (hf : selfdestructOpStep TARGET_FORK op = some run)
    (h : run evm = .ok after) : StopsOrKeeps evm after := by
  cases op <;> simp only [selfdestructOpStep, reduceCtorEq] at hf
  cases hf
  exact .inl (selfdestructStep_stops h)

/-- Every instruction that succeeds stops the frame, or keeps its output. -/
theorem instruction_out (hrun : instruction TARGET_FORK op = some run) (h : run evm = .ok after) :
    StopsOrKeeps evm after :=
  instruction_cases hrun (stackOnly_out · h) (controlFlow_out · h) (memoryData_out · h)
    (returnOp_out · h) (environment_out · h) (account_out · h) (storage_out · h)
    (transientStorage_out · h) (logOp_out · h) (selfdestructOp_out · h)

end Eip4788BeaconRootVerify.Proofs.KeepsOutput
