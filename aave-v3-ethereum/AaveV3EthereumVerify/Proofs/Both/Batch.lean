import AaveV3EthereumVerify.Proofs.Both.Link
import AaveV3EthereumVerify.Proofs.Pool.Calls

/-!
# The elements of a batch (`AaveV3EthereumVerify.Proofs.Both.Batch`)
-/

namespace AaveV3EthereumVerify.Proofs.Both

open EthLib.Base (Fork U256 Address toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.System
open AaveV3EthereumVerify.Proofs.Sym AaveV3EthereumVerify.Proofs.Pool

variable {M : Msg} {log0 : Array Log}

/-- All calls of a batch go to the own account, by DELEGATECALL. -/
def ToSelf (M : Msg) (calls : List OutCall) : Prop := ∀ c ∈ calls, ∃ input, c.Sends M .delegatecall M.currentTarget input

/-- The path sends a DELEGATECALL to the own account. -/
def toSelf (k : Know) (kind : CallKind) (dest : W) (_ : List Piece) : Bool :=
  (match kind with | .delegatecall => true | _ => false) && dest.like k.facts this

theorem toSelf_passes : allPass { call := toSelf } nothingHeld [MULTICALL] = true := by decide +kernel

theorem calls_to_self {state : TransactionState} {substate : Substate} {calls : List OutCall} {evm : Frame}
    (call : CallOf Code.AavePoolEthImpl.CODE M) (has : HasSelector M.calldata MULTICALL)
    (visits : Visits M state substate calls evm) : ToSelf M calls := by
  obtain ⟨entry, entrySubstate, entered, path⟩ := visits
  refine (good_of_tests call nothingHeld (flag := none) (S := { slot := 0, start := .of entry M.currentTarget, inv := ToSelf M })
    (Q := calling (ToSelf M)) (P := { call := toSelf }) ?_ rfl (fun _ h => nomatch h) (fun _ _ _ h => nomatch h)
    (fun _ _ _ => trivial) (fun _ _ h => nomatch h) (passes_of_all toSelf_passes ⟨_, List.mem_cons_self, has⟩) path).sent
  exact {
    slot := rfl
    sstore := fun _ _ _ _ _ _ _ inv => ⟨fun _ _ _ _ => trivial, fun _ _ => inv⟩
    tstore := fun _ _ _ _ _ _ _ inv => ⟨fun _ _ _ _ => trivial, fun _ _ => inv⟩
    call := fun k kind dest input e c oc h known inv sends is kept => by
      have now : ToSelf M (c.done ++ [oc]) := fun c' hc => by
        rcases List.mem_append.mp hc with hc | hc
        · exact inv c' hc
        rw [List.mem_singleton.mp hc]
        have h := Bool.and_eq_true_iff.mp h
        rw [W.like_sound known.facts h.2, show toAddressMasked (this.eval M e) = M.currentTarget from
          EthLib.Base.toAddressMasked_toU256 _] at sends
        have kind_eq : kind = .delegatecall := by
          have := h.1
          cases kind <;> first | rfl | cases this
        rw [kind_eq] at sends
        exact ⟨_, sends⟩
      exact ⟨now, fun _ _ => now⟩ }

theorem pool_batch : System.pool_batch := by
  intro M state substate calls evm call at_ has visits c hc holds
  obtain ⟨input, sends⟩ := calls_to_self call has visits c hc
  obtain ⟨entry, entrySubstate, entered, path⟩ := visits
  have gas := (completed_of_path path c hc (by rw [sends.target]; nofun)).1
  have small := (size_call_lt (Nat.le_of_lt call.gas) path rfl (by rw [framePotential_startFrame]; exact call.gas) c hc).1
  rw [sends.calldata] at small
  rw [at_] at sends
  refine ⟨callOf_of_sends sends holds (by rw [Code.AavePoolEth.size_CODE]; decide) (by decide) call.account
    call.precompiles (Nat.lt_trans gas call.gas) (Nat.lt_trans small (by decide)), ?_, sends.sender, sends.value⟩
  exact sends.currentTarget.trans at_

end AaveV3EthereumVerify.Proofs.Both
