import EthLib.Execution.Proofs.Evm.Call.StorageAway
import AaveV3EthereumVerify.Proofs.Both.Seen
import AaveV3EthereumVerify.Proofs.Pool.Label
import AaveV3EthereumVerify.Proofs.Proxy.Upgrade

/-!
# Who writes the storage of the Pool (`AaveV3EthereumVerify.Proofs.Both.Writers`)
-/

namespace AaveV3EthereumVerify.Proofs.Both

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState EMPTY_CODE_HASH)
open EthLib.Execution.State.TransactionState (EmptyAt KeptOrWipedEmpty)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.System

variable {evm after : Frame} {state state' : TransactionState} {address : Address}

/-- An account with code is not empty. -/
theorem not_empty_of_hasCode (code : HasCode state address) : ¬EmptyAt address state := by
  intro empty
  unfold HasCode TransactionState.getAccountCode at code
  have none : state.getCode EMPTY_CODE_HASH = .ok .empty := by
    unfold TransactionState.getCode
    rw [ite_eq_left rfl]
  rw [empty.2.1, none] at code
  exact code rfl

/-- A state that reads the same gives the same storage to the Pool. -/
theorem world_of_reads (same : state'.ReadsAs state) :
    (World.of state' address).storage = (World.of state address).storage ∧
      (World.of state' address).transient = (World.of state address).transient :=
  have both := same.1 address List.not_mem_nil
  ⟨funext fun _ => both.2.1 _, funext fun _ => both.2.2 _⟩

/-- A step on another account leaves the storage of an account with code alone. -/
theorem step_away (away : evm.message.currentTarget ≠ address) (stepped : step Spec.F evm = .ok (.next after))
    (code : HasCode evm.state address) :
    (World.of after.state address).storage = (World.of evm.state address).storage ∧
      (World.of after.state address).transient = (World.of evm.state address).transient := by
  refine ⟨?_, funext fun slot => transient_step away stepped _⟩
  rcases (((stepRules_keptOrWipedEmpty address).step stepped).2 away).1 with same | ⟨-, empty⟩
  · exact funext fun slot => congrFun same _
  · exact absurd empty (not_empty_of_hasCode code)

theorem pool_writers : System.pool_writers := by
  intro start evm after sent reached running stepped code w w' has
  obtain ⟨entry, calls, trail⟩ := seen_of_reaches reached (fit_of_sent sent)
  obtain ⟨state, substate, entrySubstate, entered, path⟩ := trail.path
  have visits : Visits evm.message state substate calls evm := ⟨entry, entrySubstate, entered, path⟩
  by_cases here : evm.message.currentTarget = POOL
  · by_cases proxy : OnPool Code.AavePoolEth.CODE evm
    · have r := Proxy.i1_upgrade_authority evm.message state substate calls evm after (trail.callOf proxy) visits
        (by rw [here]; exact has) running stepped
      rw [here] at r
      rcases r with same | ⟨u, upgrade, is⟩
      · exact .inl (world_of_reads same)
      · exact .inr (.inl ⟨proxy, u, upgrade, is⟩)
    · by_cases implementation : OnPool Code.AavePoolEthImpl.CODE evm
      · have r := Pool.i8_direct_write_set evm.message state substate calls evm after (trail.callOf implementation) visits
          running stepped
        rw [here] at r
        rcases r with same | ⟨u, write, is⟩
        · exact .inl (world_of_reads same)
        · exact .inr (.inr (.inl ⟨implementation, u, write, is⟩))
      · exact .inr (.inr (.inr ⟨here, proxy, implementation⟩))
  · exact .inl (step_away here stepped code)

end AaveV3EthereumVerify.Proofs.Both
