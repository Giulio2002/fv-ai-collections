import Eip4788BeaconRootVerify.Proofs.System.Chain
import Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Example

/-!
# The specification is not vacuous
-/

namespace Eip4788BeaconRootVerify.Proofs.System.Witness

open EthLib.Base (Fork U256 Address Hash32)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Blocks
open Eip4788BeaconRootVerify.Evm
open Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.System
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Rules
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Get
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Message
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Example
open Eip4788BeaconRootVerify.Proofs.System.Calls
open Eip4788BeaconRootVerify.Proofs.System.Chain

def witnessRoot : Hash32 := U256.toBeBytes 0xab54a98ceb1f0ad2#256

/-- A block of 29 December 2024. -/
def witnessEnv : BlockEnvironment TARGET_FORK := envOf 1735500000#256 witnessRoot

/-- An ordinary read of `calldata`, with no value. -/
def witnessCall (calldata : ByteArray) : Message TARGET_FORK :=
  callOf witnessEnv USER 100000 calldata

theorem p_non_vacuous : non_vacuous := by
  have hgen : SystemDeployed (.ofBlock (freshWorld CODE)) := holdsCode_freshWorld codeHyp.hash_ne
  obtain ⟨out, h, -, -, hcode, hst⟩ := p_protocol_call_stores_root witnessEnv (freshWorld CODE) hgen
  have hnow : storageOf (.ofBlock out.block) DEPLOYED_ADDRESS =
      setPair witnessEnv.timestamp (rootWord (parentRoot witnessEnv)) (storageOf (.ofBlock (freshWorld CODE)) DEPLOYED_ADDRESS) :=
    funext hst
  have small : ∀ t : U256, (wordBytes t).size < 2 ^ 256 := fun t => by rw [size_wordBytes]; decide
  have index : ringIndex (witnessEnv.timestamp + 8191) = ringIndex witnessEnv.timestamp := by decide +kernel
  have free : ∀ calldata, ValuePaid (witnessCall calldata) (.ofBlock out.block) :=
    fun _ _ hv => absurd rfl hv
  refine ⟨freshWorld CODE, witnessEnv, out, hgen, storageOf_freshWorld CODE, h, ?_, ?_⟩
  · obtain ⟨ended, he, h1, h2⟩ := read_runs (msg := witnessCall (wordBytes witnessEnv.timestamp))
      (state := .ofBlock out.block) (sub := .empty) (root := rootWord (parentRoot witnessEnv))
      (callOf_runs _ _ _ _) user_ne_system hcode (free _) (by decide) (by
        show answer _ _ (wordBytes witnessEnv.timestamp) = _
        rw [answer_eq_lookup (small _), lookup_eq_some_iff, calldataHead_wordBytes, hnow]
        exact ⟨size_wordBytes _, by decide +kernel, setPair_tsSlot _ _ _, setPair_rootSlot _ _ _⟩)
    exact ⟨_, ended, callOf_runs _ _ _ _, user_ne_system, rfl, he, h1, by rw [h2, wordBytes_rootWord]⟩
  · obtain ⟨ended, he, h1, h2⟩ := read_reverts (msg := witnessCall (wordBytes (witnessEnv.timestamp + 8191)))
      (state := .ofBlock out.block) (sub := .empty) (callOf_runs _ _ _ _) user_ne_system hcode
      (free _) (by decide) (by
        show answer _ _ (wordBytes (witnessEnv.timestamp + 8191)) = _
        rw [answer_eq_lookup (small _)]
        simp only [lookup, calldataHead_wordBytes, index, hnow, setPair_tsSlot]
        rw [ite_eq_right]
        rintro ⟨-, -, e⟩
        exact absurd e (by decide +kernel))
    exact ⟨_, ended, callOf_runs _ _ _ _, user_ne_system, rfl, index, he, h1, h2⟩

end Eip4788BeaconRootVerify.Proofs.System.Witness
