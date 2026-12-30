import Eip4788BeaconRootVerify.Proofs.System.Calls
import EthLib.Execution.Proofs.Blocks.StorageInvariant

/-!
# Chains of blocks

The end-to-end obligations, and the steps of a block that call no contract.

EthLib's block body has five kinds of steps: the first system calls, the transactions, the
withdrawals, the last system calls and the rewards. Then the next block starts. The system calls and
the transactions have constructors of `ChainRun`. `p_withdrawals`, `p_rewards` and `p_next_block`
show that each of the other three is a step of the chain too.
-/

namespace Eip4788BeaconRootVerify.Proofs.System.Chain

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Blocks
open EthLib.Execution.Transactions
open Eip4788BeaconRootVerify.Evm
open Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Rules
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Get
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Set
open Eip4788BeaconRootVerify.Spec.System
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Message
open Eip4788BeaconRootVerify.Proofs.System.Calls

theorem p_end_to_end_storage : end_to_end_storage := by
  have main : ∀ (blocks : List (BlockEnvironment TARGET_FORK)) (state : BlockState), ChainRun blocks state →
      SystemDeployed (.ofBlock state) ∧
        ∀ slot, storageOf (.ofBlock state) DEPLOYED_ADDRESS slot = replay (setCalls blocks) slot := by
    intro blocks state run
    induction run with
    | deployed hcode empty => exact ⟨hcode, empty⟩
    | @blockStart blocks state env out _ h ih =>
      obtain ⟨out', h', -, -, hcode, hst⟩ := p_protocol_call_stores_root env state ih.1
      rw [h] at h'; cases h'
      refine ⟨hcode, fun slot => ?_⟩
      rw [hst slot, show storageOf (.ofBlock state) DEPLOYED_ADDRESS = replay (setCalls blocks) from funext ih.2]
      rfl
    | transaction _ h user ih =>
      obtain ⟨hcode, same⟩ := p_user_transaction_cannot_write _ _ _ _ _ ih.1 h user
      exact ⟨hcode, fun slot => (same slot).trans (ih.2 slot)⟩
    | systemCall _ h other ih =>
      obtain ⟨hcode, same⟩ := p_other_system_call_cannot_write _ _ _ _ _ ih.1 h other
      exact ⟨hcode, fun slot => (same slot).trans (ih.2 slot)⟩
    | other _ hcode same ih => exact ⟨hcode, fun slot => (same slot).trans (ih.2 slot)⟩
  intro blocks state run
  obtain ⟨hcode, hst⟩ := main blocks state run
  refine ⟨hcode, hst, ?_⟩
  rw [show storageOf (.ofBlock state) DEPLOYED_ADDRESS = replay (setCalls blocks) from funext hst]
  exact replay_paired _

/-! ## The steps that call no contract -/

/-- A change that keeps the code and every invariant of the storage is a step of the chain. -/
theorem step_of_goodAt {blocks : List (BlockEnvironment TARGET_FORK)} {block block' : BlockState}
    (run : ChainRun blocks block)
    (keeps : ∀ Inv, GoodAt DEPLOYED_ADDRESS CODE Inv (.ofBlock block) →
      GoodAt DEPLOYED_ADDRESS CODE Inv (.ofBlock block')) : ChainRun blocks block' := by
  have hcode := (p_end_to_end_storage blocks block run).1
  have good := keeps (fun st => st = (TransactionState.ofBlock block).getStorage DEPLOYED_ADDRESS)
    ⟨hcode, rfl⟩
  exact .other run good.1 fun _ => congrFun good.2 _

/-- The withdrawals of a block, as EthLib's block body runs them. -/
theorem p_withdrawals {blocks : List (BlockEnvironment TARGET_FORK)} {body after : BodyState}
    {list : List Withdrawal} {tx : TransactionState} (run : ChainRun blocks body.blockState)
    (h : withdrawalState TARGET_FORK body.blockState list = .ok tx)
    (joined : body.joinCall tx = .ok after) : ChainRun blocks after.blockState :=
  step_of_goodAt run fun _ good =>
    goodAt_joinCall (good.of_keepsAt (keepsAt_foldlM_createEther codeHyp _ _ h)) joined

/-- The rewards of a block. EthLib runs this step at every fork. From Paris it pays nothing. -/
theorem p_rewards {blocks : List (BlockEnvironment TARGET_FORK)} {block block' : BlockState}
    {coinbase : Address} {number : Nat} {ommers : List (Address × Nat)} (run : ChainRun blocks block)
    (h : runAsTransaction block (fun tx => payRewards TARGET_FORK tx coinbase number ommers) =
      .ok block') : ChainRun blocks block' :=
  step_of_goodAt run fun _ => goodAt_runAsTransaction (fun _ _ => keepsAt_payRewards codeHyp) h

/-- The next block starts from the state that this block leaves, with no writes of its own yet. -/
theorem p_next_block {blocks : List (BlockEnvironment TARGET_FORK)} {block : BlockState}
    (run : ChainRun blocks block) :
    ChainRun blocks { preState := block.applyChanges, accountWrites := ∅, storageWrites := ∅,
                      codeWrites := ∅, storageClears := ∅ } :=
  step_of_goodAt run fun _ => goodAt_applyChanges

/-! ## Lookups on a chain -/

theorem calldata_eq {calldata : ByteArray} (h : calldata.size = 32) :
    calldata = wordBytes (calldataHead calldata) := by
  rw [calldataHead, wordBytes_loadWord (by omega)]
  conv => lhs; rw [← memoryReadBytes_whole (memory := calldata)]
  rw [h]

theorem p_end_to_end_correct_answer : end_to_end_correct_answer := by
  intro blocks state run now hcode same msg sub ended hrun hc hs h e
  obtain ⟨-, hst, -⟩ := p_end_to_end_storage blocks state run
  have hnow : storageOf now DEPLOYED_ADDRESS = replay (setCalls blocks) :=
    funext fun slot => (same slot).trans (hst slot)
  rcases (read_keeps hrun hc hcode h).2 with ⟨root, h1, h2⟩ | h1
  · rw [answer_eq_lookup hs, hnow] at h1
    obtain ⟨hs32, hne, -, -⟩ := lookup_eq_some_iff.mp h1
    have latest := latestRoot_of_lookup (replay_paired _) h1
    rw [latestRoot_setCalls, Option.map_eq_some_iff] at latest
    obtain ⟨env, henv, hroot⟩ := latest
    refine ⟨_, hne, calldata_eq hs32, env, henv, ?_⟩
    rw [h2.2, ← hroot, wordBytes_rootWord]
  · exact absurd e h1

/-- The root of a recent block can be read with 4,320 gas. There is no upper bound on the gas. -/
theorem recent_is_read {blocks : List (BlockEnvironment TARGET_FORK)} {state : BlockState}
    (run : ChainRun blocks state) {env : BlockEnvironment TARGET_FORK} (hne : env.timestamp ≠ 0)
    (recent : Recent blocks env) {now : TransactionState} (hcode : SystemDeployed now)
    (same : SameStorage (.ofBlock state) now) {msg : Message TARGET_FORK} {sub : Substate}
    (hrun : RunsContract msg) (hc : msg.caller ≠ SYSTEM_ADDRESS)
    (hd : msg.calldata = wordBytes env.timestamp) (paid : ValuePaid msg now)
    (hmin : 4320 ≤ msg.gas) :
    ∃ ended, processMessage (Meter := Nat) TARGET_FORK msg now sub = .ok ended ∧
      ended.val.error = none ∧ ended.val.output = rootBytes (parentRoot env) := by
  obtain ⟨-, hst, -⟩ := p_end_to_end_storage blocks state run
  have hnow : storageOf now DEPLOYED_ADDRESS = replay (setCalls blocks) :=
    funext fun slot => (same slot).trans (hst slot)
  obtain ⟨ended, h, he, ho⟩ := read_runs (root := rootWord (parentRoot env)) (sub := sub) hrun hc hcode paid hmin (by
    rw [answer_eq_lookup (by rw [hd, size_wordBytes]; decide), hd, hnow]
    exact lookup_replay_of_unexpired hne (unexpired_of_recent recent))
  exact ⟨ended, h, he, by rw [ho, wordBytes_rootWord]⟩

theorem p_end_to_end_available : end_to_end_available :=
  ⟨4320, by decide, fun _ _ run _ hne recent _ hcode same _ _ hrun hc hd paid hmin _ =>
    recent_is_read run hne recent hcode same hrun hc hd paid hmin⟩

end Eip4788BeaconRootVerify.Proofs.System.Chain
