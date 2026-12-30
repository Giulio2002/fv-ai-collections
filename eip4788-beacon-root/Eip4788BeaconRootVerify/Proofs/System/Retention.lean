import Eip4788BeaconRootVerify.Proofs.System.Chain
import Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Example

/-!
# `[INACCURACY-2]` A root expires when it is overwritten, not after a fixed time

`docs/THREAT_MODEL.md` (Q-3) says that retention is time-based. `p_expires_when_overwritten` says
exactly when a lookup succeeds, and the current time is no part of it. `p_old_root_still_readable`
is a chain on which a root is readable 54.6 hours after its block, while a younger one is not.
-/

namespace Eip4788BeaconRootVerify.Proofs.System.Retention

open EthLib.Base (Fork U256 Address Hash32)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (BlockState TransactionState)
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

/-! ## When a lookup succeeds -/

/-- The timestamp slot of index `k` holds the timestamp of the newest call with that index. -/
theorem replay_tsSlot (history : List SetCall) {k : Nat} (hk : k < RING_SIZE) :
    replay history (tsSlot k) =
      ((history.find? fun call => ringIndex call.time = k).map (·.time)).getD 0 := by
  induction history with
  | nil => rfl
  | cons call earlier ih =>
    by_cases h : ringIndex call.time = k
    · subst h
      simp [replay, setPair_tsSlot]
    · simp only [replay, List.find?_cons, h, decide_false]
      rw [setPair_tsSlot_of_ne hk (Ne.symm h)]
      exact ih

/-- After the blocks `blocks`, the timestamp slot of `t` holds `t` exactly when the newest block with
the index of `t` is one with the timestamp `t`. -/
theorem stored_iff_recent (blocks : List (BlockEnvironment TARGET_FORK)) {t : U256} (ht : t ≠ 0) :
    replay (setCalls blocks) (tsSlot (ringIndex t)) = t ↔
      ∃ env, Recent blocks env ∧ env.timestamp = t := by
  rw [replay_tsSlot _ (ringIndex_lt t)]
  simp only [setCalls, List.find?_map, Option.map_map]
  constructor
  · intro h
    rcases e : blocks.find? (fun env => ringIndex env.timestamp = ringIndex t) with _ | env
    · rw [show List.find? ((fun call : SetCall => decide (ringIndex call.time = ringIndex t)) ∘
        fun env : BlockEnvironment TARGET_FORK => (⟨env.timestamp, rootWord (parentRoot env)⟩ : SetCall))
          blocks = none from e] at h
      exact absurd h.symm ht
    · rw [show List.find? ((fun call : SetCall => decide (ringIndex call.time = ringIndex t)) ∘
        fun env : BlockEnvironment TARGET_FORK => (⟨env.timestamp, rootWord (parentRoot env)⟩ : SetCall))
          blocks = some env from e] at h
      have h : env.timestamp = t := h
      exact ⟨env, by rw [Recent, h]; exact e, h⟩
  · rintro ⟨env, recent, rfl⟩
    rw [show List.find? ((fun call : SetCall =>
        decide (ringIndex call.time = ringIndex env.timestamp)) ∘
        fun env : BlockEnvironment TARGET_FORK => (⟨env.timestamp, rootWord (parentRoot env)⟩ : SetCall))
          blocks = some env from recent]
    rfl

/-- **A lookup of `t` succeeds exactly when no later block reused the index of `t`.**

Take any chain, and any call by an ordinary caller that asks for `t ≠ 0`, with enough gas and a
value that it can pay. It succeeds exactly when the newest block with the index `t mod 8191` has the
timestamp `t`. The condition does not mention the time of the call. -/
theorem p_expires_when_overwritten (blocks : List (BlockEnvironment TARGET_FORK))
    (state : BlockState) (chain : ChainRun blocks state) (t : U256) (ht : t ≠ 0)
    (now : TransactionState) (hcode : SystemDeployed now)
    (same : SameStorage (.ofBlock state) now) (msg : Message TARGET_FORK) (sub : Substate)
    (run : RunsContract msg) (hc : msg.caller ≠ SYSTEM_ADDRESS)
    (hdata : msg.calldata = wordBytes t) (paid : ValuePaid msg now) (hg : 4320 ≤ msg.gas) :
    ∃ ended, processMessage (Meter := Nat) TARGET_FORK msg now sub = .ok ended ∧
      (ended.val.error = none ↔ ∃ env, Recent blocks env ∧ env.timestamp = t) := by
  obtain ⟨-, hst, -⟩ := p_end_to_end_storage blocks state chain
  have hnow : storageOf now DEPLOYED_ADDRESS = replay (setCalls blocks) :=
    funext fun slot => (same slot).trans (hst slot)
  have hanswer : answer DEPLOYED_ADDRESS now msg.calldata =
      lookup (replay (setCalls blocks)) (wordBytes t) := by
    rw [hdata, answer_eq_lookup (by rw [size_wordBytes]; decide), hnow]
  obtain ⟨ended, h, hq⟩ := read_message (sub := sub) run hc hcode paid
  have hcost := readCost_le DEPLOYED_ADDRESS now sub msg.calldata
  refine ⟨ended, h, ?_⟩
  rw [← stored_iff_recent blocks ht]
  rw [hanswer] at hq
  rcases e : lookup (replay (setCalls blocks)) (wordBytes t) with _ | root <;> rw [e] at hq
  · have hr := (hq.reverts (by omega)).1.1
    refine ⟨fun h => (by rw [h] at hr; cases hr), fun h => ?_⟩
    simp only [lookup, calldataHead_wordBytes, size_wordBytes, ne_eq, ht, not_false_eq_true, h,
      and_self, ite_true, reduceCtorEq] at e
  · refine ⟨fun _ => ?_, fun _ => (hq.returns (by omega)).1.1⟩
    have := (lookup_eq_some_iff.mp e).2.2.1
    rwa [calldataHead_wordBytes] at this

/-! ## Chains that exist -/

/-- Every list of blocks is the list of the blocks of some chain. -/
theorem chain_exists (blocks : List (BlockEnvironment TARGET_FORK)) :
    ∃ state, ChainRun blocks state := by
  induction blocks with
  | nil => exact ⟨freshWorld CODE, .deployed (holdsCode_freshWorld codeHyp.hash_ne)
      (storageOf_freshWorld CODE)⟩
  | cons env earlier ih =>
    obtain ⟨state, chain⟩ := ih
    obtain ⟨out, h, -⟩ :=
      p_protocol_call_stores_root env state (p_end_to_end_storage _ _ chain).1
    exact ⟨out.block, .blockStart chain h⟩

/-- **A chain can start from any storage that F-1 calls wrote.**

`ChainRun` starts at empty storage, and each of its blocks runs at the target fork. The contract is
older than that fork, so its storage was not empty when the fork started. That does not matter. Take a
state that holds the code, and whose storage is what a list of F-1 calls wrote. It is the state of a
chain whose blocks made exactly these calls. -/
theorem p_chain_from_history (history : List SetCall) (state : BlockState)
    (hcode : SystemDeployed (.ofBlock state))
    (written : ∀ slot, storageOf (.ofBlock state) DEPLOYED_ADDRESS slot = replay history slot) :
    ∃ blocks, setCalls blocks = history ∧ ChainRun blocks state := by
  let blocks := history.map fun call => envOf call.time (U256.toBeBytes call.root)
  have calls : setCalls blocks = history := by
    simp only [blocks, setCalls, List.map_map]
    refine (List.map_congr_left fun call _ => ?_).trans (List.map_id history)
    show (⟨call.time, U256.fromBeBytes (U256.toBeBytes call.root)⟩ : SetCall) = call
    rw [U256.fromBeBytes_toBeBytes]
  obtain ⟨start, chain⟩ := chain_exists blocks
  refine ⟨blocks, calls, .other chain hcode fun slot => ?_⟩
  rw [written slot, (p_end_to_end_storage _ _ chain).2.1 slot, calls]

/-! ## A chain with one missed slot -/

/-- The timestamp of slot `j`, 12 seconds a slot. -/
def slotTime (j : Nat) : U256 := BitVec.ofNat 256 (1735500000 + 12 * j)

/-- The block of slot `j`. Each has its own root. -/
def slotBlock (j : Nat) : BlockEnvironment TARGET_FORK :=
  envOf (slotTime j) (U256.toBeBytes (BitVec.ofNat 256 (0x1000000 + j)))

/-- The slots after slot 1 that have a block, newest first: 2 to 16,381, but not 8,191. -/
def laterSlots : List Nat := ((List.range 16380).map (· + 2)).reverse.filter (· ≠ 8191)

/-- The blocks of slots 0 to 16,381, newest first. Only slot 8,191 is missed. -/
def oneMissedSlot : List (BlockEnvironment TARGET_FORK) :=
  (laterSlots ++ [1, 0]).map slotBlock

theorem mem_laterSlots {j : Nat} : j ∈ laterSlots ↔ 2 ≤ j ∧ j < 16382 ∧ j ≠ 8191 := by
  simp only [laterSlots, List.mem_filter, List.mem_reverse, List.mem_map, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i, h, rfl⟩, hne⟩
    exact ⟨by omega, by omega, hne⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨j - 2, by omega, by omega⟩, h3⟩

theorem toNat_slotTime {j : Nat} (h : j < 16382) :
    (slotTime j).toNat = 1735500000 + 12 * j := by
  simp only [slotTime, BitVec.toNat_ofNat]
  omega

/-- A-2 holds on this chain: the timestamps strictly increase. -/
theorem increasing_oneMissedSlot : Increasing oneMissedSlot := by
  have desc : (laterSlots ++ [1, 0]).Pairwise (fun a b => b < a) := by
    rw [List.pairwise_append]
    refine ⟨?_, by simp, ?_⟩
    · refine List.Pairwise.filter _ (List.pairwise_reverse.mpr ?_)
      rw [List.pairwise_map]
      exact (List.pairwise_lt_range (n := 16380)).imp fun h => by omega
    · intro a ha b hb
      have := (mem_laterSlots.mp ha).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      omega
  have small : ∀ j ∈ laterSlots ++ [1, 0], j < 16382 := by
    intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact (mem_laterSlots.mp h).2.1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
  rw [Increasing, oneMissedSlot, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ desc
  intro a b ha hb h
  show (slotTime b).toNat < (slotTime a).toNat
  rw [toNat_slotTime (small a ha), toNat_slotTime (small b hb)]
  omega

theorem index_slotTime {j : Nat} (h : j < 16382) :
    ringIndex (slotTime j) = (1735500000 + 12 * j) % 8191 := by
  rw [ringIndex, toNat_slotTime h]
  rfl

/-- No block reused the index of slot 0, since only slot 8,191 could have. -/
theorem recent_slot_0 : Recent oneMissedSlot (slotBlock 0) := by
  have none : ((laterSlots ++ [1]).map slotBlock).find?
      (fun later : BlockEnvironment TARGET_FORK =>
        decide (ringIndex later.timestamp = ringIndex (slotBlock 0).timestamp)) = none := by
    rw [List.find?_eq_none]
    intro env henv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp henv
    have hj : 0 < j ∧ j < 16382 ∧ j ≠ 8191 := by
      rcases List.mem_append.mp hj with h | h
      · have := mem_laterSlots.mp h; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
    simp only [decide_eq_true_eq]
    show ringIndex (slotTime j) ≠ ringIndex (slotTime 0)
    rw [index_slotTime hj.2.1, index_slotTime (by omega)]
    omega
  have split : oneMissedSlot = (laterSlots ++ [1]).map slotBlock ++ [slotBlock 0] := by
    simp [oneMissedSlot]
  rw [Recent, split, List.find?_append, none]
  simp

/-- Slot 8,192 reused the index of slot 1. -/
theorem not_recent_slot_1 : ¬∃ env, Recent oneMissedSlot env ∧ env.timestamp = slotTime 1 := by
  rintro ⟨env, recent, htime⟩
  obtain ⟨-, newer, older, split, before⟩ := List.find?_eq_some_iff_append.mp recent
  have mem : slotBlock 8192 ∈ oneMissedSlot :=
    List.mem_map.mpr ⟨8192, List.mem_append.mpr (.inl (mem_laterSlots.mpr (by omega))), rfl⟩
  have time : (slotBlock 8192).timestamp = slotTime 8192 := rfl
  have inc := increasing_oneMissedSlot
  rw [split] at mem inc
  rcases List.mem_append.mp mem with h | h
  · have := before _ h
    rw [time, htime, index_slotTime (by omega), index_slotTime (by omega)] at this
    exact absurd this (by decide)
  · rcases List.mem_cons.mp h with h | h
    · rw [← h, time] at htime
      exact absurd htime (by decide +kernel)
    · have := (List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1).1 _ h
      rw [time, htime, toNat_slotTime (by omega), toNat_slotTime (by omega)] at this
      omega

/-- **A root can be readable 54.6 hours after its block, when a younger one is not.**

The chain has a block in each slot from 0 to 16,381, except slot 8,191. Slots are 12 seconds, and
the timestamps increase, as A-2 asks. In the block of slot 16,381:

* a lookup of slot 0, 196,572 seconds back, still returns its root, since slot 8,191 was missed;
* a lookup of slot 1, 12 seconds later than slot 0, reverts, since slot 8,192 reused its index.

So the age of a root does not say whether it can be read. -/
theorem p_old_root_still_readable :
    Increasing oneMissedSlot ∧
    oneMissedSlot.head? = some (slotBlock 16381) ∧
    (∀ env, env ∈ oneMissedSlot ↔ ∃ j, j < 16382 ∧ j ≠ 8191 ∧ env = slotBlock j) ∧
    (slotTime 16381).toNat = (slotTime 0).toNat + 196572 ∧
    ∃ state, ChainRun oneMissedSlot state ∧
      (∃ ended, processMessage (Meter := Nat) TARGET_FORK
          (callOf (slotBlock 16381) USER 5000 (wordBytes (slotTime 0))) (.ofBlock state) .empty =
            .ok ended ∧
        ended.val.error = none ∧ ended.val.output = rootBytes (parentRoot (slotBlock 0))) ∧
      (∃ ended, processMessage (Meter := Nat) TARGET_FORK
          (callOf (slotBlock 16381) USER 5000 (wordBytes (slotTime 1))) (.ofBlock state) .empty =
            .ok ended ∧
        RevertsEmpty ended.val) := by
  obtain ⟨state, chain⟩ := chain_exists oneMissedSlot
  obtain ⟨hcode, hst, -⟩ := p_end_to_end_storage _ _ chain
  have hnow : storageOf (.ofBlock state) DEPLOYED_ADDRESS = replay (setCalls oneMissedSlot) :=
    funext hst
  have free : ∀ calldata, ValuePaid (callOf (slotBlock 16381) USER 5000 calldata) (.ofBlock state) :=
    fun _ _ hv => absurd rfl hv
  have fresh : Unexpired (setCalls oneMissedSlot) (slotTime 0)
      (rootWord (parentRoot (slotBlock 0))) := by
    have := unexpired_of_recent recent_slot_0
    exact this
  refine ⟨increasing_oneMissedSlot, ?_, ?_, ?_, state, chain, ?_, ?_⟩
  · have : ∃ rest, laterSlots = 16381 :: rest := by
      rw [laterSlots, show 16380 = 16379 + 1 from rfl, List.range_succ, List.map_append,
        List.reverse_append]
      exact ⟨_, List.filter_cons_of_pos (by decide)⟩
    obtain ⟨rest, this⟩ := this
    rw [oneMissedSlot, this]
    rfl
  · intro env
    simp only [oneMissedSlot, List.mem_map, List.mem_append, mem_laterSlots, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨j, h, rfl⟩
      exact ⟨j, by omega, by omega, rfl⟩
    · rintro ⟨j, h1, h2, rfl⟩
      exact ⟨j, by omega, rfl⟩
  · rw [toNat_slotTime (by omega), toNat_slotTime (by omega)]
  · obtain ⟨ended, h, he, ho⟩ := read_runs (sub := .empty)
      (root := rootWord (parentRoot (slotBlock 0))) (callOf_runs (slotBlock 16381) USER 5000
        (wordBytes (slotTime 0))) user_ne_system hcode (free _) (by decide) (by
        show answer _ _ (wordBytes (slotTime 0)) = _
        rw [answer_eq_lookup (by rw [size_wordBytes]; decide), hnow]
        exact lookup_replay_of_unexpired (by decide +kernel) fresh)
    exact ⟨ended, h, he, by rw [ho, wordBytes_rootWord]⟩
  · obtain ⟨ended, h, hr⟩ := read_reverts (sub := .empty) (callOf_runs (slotBlock 16381) USER 5000
        (wordBytes (slotTime 1))) user_ne_system hcode (free _) (by decide) (by
        show answer _ _ (wordBytes (slotTime 1)) = _
        rw [answer_eq_lookup (by rw [size_wordBytes]; decide), hnow]
        have gone := mt (stored_iff_recent oneMissedSlot (t := slotTime 1)
          (by decide +kernel)).mp not_recent_slot_1
        simp only [lookup, calldataHead_wordBytes, gone, and_false, ite_false])
    exact ⟨ended, h, hr⟩

end Eip4788BeaconRootVerify.Proofs.System.Retention
