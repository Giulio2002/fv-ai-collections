import Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Rules

/-!
# F-2 at every gas

`get_exact` says how a read ends for every message, state and gas: its answer, the gas that it uses,
and what it leaves behind. It is about the account `own` whose storage the frame uses, so it also
covers an account that borrows the code. The obligations of F-2 and I-4 are read off from it.
-/

namespace Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Get

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State (TransactionState)
open Eip4788BeaconRootVerify.Evm
open Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Rules

/-! ## The answer and the price of a read -/

/-- The answer of the code to a read, from the storage of `own`.

CALLDATASIZE pushes the size modulo 2^256, so the size check is stated on that word. Below 2^256
bytes this is `lookup` (`answer_eq_lookup`). -/
def answer (own : Address) (state : TransactionState) (calldata : ByteArray) : Option U256 :=
  let t := calldataHead calldata
  if BitVec.ofNat 256 calldata.size = 32#256 ∧ t ≠ 0 ∧
      storageOf state own (tsSlot (ringIndex t)) = t then
    some (storageOf state own (rootSlot (ringIndex t)))
  else none

/-- The gas that a read uses, and also the least gas with which it does not run out.

* 46 when the calldata is not 32 bytes;
* 72 when it asks for the timestamp zero;
* 104 and one SLOAD when the timestamp is not stored;
* 120 and two SLOADs when it is. -/
def readCost (own : Address) (state : TransactionState) (sub : Substate) (calldata : ByteArray) :
    Nat :=
  let t := calldataHead calldata
  if BitVec.ofNat 256 calldata.size ≠ 32#256 then 46
  else if t = 0 then 72
  else if storageOf state own (tsSlot (ringIndex t)) ≠ t then
    104 + loadPrice own sub (tsSlot (ringIndex t))
  else
    120 + loadPrice own sub (tsSlot (ringIndex t)) + loadPrice own sub (rootSlot (ringIndex t))

theorem size_word_iff {calldata : ByteArray} (h : calldata.size < 2 ^ 256) :
    BitVec.ofNat 256 calldata.size = 32#256 ↔ calldata.size = 32 := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] using this
  · intro e; rw [e]

theorem answer_eq_lookup {own : Address} {state : TransactionState} {calldata : ByteArray}
    (h : calldata.size < 2 ^ 256) :
    answer own state calldata = lookup (storageOf state own) calldata := by
  simp only [answer, lookup, size_word_iff h]

/-- No read uses more than 4,320 gas. -/
theorem readCost_le (own : Address) (state : TransactionState) (sub : Substate)
    (calldata : ByteArray) : readCost own state sub calldata ≤ 4320 := by
  have h1 := loadPrice_le own sub (tsSlot (ringIndex (calldataHead calldata)))
  have h2 := loadPrice_le own sub (rootSlot (ringIndex (calldataHead calldata)))
  simp only [readCost]
  split
  · omega
  split
  · omega
  split <;> omega

/-- What the caller of a read sees, when the read has `gas` gas, costs `cost` and answers `result`.

Below the price it fails with no data, and gives no gas back. From the price on it returns the
root, or reverts with no data, and gives the rest of the gas back. -/
def Outcome (gas cost : Nat) (result : Option U256) (evm : Evm TARGET_FORK Nat) : Prop :=
  if gas < cost then RunsOutOfGas evm ∧ evm.gas = 0
  else evm.gas = gas - cost ∧
    match result with
    | some root => ReturnsWord root evm
    | none => RevertsEmpty evm

theorem Outcome.short {gas cost : Nat} {result : Option U256} {evm : Evm TARGET_FORK Nat}
    (h : Outcome gas cost result evm) (hg : gas < cost) : RunsOutOfGas evm ∧ evm.gas = 0 := by
  rwa [Outcome.eq_def, ite_eq_left hg] at h

theorem Outcome.returns {gas cost : Nat} {root : U256} {evm : Evm TARGET_FORK Nat}
    (h : Outcome gas cost (some root) evm) (hg : cost ≤ gas) :
    ReturnsWord root evm ∧ evm.gas = gas - cost := by
  rw [Outcome, ite_eq_right (Nat.not_lt.mpr hg)] at h
  exact ⟨h.2, h.1⟩

theorem Outcome.reverts {gas cost : Nat} {evm : Evm TARGET_FORK Nat}
    (h : Outcome gas cost none evm) (hg : cost ≤ gas) :
    RevertsEmpty evm ∧ evm.gas = gas - cost := by
  rw [Outcome, ite_eq_right (Nat.not_lt.mpr hg)] at h
  exact ⟨h.2, h.1⟩

/-- How a read ends: with that outcome, with nothing written, and with only slots 0 to 16381 of
`own` accessed. -/
def ReadEnds (own : Address) (state : TransactionState) (sub : Substate) (gas cost : Nat)
    (result : Option U256) (evm : Evm TARGET_FORK Nat) : Prop :=
  ReadOnly state sub evm ∧ KeysIn own sub evm.substate ∧ Outcome gas cost result evm

/-! ## What a read has done so far -/

/-- What a read has done to the state and the substate so far. -/
structure Quiet (own : Address) (state : TransactionState) (sub : Substate)
    (st : TransactionState) (ss : Substate) : Prop where
  reads : TransactionState.ReadsAs st state
  logs : ss.logs = sub.logs
  sim : ss.simulatedLogs = sub.simulatedLogs
  del : ss.accountsToDelete = sub.accountsToDelete
  touched : ss.touchedAccounts = sub.touchedAccounts
  refund : ss.refundCounter = sub.refundCounter
  keys : KeysIn own sub ss

variable {msg : Message TARGET_FORK} {gas cost : Nat} {state st : TransactionState}
  {sub ss : Substate} {own : Address} {result : Option U256}

theorem Quiet.refl : Quiet own state sub state sub :=
  ⟨.refl _, rfl, rfl, rfl, rfl, rfl, .refl _ _⟩

theorem Quiet.sload (h : Quiet own state sub st ss) {slot : U256} (hs : slot.toNat ≤ LAST_SLOT) :
    Quiet own state sub (st.recordStorageRead own slot.toBeBytes) (touch own ss slot) :=
  ⟨h.reads.recordStorageRead _ _, h.logs, h.sim, h.del, h.touched, h.refund, h.keys.touch hs⟩

theorem Quiet.post {evm : Evm TARGET_FORK Nat} (h : Quiet own state sub st ss)
    (hst : evm.state = st) (hss : evm.substate = ss) :
    ReadOnly state sub evm ∧ KeysIn own sub evm.substate := by
  subst hst hss
  exact ⟨⟨h.reads, h.logs, h.sim, h.del, h.touched, h.refund⟩, h.keys⟩

/-- A state that has only been read still holds the same words. -/
theorem Quiet.word (q : Quiet own state sub st ss) (slot : U256) :
    st.getStorage own slot.toBeBytes = storageOf state own slot :=
  (q.reads.1 _ (by simp)).2.1 _

/-- A halt out of gas below the price is the ending that `ReadEnds` names. -/
theorem Quiet.bad (h : Quiet own state sub st ss) (hg : gas < cost) (evm : Evm TARGET_FORK Nat)
    (hf : Faulted .outOfGas st ss evm) : ReadEnds own state sub gas cost result evm :=
  let ⟨_, he, ho, h0, hs, hss⟩ := hf
  let ⟨a, b⟩ := h.post hs hss
  ⟨a, b, by rw [Outcome.eq_def, ite_eq_left hg]; exact ⟨⟨he, ho⟩, h0⟩⟩

/-- REVERT with an empty range ends an invalid lookup, and is free. -/
theorem Quiet.revert (q : Quiet own state sub st ss) {pc paid : Nat} (hcost : cost = paid)
    (hle : paid ≤ gas) {rest : List U256} (hlt : pc < CODE.size) (hb : CODE[pc] = 0xfd) :
    Spec TARGET_FORK (At CODE msg pc (0 :: 0 :: rest) .empty (gas - paid) st ss .empty)
      (ReadEnds own state sub gas cost none) := by
  subst hcost
  refine Spec.consequence (Logic.revert (by decide) hlt hb
    (by rw [extendMemory_of_length_eq_zero]; exact Nat.zero_le _)) (fun _ h => h) ?_
  rintro evm ⟨-, he, ho, hg, hs, hss⟩
  obtain ⟨a, b⟩ := q.post hs hss
  refine ⟨a, b, ?_⟩
  rw [Outcome, ite_eq_right (Nat.not_lt.mpr hle)]
  refine ⟨?_, by simpa using he, ?_⟩
  · rw [hg, extendMemory_of_length_eq_zero]
    rfl
  · rw [ho, extendMemory_of_length_eq_zero]
    rfl

/-! ## The slots of the code are the slots of the model -/

theorem mod_ring (t : U256) : mod t 8191#256 = tsSlot (ringIndex t) := by
  simp [mod, tsSlot, ringIndex, RING_SIZE]

theorem add_ring (t : U256) : add 8191#256 (tsSlot (ringIndex t)) = rootSlot (ringIndex t) := by
  apply BitVec.eq_of_toNat_eq
  simp only [add, tsSlot, rootSlot, ringIndex, RING_SIZE, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem tsSlot_le (t : U256) : (tsSlot (ringIndex t)).toNat ≤ LAST_SLOT := by
  rw [toNat_tsSlot (ringIndex_lt t)]
  have := ringIndex_lt t
  simp only [RING_SIZE, LAST_SLOT] at *
  omega

theorem rootSlot_le (t : U256) : (rootSlot (ringIndex t)).toNat ≤ LAST_SLOT := by
  rw [toNat_rootSlot (ringIndex_lt t)]
  have := ringIndex_lt t
  simp only [RING_SIZE, LAST_SLOT] at *
  omega

theorem rootSlot_ne_tsSlot (t : U256) : rootSlot (ringIndex t) ≠ tsSlot (ringIndex t) :=
  (tsSlot_ne_rootSlot (ringIndex_lt t) (ringIndex_lt t)).symm

theorem grow_word : extendMemory (ByteArray.empty).size [((0 : U256), 32)] = ⟨3, 32⟩ := by
  decide +kernel

/-! ## The four parts of the read path, last part first

In each part the frame paid `p` before, and `cost` is the price of the whole read. -/

/-- The loaded word is returned: 0x43 to 0x48. -/
theorem get_return {root : U256} {p : Nat} (hcost : cost = p + 13) (hle : p ≤ gas)
    (q : Quiet own state sub st ss) :
    Spec TARGET_FORK (At CODE msg 67 [root] .empty (gas - p) st ss .empty)
      (ReadEnds own state sub gas cost (some root)) := by
  have hfork : Fork.fusaka ≤ TARGET_FORK := by decide
  tick q.bad 2 -- PUSH0
  -- MSTORE pays 3, and 3 more for the first word of memory.
  rcases Nat.lt_or_ge gas (p + 8) with short | enough
  · exact Spec.consequence (price_short_of_mstore (by code_fact) (by code_fact)
      (by rw [grow_word]; dsimp only; omega)) (fun _ h => h) (q.bad (by omega))
  refine Spec.seq (mstore (by code_fact) (by code_fact) (by rw [grow_word]; dsimp only; omega)) ?_
  rw [grow_word]
  dsimp only
  rw [show BitVec.toNat (0 : U256) = 0 from rfl,
    memoryWrite_whole (by rw [size_memoryExtend, size_wordBytes]; rfl)]
  evm_tidy
  tick q.bad 3 -- PUSH1
  tick q.bad 2 -- PUSH0
  have fits : extendMemory (wordBytes root).size [((0 : U256), 32#256)] = ⟨0, 0⟩ :=
    extendMemory_of_le (by rw [size_wordBytes]; decide)
  refine Spec.consequence (Logic.return (by code_fact) (by code_fact)
    (by rw [fits]; exact Nat.zero_le _)) (fun _ h => h) ?_
  rintro evm ⟨-, he, ho, hg, hs, hss⟩
  obtain ⟨a, b⟩ := q.post hs hss
  refine ⟨a, b, ?_⟩
  rw [Outcome, ite_eq_right (by omega)]
  refine ⟨by rw [hg, fits, hcost]; rfl, by simpa using he, ?_⟩
  rw [ho, fits]
  dsimp only
  rw [memoryExtend_zero]
  conv => rhs; rw [← memoryReadBytes_whole (memory := wordBytes root)]
  rw [size_wordBytes]
  rfl

/-- From the comparison at 0x35 on. The stored timestamp was loaded, and `t` is the one asked for. -/
theorem get_compare {p : Nat} {t : U256} (hown : msg.currentTarget = own) (hle : p ≤ gas)
    (q : Quiet own state sub st ss)
    (hcost : cost = if storageOf state own (tsSlot (ringIndex t)) = t then
      p + 36 + loadPrice own ss (rootSlot (ringIndex t)) else p + 20)
    (hresult : result = if storageOf state own (tsSlot (ringIndex t)) = t then
      some (storageOf state own (rootSlot (ringIndex t))) else none) :
    Spec TARGET_FORK (At CODE msg 53
        [storageOf state own (tsSlot (ringIndex t)), t, tsSlot (ringIndex t)]
        .empty (gas - p) st ss .empty)
      (ReadEnds own state sub gas cost result) := by
  have hfork : Fork.fusaka ≤ TARGET_FORK := by decide
  subst hown
  generalize storageOf state msg.currentTarget (tsSlot (ringIndex t)) = v at hcost hresult ⊢
  by_cases h : v = t
  · rw [ite_eq_left h] at hcost hresult
    have hc : equal v t ≠ 0 := by simp [equal, h]
    subst hresult
    tick q.bad 3 -- EQ
    tick q.bad 3 -- PUSH1
    tick q.bad 10 -- JUMPI
    tick q.bad 1 -- JUMPDEST
    tick q.bad 3 -- PUSH3
    tick q.bad 3 -- ADD
    rw [add_ring]
    refine sload_all (by decide) (by code_fact) (by code_fact) (fun short => q.bad (by omega)) ?_
    intro enough
    rw [q.word, Nat.sub_sub]
    exact get_return (by omega) (by omega) (q.sload (rootSlot_le t))
  · rw [ite_eq_right h] at hcost hresult
    have hc : equal v t = 0 := by simp [equal, h]
    subst hresult
    tick q.bad 3 -- EQ
    tick q.bad 3 -- PUSH1
    tick q.bad 10 -- JUMPI
    tick q.bad 2 -- PUSH0
    tick q.bad 2 -- PUSH0
    exact q.revert (by omega) (by omega) (by code_fact) (by code_fact)

/-- From the load of `t` at 0x24 on. -/
theorem get_lookup {p : Nat} (hp : p = 42) (hown : msg.currentTarget = own) (hle : p ≤ gas)
    (hsize : BitVec.ofNat 256 msg.calldata.size = 32#256) :
    Spec TARGET_FORK (At CODE msg 36 [] .empty (gas - p) state sub .empty)
      (ReadEnds own state sub gas (readCost own state sub msg.calldata)
        (answer own state msg.calldata)) := by
  have hfork : Fork.fusaka ≤ TARGET_FORK := by decide
  have q : Quiet own state sub state sub := .refl
  have hT : loadWord msg.calldata 0 32 = calldataHead msg.calldata := rfl
  by_cases h : calldataHead msg.calldata = 0
  · have hcost : readCost own state sub msg.calldata = p + 30 := by simp [readCost, hsize, h, hp]
    have hanswer : answer own state msg.calldata = none := by simp [answer, h]
    have hc : isZero (loadWord msg.calldata 0 32) ≠ 0 := by simp [isZero, hT, h]
    rw [hanswer]
    tick q.bad 1 -- JUMPDEST
    tick q.bad 2 -- PUSH0
    tick q.bad 3 -- CALLDATALOAD
    tick q.bad 3 -- DUP1
    tick q.bad 3 -- ISZERO
    tick q.bad 3 -- PUSH1
    tick q.bad 10 -- JUMPI
    tick q.bad 1 -- JUMPDEST
    tick q.bad 2 -- PUSH0
    tick q.bad 2 -- PUSH0
    exact q.revert (by omega) (by omega) (by code_fact) (by code_fact)
  · have hc : isZero (loadWord msg.calldata 0 32) = 0 := by
      rw [isZero, ite_eq_right_iff, hT]
      exact fun e => absurd e h
    have hcost : readCost own state sub msg.calldata =
        if storageOf state own (tsSlot (ringIndex (calldataHead msg.calldata))) =
            calldataHead msg.calldata then
          p + 42 + loadPrice own sub (tsSlot (ringIndex (calldataHead msg.calldata))) + 36 +
            loadPrice own sub (rootSlot (ringIndex (calldataHead msg.calldata)))
        else p + 42 + loadPrice own sub (tsSlot (ringIndex (calldataHead msg.calldata))) + 20 := by
      simp only [readCost, hsize, h, ne_eq, not_true_eq_false, ite_false, ite_not]
      split <;> omega
    have hanswer : answer own state msg.calldata =
        if storageOf state own (tsSlot (ringIndex (calldataHead msg.calldata))) =
            calldataHead msg.calldata then
          some (storageOf state own (rootSlot (ringIndex (calldataHead msg.calldata))))
        else none := by
      simp only [answer, hsize, h, ne_eq, not_false_eq_true, true_and]
    have low : p + 42 + loadPrice own sub (tsSlot (ringIndex (calldataHead msg.calldata))) ≤
        readCost own state sub msg.calldata := by rw [hcost]; split <;> omega
    tick q.bad 1 -- JUMPDEST
    tick q.bad 2 -- PUSH0
    tick q.bad 3 -- CALLDATALOAD
    tick q.bad 3 -- DUP1
    tick q.bad 3 -- ISZERO
    tick q.bad 3 -- PUSH1
    tick q.bad 10 -- JUMPI
    tick q.bad 3 -- PUSH3
    tick q.bad 3 -- DUP2
    tick q.bad 5 -- MOD
    tick q.bad 3 -- SWAP1
    tick q.bad 3 -- DUP2
    rw [hT, mod_ring]
    subst hown
    refine sload_all (by decide) (by code_fact) (by code_fact) (fun short => q.bad (by omega)) ?_
    intro enough
    rw [q.word, Nat.sub_sub]
    refine get_compare rfl (by omega) (q.sload (tsSlot_le _)) ?_ hanswer
    rw [hcost, loadPrice_touch (rootSlot_ne_tsSlot _)]

/-- **F-2 at every gas**, from the first byte, for any account `own` that runs the code. -/
theorem get_exact (hown : msg.currentTarget = own) (hcaller : msg.caller ≠ SYSTEM_ADDRESS) :
    Spec TARGET_FORK (Start msg gas state sub)
      (ReadEnds own state sub gas (readCost own state sub msg.calldata)
        (answer own state msg.calldata)) := by
  have hfork : Fork.fusaka ≤ TARGET_FORK := by decide
  have hc := equal_system_of_ne hcaller
  have q : Quiet own state sub state sub := .refl
  obtain ⟨p, hp⟩ : ∃ p, p = 0 := ⟨_, rfl⟩
  have start : Start msg gas state sub = At CODE msg 0 [] .empty (gas - p) state sub .empty := by
    rw [hp]; rfl
  rw [start]
  have low : p + 46 ≤ readCost own state sub msg.calldata := by
    simp only [readCost]
    split
    · omega
    split
    · omega
    split <;> omega
  tick q.bad 2 -- CALLER
  tick q.bad 3 -- PUSH20
  tick q.bad 3 -- EQ
  tick q.bad 3 -- PUSH1
  tick q.bad 10 -- JUMPI
  tick q.bad 3 -- PUSH1
  tick q.bad 2 -- CALLDATASIZE
  tick q.bad 3 -- EQ
  tick q.bad 3 -- PUSH1
  by_cases h : BitVec.ofNat 256 msg.calldata.size = 32#256
  · have hs : equal (BitVec.ofNat 256 msg.calldata.size) 32#256 ≠ 0 := by simp [equal, h]
    tick q.bad 10 -- JUMPI
    exact get_lookup (by omega) hown (by omega) h
  · have hs : equal (BitVec.ofNat 256 msg.calldata.size) 32#256 = 0 := by
      rw [equal, ite_eq_right_iff]
      exact fun e => absurd e h
    have hcost : readCost own state sub msg.calldata = p + 46 := by simp [readCost, h, hp]
    have hanswer : answer own state msg.calldata = none := by
      simp only [answer, h, false_and, ite_false]
    rw [hanswer]
    tick q.bad 10 -- JUMPI
    tick q.bad 2 -- PUSH0
    tick q.bad 2 -- PUSH0
    exact q.revert (by omega) (by omega) (by code_fact) (by code_fact)

/-! ## The obligations -/

/-- Every way a read can end, at every gas. `out of gas` carries the bound that rules it out. -/
def GetPost (msg : Message TARGET_FORK) (gas : Nat) (state : TransactionState) (sub : Substate)
    (evm : Evm TARGET_FORK Nat) : Prop :=
  ReadOnly state sub evm ∧ KeysIn DEPLOYED_ADDRESS sub evm.substate ∧
    ((∃ root, answer DEPLOYED_ADDRESS state msg.calldata = some root ∧ ReturnsWord root evm) ∨
      (answer DEPLOYED_ADDRESS state msg.calldata = none ∧ RevertsEmpty evm) ∨
      (RunsOutOfGas evm ∧ gas < 4320))

/-- `get_exact` without its prices, for the contract itself. -/
theorem get_frame (ht : msg.currentTarget = DEPLOYED_ADDRESS)
    (hcaller : msg.caller ≠ SYSTEM_ADDRESS) :
    Spec TARGET_FORK (Start msg gas state sub) (GetPost msg gas state sub) := by
  refine Spec.consequence (get_exact ht hcaller) (fun _ h => h) ?_
  rintro evm ⟨ro, keys, h⟩
  refine ⟨ro, keys, ?_⟩
  have := readCost_le DEPLOYED_ADDRESS state sub msg.calldata
  rcases Nat.lt_or_ge gas (readCost DEPLOYED_ADDRESS state sub msg.calldata) with short | enough
  · exact .inr (.inr ⟨(h.short short).1, by omega⟩)
  · rcases ha : answer DEPLOYED_ADDRESS state msg.calldata with _ | root <;> rw [ha] at h
    · exact .inr (.inl ⟨rfl, (h.reverts enough).1⟩)
    · exact .inl ⟨root, rfl, (h.returns enough).1⟩

theorem p_f2_get_sound : f2_get_sound := by
  intro msg gas state sub ht hc hs
  refine Spec.consequence (get_frame ht hc) (fun _ h => h) ?_
  rintro evm ⟨ro, -, h⟩
  rw [answer_eq_lookup hs] at h
  refine ⟨ro, ?_⟩
  rcases h with h | h | ⟨h, -⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

theorem p_f2_get_returns : f2_get_returns := by
  refine ⟨4320, by decide, ?_⟩
  rintro msg gas state sub root ht hc hl hmin -
  have hs : msg.calldata.size < 2 ^ 256 := by
    rw [(lookup_eq_some_iff.mp hl).1]; decide
  refine Spec.consequence (get_frame ht hc) (fun _ h => h) ?_
  rintro evm ⟨ro, -, h⟩
  rw [answer_eq_lookup hs] at h
  rcases h with ⟨r, h1, h2⟩ | ⟨h1, -⟩ | ⟨-, h⟩
  · rw [hl] at h1; cases h1; exact ⟨h2, ro⟩
  · rw [hl] at h1; cases h1
  · omega

theorem p_f2_get_reverts : f2_get_reverts := by
  refine ⟨4320, by decide, ?_⟩
  rintro msg gas state sub ht hc hs hl hmin -
  refine Spec.consequence (get_frame ht hc) (fun _ h => h) ?_
  rintro evm ⟨ro, -, h⟩
  rw [answer_eq_lookup hs] at h
  rcases h with ⟨r, h1, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · rw [hl] at h1; cases h1
  · exact ⟨h, ro⟩
  · omega

theorem p_i4_zero_never_valid : i4_zero_never_valid := by
  refine ⟨4320, by decide, ?_⟩
  intro msg gas state sub ht hc hs h0
  refine Spec.consequence (get_frame ht hc) (fun _ h => h) ?_
  rintro evm ⟨ro, -, h⟩
  rw [answer_eq_lookup hs] at h
  rcases h with ⟨r, h1, -⟩ | ⟨-, he, ho⟩ | ⟨⟨he, ho⟩, h⟩
  · rw [lookup_zero _ h0] at h1; cases h1
  · exact ⟨by simp [he], ho, ro, fun _ _ => he⟩
  · exact ⟨by simp [he], ho, ro, by rintro hmin -; omega⟩

end Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Get
