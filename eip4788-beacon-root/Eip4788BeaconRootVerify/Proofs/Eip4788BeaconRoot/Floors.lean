import Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Example

/-!
# Gas floors and jump targets

The locked obligations say that *some* bound on the gas is enough. The theorems here give the least
such bound for each path, by a proof that it is enough and a witness that one gas less is not.
-/

namespace Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Floors

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State (TransactionState)
open Eip4788BeaconRootVerify.Evm
open Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Rules
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Get
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Set
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Example

/-! ## The bounds that the obligations ask for -/

/-- `minGas` is enough for every valid lookup. `f2_get_returns` asks for such a bound. -/
def EnoughToAnswer (minGas : Nat) : Prop :=
  ∀ (msg : Message TARGET_FORK) (gas : Nat) (state : TransactionState) (sub : Substate)
    (root : U256),
    msg.currentTarget = DEPLOYED_ADDRESS →
    msg.caller ≠ SYSTEM_ADDRESS →
    lookup (storageOf state DEPLOYED_ADDRESS) msg.calldata = some root →
    minGas ≤ gas → gas < 2 ^ 256 →
    Spec TARGET_FORK (Start msg gas state sub) fun evm =>
      ReturnsWord root evm ∧ ReadOnly state sub evm

/-- `minGas` is enough for every invalid lookup. `f2_get_reverts` asks for such a bound. -/
def EnoughToRevert (minGas : Nat) : Prop :=
  ∀ (msg : Message TARGET_FORK) (gas : Nat) (state : TransactionState) (sub : Substate),
    msg.currentTarget = DEPLOYED_ADDRESS →
    msg.caller ≠ SYSTEM_ADDRESS →
    msg.calldata.size < 2 ^ 256 →
    lookup (storageOf state DEPLOYED_ADDRESS) msg.calldata = none →
    minGas ≤ gas → gas < 2 ^ 256 →
    Spec TARGET_FORK (Start msg gas state sub) fun evm =>
      RevertsEmpty evm ∧ ReadOnly state sub evm

/-- `minGas` is enough for every call of the protocol. `f1_set` asks for such a bound. -/
def EnoughToStore (minGas : Nat) : Prop :=
  ∀ (msg : Message TARGET_FORK) (gas : Nat) (state : TransactionState) (sub : Substate),
    msg.currentTarget = DEPLOYED_ADDRESS →
    msg.caller = SYSTEM_ADDRESS →
    msg.isStatic = false →
    msg.calldata.size < 2 ^ 256 →
    HoldsCode DEPLOYED_ADDRESS CODE state →
    minGas ≤ gas → gas < 2 ^ 256 →
    Spec TARGET_FORK (Start msg gas state sub) fun evm =>
      ReturnsEmpty evm ∧
        StoresPair msg.blockEnv.timestamp (calldataHead msg.calldata) state evm.state ∧
        Silent sub evm

/-- The three definitions above are the bodies of the locked obligations, word for word. -/
theorem enough_is_the_obligation :
    (f2_get_returns ↔ ∃ minGas, minGas ≤ TX_MAX_GAS_LIMIT ∧ EnoughToAnswer minGas) ∧
      (f2_get_reverts ↔ ∃ minGas, minGas ≤ TX_MAX_GAS_LIMIT ∧ EnoughToRevert minGas) ∧
      (f1_set ↔ ∃ minGas, minGas ≤ EthLib.Execution.Blocks.SYSTEM_TRANSACTION_GAS ∧
        EnoughToStore minGas) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-! ## The price of a read in the three cases -/

variable {own : Address} {state : TransactionState} {sub : Substate} {t : U256}

theorem small (t : U256) : BitVec.ofNat 256 (wordBytes t).size = 32#256 := by
  rw [size_wordBytes]

/-- A lookup of a stored timestamp costs 120 gas and two SLOADs. -/
theorem readCost_stored (ht : t ≠ 0) (hs : storageOf state own (tsSlot (ringIndex t)) = t) :
    readCost own state sub (wordBytes t) =
      120 + loadPrice own sub (tsSlot (ringIndex t)) + loadPrice own sub (rootSlot (ringIndex t)) := by
  simp only [readCost, small, calldataHead_wordBytes, ht, hs, ne_eq, not_true_eq_false, ite_false]

/-- A lookup of a timestamp that is not stored costs 104 gas and one SLOAD. -/
theorem readCost_missing (ht : t ≠ 0) (hs : storageOf state own (tsSlot (ringIndex t)) ≠ t) :
    readCost own state sub (wordBytes t) = 104 + loadPrice own sub (tsSlot (ringIndex t)) := by
  simp only [readCost, small, calldataHead_wordBytes, ht, hs, ne_eq, not_true_eq_false, ite_false,
    not_false_eq_true, ite_true]

theorem answer_stored (ht : t ≠ 0) (hs : storageOf state own (tsSlot (ringIndex t)) = t) :
    answer own state (wordBytes t) = some (storageOf state own (rootSlot (ringIndex t))) := by
  simp only [answer, small, calldataHead_wordBytes, ht, hs, ne_eq, not_false_eq_true, and_self,
    ite_true]

theorem answer_missing (hs : storageOf state own (tsSlot (ringIndex t)) ≠ t) :
    answer own state (wordBytes t) = none := by
  simp only [answer, calldataHead_wordBytes, hs, and_false, ite_false]

/-! ## The least bounds -/

/-- An invalid lookup uses at most 2,204 gas. -/
theorem readCost_none_le {calldata : ByteArray} (h : answer own state calldata = none) :
    readCost own state sub calldata ≤ 2204 := by
  have h1 := loadPrice_le own sub (tsSlot (ringIndex (calldataHead calldata)))
  simp only [answer, ite_eq_right_iff, reduceCtorEq, imp_false] at h
  simp only [readCost]
  split
  · omega
  split
  · omega
  split
  · omega
  · rename_i a b c
    exact absurd ⟨by simpa using a, b, by simpa using c⟩ h

/-- The timestamp and the root of the witnesses. -/
abbrev T : U256 := 1735500000#256
abbrev R : U256 := 0xab54a98ceb1f0ad2#256

/-- **4,320 gas is the least bound for a valid lookup.** -/
theorem p_answer_floor (minGas : Nat) : EnoughToAnswer minGas ↔ 4320 ≤ minGas := by
  constructor
  · intro enough
    refine Nat.not_lt.mp fun short => ?_
    -- The contract holds the pair `(T, R)`, both slots are cold, and the gas is 4,319.
    have stored : ∀ slot, storageOf (.ofBlock (pairWorld DEPLOYED_ADDRESS T R)) DEPLOYED_ADDRESS slot =
        setPair T R (fun _ => 0) slot := storageOf_pairWorld _ _ _
    have hts : storageOf (.ofBlock (pairWorld DEPLOYED_ADDRESS T R)) DEPLOYED_ADDRESS
        (tsSlot (ringIndex T)) = T := by rw [stored, setPair_tsSlot]
    have hroot : storageOf (.ofBlock (pairWorld DEPLOYED_ADDRESS T R)) DEPLOYED_ADDRESS
        (rootSlot (ringIndex T)) = R := by rw [stored, setPair_rootSlot]
    have hT : T ≠ 0 := by decide
    obtain ⟨evm, ⟨h, -⟩, -, -, h'⟩ := both_end (msg := callOf (envOf T (U256.toBeBytes R)) USER 4319
        (wordBytes T)) (sub := .empty) rfl
      (enough _ 4319 (.ofBlock (pairWorld DEPLOYED_ADDRESS T R)) .empty R rfl user_ne_system
        (by
          show lookup _ (wordBytes T) = _
          rw [lookup_eq_some_iff, calldataHead_wordBytes]
          exact ⟨size_wordBytes _, hT, hts, hroot⟩) (by omega) (by decide))
      (get_exact (own := DEPLOYED_ADDRESS) rfl user_ne_system)
    rw [show (callOf (envOf T (U256.toBeBytes R)) USER 4319 (wordBytes T)).calldata = wordBytes T
      from rfl, readCost_stored hT hts, loadPrice_of_not_accessed (not_accessed_empty _ _),
      loadPrice_of_not_accessed (not_accessed_empty _ _)] at h'
    exact absurd (h.1.symm.trans (h'.short (by decide)).1.1) (by simp)
  · intro h4320 msg gas state sub root ht hc hl hmin _
    have hs : msg.calldata.size < 2 ^ 256 := by
      rw [(lookup_eq_some_iff.mp hl).1]; decide
    refine Spec.consequence (get_exact ht hc) (fun _ h => h) ?_
    rintro evm ⟨ro, -, h⟩
    have := readCost_le DEPLOYED_ADDRESS state sub msg.calldata
    rw [answer_eq_lookup hs, hl] at h
    exact ⟨(h.returns (by omega)).1, ro⟩

/-- **2,204 gas is the least bound for an invalid lookup.** -/
theorem p_revert_floor (minGas : Nat) : EnoughToRevert minGas ↔ 2204 ≤ minGas := by
  constructor
  · intro enough
    refine Nat.not_lt.mp fun short => ?_
    -- Nothing is stored, the slot is cold, and the gas is 2,203.
    have hts : storageOf (.ofBlock (Spec.System.freshWorld CODE)) DEPLOYED_ADDRESS
        (tsSlot (ringIndex T)) ≠ T := by rw [Spec.System.storageOf_freshWorld]; decide
    have hT : T ≠ 0 := by decide
    obtain ⟨evm, ⟨h, -⟩, -, -, h'⟩ := both_end (msg := callOf (envOf T (U256.toBeBytes R)) USER 2203
        (wordBytes T)) (sub := .empty) rfl
      (enough _ 2203 (.ofBlock (Spec.System.freshWorld CODE)) .empty rfl user_ne_system
        (by show (wordBytes T).size < _; rw [size_wordBytes]; decide)
        (by
          show lookup _ (wordBytes T) = _
          simp only [lookup, calldataHead_wordBytes, hts, and_false, ite_false])
        (by omega) (by decide))
      (get_exact (own := DEPLOYED_ADDRESS) rfl user_ne_system)
    rw [show (callOf (envOf T (U256.toBeBytes R)) USER 2203 (wordBytes T)).calldata = wordBytes T
      from rfl, readCost_missing hT hts, loadPrice_of_not_accessed (not_accessed_empty _ _)] at h'
    exact absurd (h.1.symm.trans (h'.short (by decide)).1.1) (by simp)
  · intro h2204 msg gas state sub ht hc hs hl hmin _
    refine Spec.consequence (get_exact ht hc) (fun _ h => h) ?_
    rintro evm ⟨ro, -, h⟩
    have hnone : answer DEPLOYED_ADDRESS state msg.calldata = none := by
      rw [answer_eq_lookup hs, hl]
    have := readCost_none_le (sub := sub) hnone
    rw [hnone] at h
    exact ⟨(h.reverts (by omega)).1, ro⟩

/-- An SSTORE of a non-zero word in a slot that was never written nor accessed costs 22,100. -/
theorem storePrice_fresh {slot new : U256} (cold : ¬Accessed sub own slot.toBeBytes)
    (h0 : state.getStorageOriginal own slot.toBeBytes = 0) (h1 : state.getStorage own slot.toBeBytes = 0)
    (hnew : new ≠ 0) : storePrice own state sub slot new = 22100 := by
  classical
  rw [storePrice_eq, h0, h1, ite_eq_right cold, ite_eq_left ⟨rfl, hnew.symm⟩, ite_eq_left rfl]

/-- **44,251 gas is the least bound for the protocol's call.** -/
theorem p_store_floor (minGas : Nat) : EnoughToStore minGas ↔ 44251 ≤ minGas := by
  constructor
  · intro enough
    refine Nat.not_lt.mp fun short => ?_
    -- Both slots are fresh and cold, the pair is not zero, and the gas is 44,250.
    have zero : ∀ slot : U256, (TransactionState.ofBlock (Spec.System.freshWorld CODE)).getStorage
        DEPLOYED_ADDRESS slot.toBeBytes = 0 := Spec.System.storageOf_freshWorld CODE
    have fresh : ∀ slot new : U256, new ≠ 0 →
        storePrice DEPLOYED_ADDRESS (.ofBlock (Spec.System.freshWorld CODE)) .empty slot new = 22100 :=
      fun slot new hnew => storePrice_fresh (not_accessed_empty _ _)
        (by rw [original_eq, zero]) (zero slot) hnew
    have hcode : HoldsCode DEPLOYED_ADDRESS CODE (.ofBlock (Spec.System.freshWorld CODE)) :=
      Spec.System.holdsCode_freshWorld codeHyp.hash_ne
    obtain ⟨evm, ⟨h, -⟩, -, -, -, h'⟩ := both_end (msg := callOf (envOf T (U256.toBeBytes R))
        SYSTEM_ADDRESS 44250 (wordBytes R)) (sub := .empty) rfl
      (enough _ 44250 (.ofBlock (Spec.System.freshWorld CODE)) .empty rfl rfl rfl
        (by show (wordBytes R).size < _; rw [size_wordBytes]; decide) hcode (by omega) (by decide))
      (set_exact (own := DEPLOYED_ADDRESS) rfl rfl (account_isSome hcode))
    have hfirst : firstPrice DEPLOYED_ADDRESS (callOf (envOf T (U256.toBeBytes R)) SYSTEM_ADDRESS
        44250 (wordBytes R)) (.ofBlock (Spec.System.freshWorld CODE)) .empty = 22100 :=
      fresh _ _ (by show T ≠ 0; decide)
    have hsecond : secondPrice DEPLOYED_ADDRESS (callOf (envOf T (U256.toBeBytes R)) SYSTEM_ADDRESS
        44250 (wordBytes R)) (.ofBlock (Spec.System.freshWorld CODE)) .empty = 22100 :=
      fresh _ _ (by show calldataHead (wordBytes R) ≠ 0; rw [calldataHead_wordBytes]; decide)
    rw [hfirst, hsecond, ite_eq_right (by decide), ite_eq_right (by simp [callOf]),
      ite_eq_left (by decide)] at h'
    exact absurd (h.1.symm.trans h'.1) (by simp)
  · intro h44251 msg gas state sub ht hc hs _ hcode hmin _
    refine Spec.consequence (set_exact ht hc (account_isSome hcode)) (fun _ h => h) ?_
    rintro evm ⟨ho, silent, -, h⟩
    have h1 : firstPrice DEPLOYED_ADDRESS msg state sub ≤ 22100 := storePrice_le _ _ _ _ _
    have h2 : secondPrice DEPLOYED_ADDRESS msg state sub ≤ 22100 := storePrice_le _ _ _ _ _
    rw [ite_eq_right (by omega), ite_eq_right (by simp [hs]), ite_eq_right (by omega)] at h
    exact ⟨⟨h.1, ho⟩, h.2.2, silent⟩

/-! ## Jump targets -/

/-- The valid jump destinations are exactly the four targets that the code uses. -/
theorem p_jump_destinations (d : Nat) :
    isValidJumpDest (validJumpDestinations CODE) d = true ↔ d ∈ [0x24, 0x3c, 0x49, 0x4d] := by
  rw [isValidJumpDest_CODE, CODE_NAT_eq, show NatCode.jumpDests _ CODE_SIZE = [0x24, 0x3c, 0x49, 0x4d] by decide +kernel]

end Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Floors
