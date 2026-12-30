import Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Floors
import Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Message

/-!
# The findings about one call, as theorems

Each theorem here is the evidence of one card of `docs/FINDINGS.md`. The cards about whole chains are
in `Proofs/System/Retention.lean`.
-/

namespace Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Leads

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (BlockState TransactionState)
open Eip4788BeaconRootVerify.Evm
open Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.System (freshWorld)
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Rules
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Get
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Set
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Message
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Example
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Floors

/-! ## The state that the witnesses share -/

/-- The contract is deployed and holds the pair `(T, R)`. -/
abbrev storedState : TransactionState := .ofBlock (pairWorld DEPLOYED_ADDRESS T R)

theorem stored_ts : storageOf storedState DEPLOYED_ADDRESS (tsSlot (ringIndex T)) = T := by
  rw [storageOf_pairWorld, setPair_tsSlot]

theorem stored_root : storageOf storedState DEPLOYED_ADDRESS (rootSlot (ringIndex T)) = R := by
  rw [storageOf_pairWorld, setPair_rootSlot]

theorem T_ne_zero : T ≠ 0 := by decide

/-- A call with no value can always be paid. -/
theorem free (env : BlockEnvironment TARGET_FORK) (caller : Address) (gas : Nat)
    (calldata : ByteArray) (state : TransactionState) :
    ValuePaid (callOf env caller gas calldata) state :=
  fun _ hv => absurd rfl hv

/-- The price of the lookup of `T` in the first call of a transaction. -/
theorem cost_stored : readCost DEPLOYED_ADDRESS storedState .empty (wordBytes T) = 4320 := by
  rw [readCost_stored T_ne_zero stored_ts, loadPrice_of_not_accessed (not_accessed_empty _ _),
    loadPrice_of_not_accessed (not_accessed_empty _ _)]

/-- `T + 12` is not stored: the slot of its index holds zero. -/
theorem next_not_stored :
    storageOf storedState DEPLOYED_ADDRESS (tsSlot (ringIndex (T + 12))) ≠ T + 12 := by
  rw [storageOf_pairWorld]
  decide +kernel

/-- A read of `t` by an ordinary account in the first call of a transaction, at every gas. -/
theorem user_read (gas : Nat) (t : U256) :
    ∃ ended, processMessage (Meter := Nat) TARGET_FORK
        (callOf (envOf T (U256.toBeBytes R)) USER gas (wordBytes t)) storedState .empty = .ok ended ∧
      Outcome gas (readCost DEPLOYED_ADDRESS storedState .empty (wordBytes t))
        (answer DEPLOYED_ADDRESS storedState (wordBytes t)) ended.val :=
  read_message (callOf_runs _ _ _ _) user_ne_system (deployed_pairWorld DEPLOYED_ADDRESS T R)
    (free _ _ _ _ _)

/-! ## `[INACCURACY-1]` The code has no ABI -/

/-- An ABI-encoded lookup, a 4-byte selector and then the timestamp, always reverts after 46 gas. -/
theorem p_abi_call_reverts (msg : Message TARGET_FORK) (state : TransactionState) (sub : Substate)
    (selector : ByteArray) (t : U256) (run : RunsContract msg) (hc : msg.caller ≠ SYSTEM_ADDRESS)
    (hcode : HoldsCode DEPLOYED_ADDRESS CODE state) (paid : ValuePaid msg state)
    (hsel : selector.size = 4) (hdata : msg.calldata = selector ++ wordBytes t)
    (hg : 46 ≤ msg.gas) :
    ∃ ended, processMessage (Meter := Nat) TARGET_FORK msg state sub = .ok ended ∧
      RevertsEmpty ended.val ∧ ended.val.gas = msg.gas - 46 := by
  have hsize : BitVec.ofNat 256 msg.calldata.size ≠ 32#256 := by
    rw [hdata, ByteArray.size_append, hsel, size_wordBytes]
    decide
  obtain ⟨ended, h, hq⟩ := read_message (sub := sub) run hc hcode paid
  have hcost : readCost DEPLOYED_ADDRESS state sub msg.calldata = 46 := by
    simp only [readCost, ne_eq, hsize, not_false_eq_true, ite_true]
  have hanswer : answer DEPLOYED_ADDRESS state msg.calldata = none := by
    simp only [answer, hsize, false_and, ite_false]
  rw [hcost, hanswer] at hq
  exact ⟨ended, h, hq.reverts hg⟩

/-- A call from `SYSTEM_ADDRESS` succeeds with any calldata at all, of any size. -/
theorem p_system_accepts_any_calldata (msg : Message TARGET_FORK) (state : TransactionState)
    (sub : Substate) (run : RunsContract msg) (hc : msg.caller = SYSTEM_ADDRESS)
    (hs : msg.isStatic = false) (hcode : HoldsCode DEPLOYED_ADDRESS CODE state)
    (paid : ValuePaid msg state) (hg : 44251 ≤ msg.gas) :
    ∃ ended, processMessage (Meter := Nat) TARGET_FORK msg state sub = .ok ended ∧
      ReturnsEmpty ended.val := by
  obtain ⟨ended, moved, s, stopped, h, -, -, ⟨ho, -, hq⟩, he⟩ :=
    message_runs (sub := sub) run.code (no_precompile run.codeAddress run.precompiles) paid
      (Q := fun moved s => SetPost msg msg.gas moved s)
      (fun moved s k _ => set_frame run.currentTarget hc (account_isSome (k.keeps hcode).1))
  obtain ⟨e1, e2, -⟩ := rollback_sees (state := state) stopped
  refine ⟨ended, h, ?_, ?_⟩
  · rw [he, e1]
    rcases hq with ⟨e, -⟩ | ⟨-, short⟩ | ⟨-, st⟩
    · exact e
    · omega
    · rw [hs] at st; cases st
  · rw [he, e2]; exact ho

/-! ## `[WEIRD-1]` Out of gas looks like "not found" -/

/-- A caller that sees only the success flag and the data cannot tell a stored root from a missing
one when the gas is short.

The contract holds the root of `T`, and nothing for `T + 12`.

* With 4,320 gas, the lookup of `T` returns the root.
* With 4,319 gas, it fails with no data.
* With 4,319 gas, the lookup of `T + 12` also fails with no data.

Only the gas that comes back differs: nothing in the second case, 2,115 in the third. -/
theorem p_out_of_gas_looks_missing :
    HoldsCode DEPLOYED_ADDRESS CODE storedState ∧
    (∃ found, processMessage (Meter := Nat) TARGET_FORK
        (callOf (envOf T (U256.toBeBytes R)) USER 4320 (wordBytes T)) storedState .empty = .ok found ∧
      ReturnsWord R found.val) ∧
    (∃ short, processMessage (Meter := Nat) TARGET_FORK
        (callOf (envOf T (U256.toBeBytes R)) USER 4319 (wordBytes T)) storedState .empty = .ok short ∧
      short.val.error ≠ none ∧ short.val.output = .empty ∧ short.val.gas = 0) ∧
    (∃ missing, processMessage (Meter := Nat) TARGET_FORK
        (callOf (envOf T (U256.toBeBytes R)) USER 4319 (wordBytes (T + 12))) storedState .empty =
          .ok missing ∧
      missing.val.error ≠ none ∧ missing.val.output = .empty ∧ missing.val.gas = 2115) := by
  have hcode := deployed_pairWorld DEPLOYED_ADDRESS T R
  refine ⟨hcode, ?_, ?_, ?_⟩
  · obtain ⟨ended, h, hq⟩ := user_read 4320 T
    rw [cost_stored, answer_stored T_ne_zero stored_ts, stored_root] at hq
    exact ⟨ended, h, (hq.returns (Nat.le_refl _)).1⟩
  · obtain ⟨ended, h, hq⟩ := user_read 4319 T
    rw [cost_stored] at hq
    obtain ⟨⟨he, ho⟩, h0⟩ := hq.short (by omega)
    exact ⟨ended, h, by simp [he], ho, h0⟩
  · obtain ⟨ended, h, hq⟩ := user_read 4319 (T + 12)
    rw [readCost_missing (by decide) next_not_stored, answer_missing next_not_stored,
      loadPrice_of_not_accessed (not_accessed_empty _ _)] at hq
    obtain ⟨⟨he, ho⟩, hrest⟩ := hq.reverts (by omega)
    exact ⟨ended, h, by simp [he], ho, hrest⟩

/-- A caller that forwards all the gas it can has at most 68 gas left after a false "not found".

`messageCallGas` is the rule that EthLib's interpreter uses for the gas of a call. The caller has
`left` gas. It pays `memoryCost` for memory and `extraGas` for the access to the contract, and passes
on `subCall`. By EIP-150 one 64th of the rest stays behind. If `subCall` is below the price of the
longest read, that 64th is at most 68. -/
theorem p_false_missing_leaves_68 (asked left memoryCost extraGas : Nat)
    (paid : extraGas + memoryCost ≤ left)
    (forwards : maxMessageCallGas (left - memoryCost - extraGas) ≤ asked)
    (short : (messageCallGas TARGET_FORK 0 asked left memoryCost extraGas).subCall < 4320) :
    left - (messageCallGas TARGET_FORK 0 asked left memoryCost extraGas).cost - memoryCost ≤ 68 := by
  have fork : TARGET_FORK ≥ .tangerineWhistle := by decide
  simp only [messageCallGas, messageCallGasUsing, fork, paid, true_and, ↓reduceIte,
    maxMessageCallGas] at *
  omega

/-! ## `[WEIRD-2]` Borrowed code answers from the storage of the borrower -/

/-- An account that borrows the code. -/
abbrev BORROWER : Address := Address.ofNat 0xb0b

/-- The contract is deployed and has never stored a root. The borrower holds 5 in slot 5 and `0xbad`
in slot 8196. -/
abbrev borrowerState : TransactionState := .ofBlock (pairWorld BORROWER 5 0xbad)

/-- A running frame of the borrower, with the timestamp 5 in the first word of its memory. -/
def borrowerFrame : Evm TARGET_FORK Nat :=
  { startFrame (callOf (envOf T (U256.toBeBytes R)) USER 100000 .empty) borrowerState .empty
      100000 with
    message := { callOf (envOf T (U256.toBeBytes R)) USER 100000 .empty with
      target := some BORROWER, currentTarget := BORROWER, codeAddress := some BORROWER }
    memory := wordBytes 5 }

/-- The operands of a call to the contract with the first word of memory as calldata. -/
def lookupOperands : CallOperands :=
  { gas := 50000, address := DEPLOYED_ADDRESS, value := 0, inputStart := 0, inputSize := 32,
    outputStart := 0, outputSize := 32 }

/-- The contract, as the callee of a call. -/
def contractCallee : Callee :=
  { codeAddress := DEPLOYED_ADDRESS, code := CODE, delegated := false, accessCost := 0 }

/-- The message that a call of kind `kind` sends from the frame of the borrower. -/
def borrowerCall (kind : CallKind) : Message TARGET_FORK :=
  callMessage kind lookupOperands contractCallee 50000 0 borrowerFrame

theorem borrowerCall_calldata (kind : CallKind) : (borrowerCall kind).calldata = wordBytes 5 := by
  have h := memoryReadBytes_whole (memory := wordBytes 5)
  rw [size_wordBytes] at h
  exact h

/-- **The same call, from the same frame, gets two answers.**

The contract has never stored a root, so a lookup by STATICCALL reverts. By DELEGATECALL, the code
reads the slots of the borrower and returns `0xbad` as a root. -/
theorem p_borrowed_code_answers :
    HoldsCode DEPLOYED_ADDRESS CODE borrowerState ∧
    (∀ slot, storageOf borrowerState DEPLOYED_ADDRESS slot = 0) ∧
    (∃ ended, processMessage (Meter := Nat) TARGET_FORK (borrowerCall .staticcall) borrowerState
        .empty = .ok ended ∧ RevertsEmpty ended.val) ∧
    (∃ ended, processMessage (Meter := Nat) TARGET_FORK (borrowerCall .delegatecall) borrowerState
        .empty = .ok ended ∧ ReturnsWord 0xbad ended.val) := by
  have other : DEPLOYED_ADDRESS ≠ BORROWER := by decide +kernel
  have hcode := deployed_pairWorld BORROWER 5 0xbad
  have empty := storageOf_pairWorld_of_ne other 5 0xbad
  refine ⟨hcode, empty, ?_, ?_⟩
  · have run : RunsContract (borrowerCall .staticcall) := ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨ended, h, hq⟩ := read_reverts (sub := .empty) run
      (by show BORROWER ≠ SYSTEM_ADDRESS; decide +kernel) hcode (fun _ hv => absurd rfl hv)
      (by decide) (by
        rw [borrowerCall_calldata]
        exact answer_missing (by rw [empty]; decide))
    exact ⟨ended, h, hq⟩
  · have hts : storageOf borrowerState BORROWER (tsSlot (ringIndex 5)) = 5 := by
      rw [storageOf_pairWorld, setPair_tsSlot]
    have hroot : storageOf borrowerState BORROWER (rootSlot (ringIndex 5)) = 0xbad := by
      rw [storageOf_pairWorld, setPair_rootSlot]
    obtain ⟨ended, stopped, h, ⟨-, -, hq⟩, he⟩ :=
      message_runs_free (msg := borrowerCall .delegatecall) (state := borrowerState) (sub := .empty)
        rfl (no_precompile rfl rfl) (fun hv => absurd hv.1 (by decide))
        (get_exact (own := BORROWER) rfl user_ne_system)
    rw [borrowerCall_calldata, answer_stored (by decide) hts, hroot,
      readCost_stored (by decide) hts, loadPrice_of_not_accessed (not_accessed_empty _ _),
      loadPrice_of_not_accessed (not_accessed_empty _ _)] at hq
    have hr := (hq.returns (by decide)).1
    rw [rollbackOnError_of_error_eq_none hr.1] at he
    exact ⟨ended, h, by rw [he]; exact hr⟩

/-! ## `[WEIRD-3]` `SYSTEM_ADDRESS` cannot read -/

/-- **A lookup from `SYSTEM_ADDRESS` succeeds with no data, even for a stored root.**

The two calls differ only in the caller. The ordinary account gets the root. `SYSTEM_ADDRESS` takes
the write path, which returns nothing. -/
theorem p_system_read_is_empty :
    HoldsCode DEPLOYED_ADDRESS CODE storedState ∧
    (∃ ended, processMessage (Meter := Nat) TARGET_FORK
        (callOf (envOf T (U256.toBeBytes R)) USER 50000 (wordBytes T)) storedState .empty =
          .ok ended ∧ ReturnsWord R ended.val) ∧
    (∃ ended, processMessage (Meter := Nat) TARGET_FORK
        (callOf (envOf T (U256.toBeBytes R)) SYSTEM_ADDRESS 50000 (wordBytes T)) storedState .empty =
          .ok ended ∧ ReturnsEmpty ended.val) := by
  have hcode := deployed_pairWorld DEPLOYED_ADDRESS T R
  refine ⟨hcode, ?_, ?_⟩
  · obtain ⟨ended, h, hq⟩ := user_read 50000 T
    rw [cost_stored, answer_stored T_ne_zero stored_ts, stored_root] at hq
    exact ⟨ended, h, (hq.returns (by omega)).1⟩
  · exact p_system_accepts_any_calldata _ _ _ (callOf_runs _ _ _ _) rfl rfl hcode
      (free _ _ _ _ _) (by decide)

/-! ## `[CHECK-3]` Half a pair exists inside the frame -/

/-- An SSTORE that changes a non-zero word of a cold slot, unchanged since the start of the
transaction, costs 5,000. -/
theorem storePrice_used {own : Address} {state : TransactionState} {sub : Substate}
    {slot old new : U256} (cold : ¬Accessed sub own slot.toBeBytes)
    (h0 : state.getStorageOriginal own slot.toBeBytes = old)
    (h1 : state.getStorage own slot.toBeBytes = old) (hold : old ≠ 0) (hnew : old ≠ new) :
    storePrice own state sub slot new = 5000 := by
  classical
  rw [storePrice_eq, h0, h1, ite_eq_right cold, ite_eq_left ⟨rfl, hnew⟩, ite_eq_right hold]

/-- The root stored beside `T - 8191`, which has the same index as `T`. -/
abbrev OLD : U256 := 0x01d#256

/-- The contract holds the pair `(T - 8191, OLD)`. -/
abbrev oldState : TransactionState := .ofBlock (pairWorld DEPLOYED_ADDRESS (T - 8191) OLD)

/-- The call of the protocol in the block `T`, with 10,050 gas. -/
abbrev shortStore : Message TARGET_FORK :=
  callOf (envOf T (U256.toBeBytes R)) SYSTEM_ADDRESS 10050 (wordBytes R)

/-- **Inside the frame, the code can leave a new timestamp beside an old root.**

The contract holds a root of an older block with the same index as `T`. The call of the protocol for
`T` gets one gas less than the 10,051 that it needs here. When its frame stops, a lookup of `T` on
the state of that frame would return the root of the older block, which is the wrong answer that
I-2 and I-3 forbid.

Only the rollback of the failed message prevents it: after the message, the storage is the old one.
The protocol gives this call 30,000,000 gas, so on a real chain the frame never stops there. -/
theorem p_half_pair_inside_the_frame :
    RunsContract shortStore ∧ HoldsCode DEPLOYED_ADDRESS CODE oldState ∧
    lookup (storageOf oldState DEPLOYED_ADDRESS) (wordBytes T) = none ∧
    Spec TARGET_FORK (Start shortStore shortStore.gas oldState .empty) (fun evm =>
      RunsOutOfGas evm ∧
        lookup (storageOf evm.state DEPLOYED_ADDRESS) (wordBytes T) = some OLD) ∧
    (∃ ended, processMessage (Meter := Nat) TARGET_FORK shortStore oldState .empty = .ok ended ∧
      ended.val.error = some .outOfGas ∧ SameStorage oldState ended.val.state) := by
  have run : RunsContract shortStore := callOf_runs _ _ _ _
  have hcode := deployed_pairWorld DEPLOYED_ADDRESS (T - 8191) OLD
  have index : ringIndex (T - 8191) = ringIndex T := by decide +kernel
  have hts : storageOf oldState DEPLOYED_ADDRESS (tsSlot (ringIndex T)) = T - 8191 := by
    rw [← index, storageOf_pairWorld, setPair_tsSlot]
  have hroot : storageOf oldState DEPLOYED_ADDRESS (rootSlot (ringIndex T)) = OLD := by
    rw [← index, storageOf_pairWorld, setPair_rootSlot]
  -- Each of the two SSTOREs costs 5,000.
  have hfirst : firstPrice DEPLOYED_ADDRESS shortStore oldState .empty = 5000 :=
    storePrice_used (not_accessed_empty _ _) (by rw [original_eq]; exact hts) hts (by decide)
      (by decide)
  have hsecond : secondPrice DEPLOYED_ADDRESS shortStore oldState .empty = 5000 := by
    refine storePrice_used (not_accessed_empty _ _) (by rw [original_eq]; exact hroot) hroot
      (by decide) ?_
    show OLD ≠ calldataHead (wordBytes R)
    rw [calldataHead_wordBytes]
    decide
  have frame := set_exact (msg := shortStore) (gas := shortStore.gas) (state := oldState)
    (sub := .empty) (own := DEPLOYED_ADDRESS) rfl rfl (account_isSome hcode)
  rw [hfirst, hsecond] at frame
  have half : Spec TARGET_FORK (Start shortStore shortStore.gas oldState .empty) (fun evm =>
      RunsOutOfGas evm ∧
        lookup (storageOf evm.state DEPLOYED_ADDRESS) (wordBytes T) = some OLD) := by
    refine Spec.consequence frame (fun _ h => h) ?_
    rintro evm ⟨ho, -, -, h⟩
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at h
    refine ⟨⟨h.1, ho⟩, ?_⟩
    rw [lookup_eq_some_iff, calldataHead_wordBytes, h.2.2.1.1, h.2.2.1.1]
    refine ⟨size_wordBytes T, T_ne_zero, ite_eq_left rfl, ?_⟩
    exact (ite_eq_right (rootSlot_ne_tsSlot T)).trans hroot
  refine ⟨run, hcode, ?_, half, ?_⟩
  · simp only [lookup, calldataHead_wordBytes, hts]
    rw [ite_eq_right]
    rintro ⟨-, -, e⟩
    exact absurd e (by decide)
  · obtain ⟨ended, stopped, h, ⟨⟨he, -⟩, -⟩, hv⟩ := message_runs_free (sub := .empty)
      (state := oldState) run.code (no_precompile run.codeAddress run.precompiles)
      (fun hv => absurd rfl hv.2) half
    have err : ended.val.error = some .outOfGas := by
      rw [hv]; exact (rollback_sees stopped).1.trans he
    refine ⟨ended, h, err, ?_⟩
    rcases (set_ends run rfl hcode h).2 with ⟨e, -⟩ | ⟨-, same⟩
    · rw [err] at e; cases e
    · exact same

end Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Leads
