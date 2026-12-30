import Eip4788BeaconRootVerify.Proofs.System

/-!
# Verification Summary for `eip4788-beacon-root`

Export every final theorem (system-wide proofs, per-contract specs, security invariants,
and counterexample refutations) from `Proofs/` here, and list EVERY theorem in `Test/Axioms.lean`.

1. The locked obligations of `Spec/obligations.json`. Each statement is the locked constant.
2. What the code does at every gas, with exact prices. This is stronger than the obligations ask.
3. The findings of `docs/FINDINGS.md`. Each name starts with the ID of its card or quirk.
4. Witnesses: the assumptions that the locked obligations make about other calls can hold.
5. Whole transactions and whole blocks, as EthLib runs them.
6. The chain covers the blocks that EthLib runs: the steps with no system call or transaction, and a
   start in the middle of the contract's history.
7. Lookups in the middle of a transaction, by a contract or by the transaction itself.
-/

namespace Eip4788BeaconRootVerify.Summary

/-! ## 1. The locked obligations -/

theorem all_pinned_code_sizes : Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot.CODE.size = Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot.CODE_SIZE :=
  Eip4788BeaconRootVerify.Proofs.System.all_pinned_code_sizes

theorem Eip4788BeaconRoot_f1_set : Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot.f1_set :=
  Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Set.p_f1_set

theorem Eip4788BeaconRoot_f1_set_atomic : Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot.f1_set_atomic :=
  Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Message.p_f1_set_atomic

theorem Eip4788BeaconRoot_f2_get_returns : Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot.f2_get_returns :=
  Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Get.p_f2_get_returns

theorem Eip4788BeaconRoot_f2_get_reverts : Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot.f2_get_reverts :=
  Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Get.p_f2_get_reverts

theorem Eip4788BeaconRoot_f2_get_sound : Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot.f2_get_sound :=
  Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Get.p_f2_get_sound

theorem Eip4788BeaconRoot_i1_write_authority : Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot.i1_write_authority :=
  Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Message.p_i1_write_authority

theorem Eip4788BeaconRoot_i2_pairing : Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot.i2_pairing :=
  Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Message.p_i2_pairing

theorem Eip4788BeaconRoot_i3_correct_answer : Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot.i3_correct_answer :=
  Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Message.p_i3_correct_answer

theorem Eip4788BeaconRoot_i3_available : Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot.i3_available :=
  Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Message.p_i3_available

theorem Eip4788BeaconRoot_i4_zero_never_valid : Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot.i4_zero_never_valid :=
  Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Get.p_i4_zero_never_valid

theorem Eip4788BeaconRoot_i5_slot_range : Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot.i5_slot_range :=
  Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Set.p_i5_slot_range

theorem System_protocol_call_stores_root : Eip4788BeaconRootVerify.Spec.System.protocol_call_stores_root :=
  Eip4788BeaconRootVerify.Proofs.System.Calls.p_protocol_call_stores_root

theorem System_user_transaction_cannot_write : Eip4788BeaconRootVerify.Spec.System.user_transaction_cannot_write :=
  Eip4788BeaconRootVerify.Proofs.System.Calls.p_user_transaction_cannot_write

theorem System_other_system_call_cannot_write : Eip4788BeaconRootVerify.Spec.System.other_system_call_cannot_write :=
  Eip4788BeaconRootVerify.Proofs.System.Calls.p_other_system_call_cannot_write

theorem System_end_to_end_storage : Eip4788BeaconRootVerify.Spec.System.end_to_end_storage :=
  Eip4788BeaconRootVerify.Proofs.System.Chain.p_end_to_end_storage

theorem System_end_to_end_correct_answer : Eip4788BeaconRootVerify.Spec.System.end_to_end_correct_answer :=
  Eip4788BeaconRootVerify.Proofs.System.Chain.p_end_to_end_correct_answer

theorem System_end_to_end_available : Eip4788BeaconRootVerify.Spec.System.end_to_end_available :=
  Eip4788BeaconRootVerify.Proofs.System.Chain.p_end_to_end_available

theorem System_non_vacuous : Eip4788BeaconRootVerify.Spec.System.non_vacuous :=
  Eip4788BeaconRootVerify.Proofs.System.Witness.p_non_vacuous

/-! ## 2. What the code does, at every gas -/

section
open EthLib.Base (Fork U256 Address Hash32)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Blocks (BodyState CONSOLIDATION_REQUEST_CONTRACT HISTORY_STORAGE_CONTRACT
  WITHDRAWAL_REQUEST_CONTRACT Withdrawal payRewards readRequests runAsTransaction startSystemCalls
  withdrawalState)
open EthLib.Execution.Transactions (FirstFrame HasCodes Included Transaction TransactionAll
  TransactionOutput TransactionRun allocateGas paidWrites prepareFirstFrame processTransaction
  startSubstate)
open Eip4788BeaconRootVerify.Evm
open Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.System
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Get (Outcome ReadEnds answer readCost)
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Set (WriteEnds firstPrice secondPrice)
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Floors (EnoughToAnswer EnoughToRevert
  EnoughToStore R T)
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Example (USER callOf envOf)
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Leads (OLD borrowerCall borrowerState oldState
  shortStore storedState)
open Eip4788BeaconRootVerify.Proofs.System.OtherCalls (HistoryDeployed QueueReady Started)
open Eip4788BeaconRootVerify.Proofs.System.Transactions (LookupTransaction)
open Eip4788BeaconRootVerify.Proofs.System.Retention (oneMissedSlot slotBlock slotTime)

/-- How a read ends, at every gas and for every calldata, storage and set of warm slots.

`own` is the account whose storage the frame uses, so this covers an account that borrows the code.
`ReadEnds` fixes the answer, the gas that is left, and that nothing was written. -/
theorem read_frame_exact {msg : Message TARGET_FORK} {gas : Nat} {state : TransactionState}
    {sub : Substate} {own : Address} (hown : msg.currentTarget = own)
    (hcaller : msg.caller ≠ SYSTEM_ADDRESS) :
    Spec TARGET_FORK (Start msg gas state sub)
      (ReadEnds own state sub gas (readCost own state sub msg.calldata)
        (answer own state msg.calldata)) :=
  Proofs.Eip4788BeaconRoot.Get.get_exact hown hcaller

/-- How a write ends, at every gas, static or not. `WriteEnds` lists the four ranges of gas. -/
theorem write_frame_exact {msg : Message TARGET_FORK} {gas : Nat} {state : TransactionState}
    {sub : Substate} {own : Address} (hown : msg.currentTarget = own)
    (hcaller : msg.caller = SYSTEM_ADDRESS)
    (hacc : (state.getAccountOptional own).isSome = true) :
    Spec TARGET_FORK (Start msg gas state sub)
      (WriteEnds own msg state sub gas (firstPrice own msg state sub)
        (secondPrice own msg state sub)) :=
  Proofs.Eip4788BeaconRoot.Set.set_exact hown hcaller hacc

/-- What the caller of a read sees, at every gas and with any value that it can pay. -/
theorem read_message_exact {msg : Message TARGET_FORK} {state : TransactionState} {sub : Substate}
    (run : RunsContract msg) (hcaller : msg.caller ≠ SYSTEM_ADDRESS)
    (hcode : HoldsCode DEPLOYED_ADDRESS CODE state) (paid : ValuePaid msg state) :
    ∃ ended, processMessage (Meter := Nat) TARGET_FORK msg state sub = .ok ended ∧
      Outcome msg.gas (readCost DEPLOYED_ADDRESS state sub msg.calldata)
        (answer DEPLOYED_ADDRESS state msg.calldata) ended.val :=
  Proofs.Eip4788BeaconRoot.Message.read_message run hcaller hcode paid

/-- The valid jump destinations are exactly the four targets that the code uses. -/
theorem jump_destinations (d : Nat) :
    isValidJumpDest (validJumpDestinations CODE) d = true ↔ d ∈ [0x24, 0x3c, 0x49, 0x4d] :=
  Proofs.Eip4788BeaconRoot.Floors.p_jump_destinations d

/-- The contract makes no external call. A message that runs `CODE` reaches only its own frame, and
no step of that frame sends a message. -/
theorem no_external_call (msg : Message TARGET_FORK) (state : TransactionState) (sub : Substate)
    (gas : Nat) (hcode : msg.code = CODE) (reached : Evm TARGET_FORK Nat)
    (h : RunReaches TARGET_FORK Nat (.call msg state sub gas) reached) :
    reached.message = msg ∧
      ∀ caller message resume, step TARGET_FORK reached ≠ .ok (.child caller message resume) :=
  Proofs.Eip4788BeaconRoot.NoCalls.p_no_external_call msg state sub gas hcode reached h

/-- The pinned code is, byte for byte, the code that EthLib transcribes from EIP-4788. -/
theorem pinned_code_is_eip_code : CODE = EthLib.Execution.Blocks.BeaconRoots.CODE :=
  Proofs.Eip4788BeaconRoot.NoCalls.p_code_is_eip

/-! ## 3. The findings -/

/-- `[INACCURACY-1]` An ABI-encoded lookup, a selector and then the timestamp, always reverts. -/
theorem inaccuracy_1_abi_call_reverts (msg : Message TARGET_FORK) (state : TransactionState)
    (sub : Substate) (selector : ByteArray) (t : U256) (run : RunsContract msg)
    (hcaller : msg.caller ≠ SYSTEM_ADDRESS) (hcode : HoldsCode DEPLOYED_ADDRESS CODE state)
    (paid : ValuePaid msg state) (hselector : selector.size = 4)
    (hcalldata : msg.calldata = selector ++ wordBytes t) (hgas : 46 ≤ msg.gas) :
    ∃ ended, processMessage (Meter := Nat) TARGET_FORK msg state sub = .ok ended ∧
      RevertsEmpty ended.val ∧ ended.val.gas = msg.gas - 46 :=
  Proofs.Eip4788BeaconRoot.Leads.p_abi_call_reverts msg state sub selector t run hcaller hcode paid
    hselector hcalldata hgas

/-- `[INACCURACY-1]` From `SYSTEM_ADDRESS`, a call succeeds with any calldata, of any size. -/
theorem inaccuracy_1_system_accepts_any_calldata (msg : Message TARGET_FORK)
    (state : TransactionState) (sub : Substate) (run : RunsContract msg)
    (hcaller : msg.caller = SYSTEM_ADDRESS) (hstatic : msg.isStatic = false)
    (hcode : HoldsCode DEPLOYED_ADDRESS CODE state) (paid : ValuePaid msg state)
    (hgas : 44251 ≤ msg.gas) :
    ∃ ended, processMessage (Meter := Nat) TARGET_FORK msg state sub = .ok ended ∧
      ReturnsEmpty ended.val :=
  Proofs.Eip4788BeaconRoot.Leads.p_system_accepts_any_calldata msg state sub run hcaller hstatic hcode
    paid hgas

/-- `[INACCURACY-2]` On any chain, a lookup of `t` succeeds exactly when the newest block with the
index of `t` has the timestamp `t`. The time of the lookup is no part of the condition. -/
theorem inaccuracy_2_expires_when_overwritten (blocks : List (BlockEnvironment TARGET_FORK))
    (state : BlockState) (chain : ChainRun blocks state) (t : U256) (ht : t ≠ 0)
    (now : TransactionState) (hcode : SystemDeployed now) (same : SameStorage (.ofBlock state) now)
    (msg : Message TARGET_FORK) (sub : Substate) (run : RunsContract msg)
    (hcaller : msg.caller ≠ SYSTEM_ADDRESS) (hcalldata : msg.calldata = wordBytes t)
    (paid : ValuePaid msg now) (hgas : 4320 ≤ msg.gas) :
    ∃ ended, processMessage (Meter := Nat) TARGET_FORK msg now sub = .ok ended ∧
      (ended.val.error = none ↔ ∃ env, Recent blocks env ∧ env.timestamp = t) :=
  Proofs.System.Retention.p_expires_when_overwritten blocks state chain t ht now hcode same msg sub
    run hcaller hcalldata paid hgas

/-- `[INACCURACY-2]` A chain with one missed slot, on which a root is readable 196,572 seconds (54.6
hours) after its block, while the root of the next block is not. -/
theorem inaccuracy_2_old_root_still_readable :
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
        RevertsEmpty ended.val) :=
  Proofs.System.Retention.p_old_root_still_readable

/-- `[WEIRD-1]` With one gas less than it needs, the lookup of a stored root fails with no data, as
the lookup of a missing one does. Only the gas that comes back differs. -/
theorem weird_1_out_of_gas_looks_missing :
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
      missing.val.error ≠ none ∧ missing.val.output = .empty ∧ missing.val.gas = 2115) :=
  Proofs.Eip4788BeaconRoot.Leads.p_out_of_gas_looks_missing

/-- `[WEIRD-1]` A caller with `left` gas makes a lookup with no value and forwards all the gas it can.
If the call gets too little for the longest read, the caller itself keeps at most 68 gas.

`messageCallGas` is the rule of EthLib's interpreter for the gas of a call, with the limit of EIP-150.
The bound says nothing about the callers further out, which keep one 64th of a larger amount. -/
theorem weird_1_false_missing_leaves_68 (asked left memoryCost extraGas : Nat)
    (paid : extraGas + memoryCost ≤ left)
    (forwards : maxMessageCallGas (left - memoryCost - extraGas) ≤ asked)
    (short : (messageCallGas TARGET_FORK 0 asked left memoryCost extraGas).subCall < 4320) :
    left - (messageCallGas TARGET_FORK 0 asked left memoryCost extraGas).cost - memoryCost ≤ 68 :=
  Proofs.Eip4788BeaconRoot.Leads.p_false_missing_leaves_68 asked left memoryCost extraGas paid
    forwards short

/-- `[WEIRD-2]` The contract has never stored a root. The same call from the same frame reverts by
STATICCALL, and by DELEGATECALL returns `0xbad`, a word of the borrower's own storage. -/
theorem weird_2_borrowed_code_answers :
    HoldsCode DEPLOYED_ADDRESS CODE borrowerState ∧
    (∀ slot, storageOf borrowerState DEPLOYED_ADDRESS slot = 0) ∧
    (∃ ended, processMessage (Meter := Nat) TARGET_FORK (borrowerCall .staticcall) borrowerState
        .empty = .ok ended ∧ RevertsEmpty ended.val) ∧
    (∃ ended, processMessage (Meter := Nat) TARGET_FORK (borrowerCall .delegatecall) borrowerState
        .empty = .ok ended ∧ ReturnsWord 0xbad ended.val) :=
  Proofs.Eip4788BeaconRoot.Leads.p_borrowed_code_answers

/-- `[WEIRD-3]` The lookup of a stored root returns the root to an ordinary account, and succeeds
with no data for `SYSTEM_ADDRESS`. -/
theorem weird_3_system_read_is_empty :
    HoldsCode DEPLOYED_ADDRESS CODE storedState ∧
    (∃ ended, processMessage (Meter := Nat) TARGET_FORK
        (callOf (envOf T (U256.toBeBytes R)) USER 50000 (wordBytes T)) storedState .empty =
          .ok ended ∧ ReturnsWord R ended.val) ∧
    (∃ ended, processMessage (Meter := Nat) TARGET_FORK
        (callOf (envOf T (U256.toBeBytes R)) SYSTEM_ADDRESS 50000 (wordBytes T)) storedState .empty =
          .ok ended ∧ ReturnsEmpty ended.val) :=
  Proofs.Eip4788BeaconRoot.Leads.p_system_read_is_empty

/-- Quirk Q-4 of the threat model: ether that is sent with a call that succeeds stays in the contract.
A call that fails gives it back. No other balance changes, at any address. -/
theorem quirk_4_value_stays {msg : Message TARGET_FORK} {state : TransactionState} {sub : Substate}
    {ended} (run : RunsContract msg) (hcode : HoldsCode DEPLOYED_ADDRESS CODE state)
    (hmoves : msg.shouldTransferValue = true)
    (h : processMessage (Meter := Nat) TARGET_FORK msg state sub = .ok ended) (address : Address) :
    if ended.val.error = none then
      ended.val.state.balanceOf address + (if msg.caller = address then msg.value.toNat else 0) =
        state.balanceOf address + if DEPLOYED_ADDRESS = address then msg.value.toNat else 0
    else ended.val.state.balanceOf address = state.balanceOf address :=
  Proofs.Eip4788BeaconRoot.Message.p_value_stays run hcode hmoves h address

/-- `[CHECK-3]` A write that runs out of gas between its two SSTOREs leaves a new timestamp beside an
old root in its frame. The rollback of the message removes it. -/
theorem check_3_half_pair_inside_the_frame :
    RunsContract shortStore ∧ HoldsCode DEPLOYED_ADDRESS CODE oldState ∧
    lookup (storageOf oldState DEPLOYED_ADDRESS) (wordBytes T) = none ∧
    Spec TARGET_FORK (Start shortStore shortStore.gas oldState .empty) (fun evm =>
      RunsOutOfGas evm ∧
        lookup (storageOf evm.state DEPLOYED_ADDRESS) (wordBytes T) = some OLD) ∧
    (∃ ended, processMessage (Meter := Nat) TARGET_FORK shortStore oldState .empty = .ok ended ∧
      ended.val.error = some .outOfGas ∧ SameStorage oldState ended.val.state) :=
  Proofs.Eip4788BeaconRoot.Leads.p_half_pair_inside_the_frame

/-- `[CHECK-8]` 4,320 gas is the least bound that is enough for every valid lookup. -/
theorem check_8_answer_floor (minGas : Nat) : EnoughToAnswer minGas ↔ 4320 ≤ minGas :=
  Proofs.Eip4788BeaconRoot.Floors.p_answer_floor minGas

/-- `[CHECK-8]` 2,204 gas is the least bound that is enough for every invalid lookup to revert. -/
theorem check_8_revert_floor (minGas : Nat) : EnoughToRevert minGas ↔ 2204 ≤ minGas :=
  Proofs.Eip4788BeaconRoot.Floors.p_revert_floor minGas

/-- `[CHECK-8]` 44,251 gas is the least bound that is enough for every call of the protocol. -/
theorem check_8_store_floor (minGas : Nat) : EnoughToStore minGas ↔ 44251 ≤ minGas :=
  Proofs.Eip4788BeaconRoot.Floors.p_store_floor minGas

/-! ## 4. The assumptions about the rest of the system can hold -/

/-- `OtherSystemCall` holds of the call that each block makes to the contract of EIP-2935, whatever
its calldata, on every block state that holds the code of EIP-2935. -/
theorem witness_eip2935_call (env : BlockEnvironment TARGET_FORK) (block : BlockState)
    (calldata : ByteArray) (hcode : HistoryDeployed (.ofBlock block))
    (hnumber : env.number < 2 ^ 256) :
    OtherSystemCall env block HISTORY_STORAGE_CONTRACT.address calldata :=
  Proofs.System.OtherCalls.p_history_call_is_other env block calldata hcode hnumber

/-- `UserTransaction` holds of every direct call by an ordinary sender that sets no delegation, with
any calldata, value and gas. `apart` excludes a Keccak-256 collision of a stored word with `CODE`. -/
theorem witness_direct_call {env : BlockEnvironment TARGET_FORK} {block : BlockState}
    {included : Included} {tx : Transaction} {out : TransactionOutput}
    (hcode : SystemDeployed (.ofBlock block)) (target : tx.to = some DEPLOYED_ADDRESS)
    (noAuths : tx.authorizations = []) (hsender : included.sender ≠ SYSTEM_ADDRESS)
    (apart : ∀ slot, ¬Collides CODE (wordBytes (storageOf (.ofBlock block) DEPLOYED_ADDRESS slot))) :
    UserTransaction env block included tx out :=
  Proofs.System.Transactions.p_direct_call_is_user_transaction hcode target noAuths hsender apart

/-- All these assumptions hold together in one concrete block. The four system contracts of Fusaka
are deployed with empty storage. The block runs its two first system calls, a user reads the root of
the block in a transaction, and the block runs its two last system calls. The root is still there. -/
theorem witness_whole_block (parentHash : Hash32) :
    ChainRun [] Proofs.System.WholeBlock.genesis ∧
    ∃ (after : BodyState) (out : TransactionOutput),
      startSystemCalls Proofs.System.WholeBlock.block parentHash
        (.init Proofs.System.WholeBlock.genesis) = .ok after ∧
      processTransaction Proofs.System.WholeBlock.block after.blockState
        Proofs.System.WholeBlock.included Proofs.System.WholeBlock.lookupTx = .ok out ∧
      out.error = none ∧
      out.messageOutput = rootBytes (parentRoot Proofs.System.WholeBlock.block) ∧
      UserTransaction Proofs.System.WholeBlock.block after.blockState
        Proofs.System.WholeBlock.included Proofs.System.WholeBlock.lookupTx out ∧
      ∀ body : BodyState, body.blockState = out.block →
        ∃ ended, readRequests Proofs.System.WholeBlock.block body = .ok ended ∧
          ChainRun [Proofs.System.WholeBlock.block] ended.body.blockState ∧
          lookup (storageOf (.ofBlock ended.body.blockState) DEPLOYED_ADDRESS)
              (wordBytes Proofs.System.WholeBlock.block.timestamp) =
            some (rootWord (parentRoot Proofs.System.WholeBlock.block)) :=
  Proofs.System.WholeBlock.p_whole_block parentHash

/-- `UserTransaction` can also hold when a contract makes the lookup. The start of a concrete block has
stored its root. In that block a user calls a small contract, the wrapper, which asks for the root
with `STATICCALL` and passes the answer on. The transaction returns the root, and one of its frames
makes a lookup that succeeds, so the theorems of section 7 say something about it. -/
theorem witness_nested_lookup :
    ChainRun [Proofs.System.NestedLookup.block] Proofs.System.NestedLookup.world ∧
    Proofs.System.NestedLookup.wrapperTx.to = some Proofs.System.NestedLookup.WRAPPER_ADDRESS ∧
    Proofs.System.NestedLookup.WRAPPER_ADDRESS ≠ DEPLOYED_ADDRESS ∧
    ∃ out, processTransaction Proofs.System.NestedLookup.block Proofs.System.NestedLookup.world
        Proofs.System.NestedLookup.included Proofs.System.NestedLookup.wrapperTx = .ok out ∧
      out.error = none ∧
      out.messageOutput = rootBytes (parentRoot Proofs.System.NestedLookup.block) ∧
      UserTransaction Proofs.System.NestedLookup.block Proofs.System.NestedLookup.world
        Proofs.System.NestedLookup.included Proofs.System.NestedLookup.wrapperTx out ∧
      ¬TransactionAll Nat (fun frame => ¬Proofs.System.NestedLookup.LooksUp frame)
        Proofs.System.NestedLookup.block Proofs.System.NestedLookup.world
        Proofs.System.NestedLookup.included Proofs.System.NestedLookup.wrapperTx out :=
  Proofs.System.NestedLookup.p_nested_lookup

/-! ## 5. Whole transactions and whole blocks -/

/-- The start of a block, with its calls to EIP-4788 and to EIP-2935. Both calls run to their end.
`Started` says that the storage of the contract gets the new pair and is otherwise as before. -/
theorem block_start_stores_root (env : BlockEnvironment TARGET_FORK) (parentHash : Hash32)
    (body : BodyState) (codes : HasCodes (.ofBlock body.blockState))
    (hcode : SystemDeployed (.ofBlock body.blockState))
    (history : HistoryDeployed (.ofBlock body.blockState))
    (hpos : 1 ≤ env.number) (hnumber : env.number < 2 ^ 256) :
    ∃ after, startSystemCalls env parentHash body = .ok after ∧ Started env body after :=
  Proofs.System.OtherCalls.p_block_start env parentHash body codes hcode history hpos hnumber

/-- The end of a block, with its calls to EIP-7002 and to EIP-7251. Both calls run to their end, and
the code and the storage of the contract stay as they were. -/
theorem block_end_keeps_contract (env : BlockEnvironment TARGET_FORK) (body : BodyState)
    (codes : HasCodes (.ofBlock body.blockState)) (hcode : SystemDeployed (.ofBlock body.blockState))
    (withdrawals : QueueReady WITHDRAWAL_REQUEST_CONTRACT.address
      EthLib.Execution.Blocks.WithdrawalRequests.CODE (.ofBlock body.blockState))
    (consolidations : QueueReady CONSOLIDATION_REQUEST_CONTRACT.address
      EthLib.Execution.Blocks.ConsolidationRequests.CODE (.ofBlock body.blockState)) :
    ∃ after, readRequests env body = .ok after ∧
      SystemDeployed (.ofBlock after.body.blockState) ∧
      SameStorage (.ofBlock body.blockState) (.ofBlock after.body.blockState) ∧
      ∀ blocks, ChainRun blocks body.blockState → ChainRun blocks after.body.blockState :=
  Proofs.System.OtherCalls.p_block_end env body codes hcode withdrawals consolidations

/-- A user transaction that asks for a stored timestamp succeeds, and its output is the root.
`LookupTransaction` lists what a block checks before it includes the transaction. -/
theorem lookup_transaction_returns_root {env : BlockEnvironment TARGET_FORK} {block : BlockState}
    {included : Included} {tx : Transaction} {t root : U256}
    (hcode : SystemDeployed (.ofBlock block))
    (stored : lookup (storageOf (.ofBlock block) DEPLOYED_ADDRESS) (wordBytes t) = some root)
    (asks : LookupTransaction env block included tx t) :
    ∃ out, processTransaction env block included tx = .ok out ∧
      out.error = none ∧ out.messageOutput = wordBytes root :=
  Proofs.System.Transactions.p_lookup_transaction hcode stored asks

/-- A block stores its root before its transactions run, so each of them can already read it. -/
theorem root_readable_in_its_block (env : BlockEnvironment TARGET_FORK) (parentHash : Hash32)
    (body : BodyState) (codes : HasCodes (.ofBlock body.blockState))
    (hcode : SystemDeployed (.ofBlock body.blockState))
    (history : HistoryDeployed (.ofBlock body.blockState))
    (hpos : 1 ≤ env.number) (hnumber : env.number < 2 ^ 256) (htime : env.timestamp ≠ 0) :
    ∃ after, startSystemCalls env parentHash body = .ok after ∧ Started env body after ∧
      ∀ (included : Included) (tx : Transaction),
        LookupTransaction env after.blockState included tx env.timestamp →
        ∃ out, processTransaction env after.blockState included tx = .ok out ∧
          out.error = none ∧ out.messageOutput = rootBytes (parentRoot env) :=
  Proofs.System.WholeBlock.p_readable_in_its_block env parentHash body codes hcode history hpos
    hnumber htime

/-! ## 6. The chain covers the blocks that EthLib runs

EthLib's block body runs the first system calls, the transactions, the withdrawals, the last system
calls and the rewards. Then the next block starts. The system calls and the transactions have
constructors of `ChainRun`. Each of the other three is a step of the chain too. -/

/-- The withdrawals of a block keep the code and the storage of the contract. -/
theorem withdrawals_continue_chain {blocks : List (BlockEnvironment TARGET_FORK)}
    {body after : BodyState} {list : List Withdrawal} {tx : TransactionState}
    (run : ChainRun blocks body.blockState)
    (h : withdrawalState TARGET_FORK body.blockState list = .ok tx)
    (joined : body.joinCall tx = .ok after) : ChainRun blocks after.blockState :=
  Proofs.System.Chain.p_withdrawals run h joined

/-- The rewards of a block keep them too. EthLib runs this step at every fork. From Paris it pays
nothing. -/
theorem rewards_continue_chain {blocks : List (BlockEnvironment TARGET_FORK)}
    {block block' : BlockState} {coinbase : Address} {number : Nat} {ommers : List (Address × Nat)}
    (run : ChainRun blocks block)
    (h : runAsTransaction block (fun tx => payRewards TARGET_FORK tx coinbase number ommers) =
      .ok block') : ChainRun blocks block' :=
  Proofs.System.Chain.p_rewards run h

/-- The next block starts from the state that this block leaves, with no writes of its own yet. -/
theorem next_block_continues_chain {blocks : List (BlockEnvironment TARGET_FORK)}
    {block : BlockState} (run : ChainRun blocks block) :
    ChainRun blocks { preState := block.applyChanges, accountWrites := ∅, storageWrites := ∅,
                      codeWrites := ∅, storageClears := ∅ } :=
  Proofs.System.Chain.p_next_block run

/-- A chain can start from any storage that F-1 calls wrote. `ChainRun` starts at empty storage and
runs every block at the target fork, but the contract is older than that fork. So take a state that
holds the code, and whose storage is what a list of F-1 calls wrote. It is the state of a chain whose
blocks made exactly these calls, and every theorem about chains holds of it. -/
theorem chain_from_history (history : List SetCall) (state : BlockState)
    (hcode : SystemDeployed (.ofBlock state))
    (written : ∀ slot, storageOf (.ofBlock state) DEPLOYED_ADDRESS slot = replay history slot) :
    ∃ blocks, setCalls blocks = history ∧ ChainRun blocks state :=
  Proofs.System.Retention.p_chain_from_history history state hcode written

/-! ## 7. Lookups in the middle of a transaction

`TransactionAll` ranges over every frame that a transaction reaches, at any depth. A frame that sends
a message takes a `step` to `.child caller message resume`, and the message runs in the state of
`caller`. No frame sends the first message of a transaction, so the two `direct_transaction` theorems
are about that message. -/

/-- In the middle of any user transaction the contract is as it was before. Whenever a frame of the
transaction sends a message, the contract holds its code and the storage of the block state. If the
message goes to the contract, it is a call that runs it. If the call starts, `SYSTEM_ADDRESS` is not
the caller. -/
theorem mid_transaction {env : BlockEnvironment TARGET_FORK} {block : BlockState}
    {included : Included} {tx : Transaction} {out : TransactionOutput}
    (deployed : SystemDeployed (.ofBlock block)) (user : UserTransaction env block included tx out) :
    TransactionAll Nat (fun sender => ∀ caller message resume,
      step TARGET_FORK sender = .ok (.child caller message resume) →
        SystemDeployed caller.state ∧ SameStorage (.ofBlock block) caller.state ∧
          (message.currentTarget = DEPLOYED_ADDRESS →
            RunsContract message ∧ message.calldata.size < 2 ^ 256 ∧
              (sender.running = true → ValuePaid message caller.state →
                message.caller ≠ SYSTEM_ADDRESS)))
      env block included tx out :=
  Proofs.System.MidTransaction.p_mid_transaction deployed user

/-- A lookup that a contract makes in the middle of a user transaction returns the right root. If the
call succeeds, it asked for a timestamp `t ≠ 0` of a block of the chain, and its output is the root
that the protocol supplied in the latest such block. -/
theorem mid_transaction_correct_answer {blocks : List (BlockEnvironment TARGET_FORK)}
    {env : BlockEnvironment TARGET_FORK} {block : BlockState} {included : Included}
    {tx : Transaction} {out : TransactionOutput} (chain : ChainRun blocks block)
    (user : UserTransaction env block included tx out) :
    TransactionAll Nat (fun sender => sender.running = true → ∀ caller message resume sub ended,
      step TARGET_FORK sender = .ok (.child caller message resume) →
      message.currentTarget = DEPLOYED_ADDRESS →
      processMessage (Meter := Nat) TARGET_FORK message caller.state sub = .ok ended →
      ended.val.error = none →
      ∃ t, t ≠ 0 ∧ message.calldata = wordBytes t ∧ ∃ b, latestBlock blocks t = some b ∧
        ended.val.output = rootBytes (parentRoot b)) env block included tx out :=
  Proofs.System.MidTransaction.p_mid_transaction_correct_answer chain user

/-- A contract can read the root of a recent block in the middle of a user transaction, with 4,320
gas and any value that it can pay. -/
theorem mid_transaction_available {blocks : List (BlockEnvironment TARGET_FORK)}
    {env : BlockEnvironment TARGET_FORK} {block : BlockState} {included : Included}
    {tx : Transaction} {out : TransactionOutput} (chain : ChainRun blocks block)
    (user : UserTransaction env block included tx out) {b : BlockEnvironment TARGET_FORK}
    (hne : b.timestamp ≠ 0) (recent : Recent blocks b) :
    TransactionAll Nat (fun sender => sender.running = true → ∀ caller message resume sub,
      step TARGET_FORK sender = .ok (.child caller message resume) →
      message.currentTarget = DEPLOYED_ADDRESS → message.calldata = wordBytes b.timestamp →
      ValuePaid message caller.state → 4320 ≤ message.gas →
      ∃ ended, processMessage (Meter := Nat) TARGET_FORK message caller.state sub = .ok ended ∧
        ended.val.error = none ∧ ended.val.output = rootBytes (parentRoot b))
      env block included tx out :=
  Proofs.System.MidTransaction.p_mid_transaction_available chain user hne recent

/-- The first message of a user transaction finds the contract as it was before, like the messages that
its frames send (`mid_transaction`). If the transaction calls the contract, that message runs it, with the
calldata and the sender of the transaction. If its value can be paid, `SYSTEM_ADDRESS` is not the
sender. -/
theorem direct_transaction {env : BlockEnvironment TARGET_FORK} {block : BlockState}
    {included : Included} {tx : Transaction} {out : TransactionOutput}
    (deployed : SystemDeployed (.ofBlock block)) (user : UserTransaction env block included tx out)
    {target bought message output settled}
    (run : TransactionRun Nat env block included tx out target bought message output settled)
    {first : FirstFrame TARGET_FORK Nat}
    (hfirst : prepareFirstFrame env.chainId.toNat
      { message with reservoir := (allocateGas TARGET_FORK tx included.intrinsicGas).reservoir }
      bought (startSubstate TARGET_FORK env.coinbase included.sender target tx) tx.authorizations
      (paidWrites included.sender target tx) = .ok first) :
    SystemDeployed first.state ∧ SameStorage (.ofBlock block) first.state ∧
      (first.message.currentTarget = DEPLOYED_ADDRESS →
        RunsContract first.message ∧ first.message.calldata = tx.data ∧
          first.message.caller = included.sender ∧
          (ValuePaid first.message first.state → included.sender ≠ SYSTEM_ADDRESS)) :=
  Proofs.System.MidTransaction.p_direct_transaction deployed user run hfirst

/-- A user transaction that calls the contract and succeeds returns the right root, with any value, gas,
access list and delegations. It asked for a timestamp `t ≠ 0` of a block of the chain, and its output is
the root that the protocol supplied in the latest such block. -/
theorem direct_transaction_correct_answer {blocks : List (BlockEnvironment TARGET_FORK)}
    {env : BlockEnvironment TARGET_FORK} {block : BlockState} {included : Included}
    {tx : Transaction} {out : TransactionOutput} (chain : ChainRun blocks block)
    (user : UserTransaction env block included tx out)
    (runs : processTransaction env block included tx = .ok out)
    (target : tx.to = some DEPLOYED_ADDRESS) (size : tx.data.size < 2 ^ 256)
    (ok : out.error = none) :
    ∃ t, t ≠ 0 ∧ tx.data = wordBytes t ∧ ∃ b, latestBlock blocks t = some b ∧
      out.messageOutput = rootBytes (parentRoot b) :=
  Proofs.System.MidTransaction.p_direct_transaction_correct_answer chain user runs target size ok

end

end Eip4788BeaconRootVerify.Summary
