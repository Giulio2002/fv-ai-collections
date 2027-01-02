import AaveV3EthereumVerify.Spec.PoolModel

/-!
# Specification for `aave_pool_eth_impl` (`AaveV3EthereumVerify.Spec.AavePoolEthImpl`)

Role: Live implementation contract behind `aave_pool_eth` (0x87870Bca3F3fD6335C3F4ce8392D69350B4fA4E2) on Ethereum Mainnet
Address: `0x4295fe69b3e978eb511e4558b4407ad871612fcb`

This module covers F-4 to F-28 and I-3 to I-10 of `docs/SPEC.md`, for the code of the implementation
by itself. The account that the code runs on is free: the Pool, by a DELEGATECALL of the proxy, the
bare implementation, or any other contract. `Spec/System.lean` ties the code to the live Pool.

* Functions: for each requirement F-n, `Implements n` is safety at any gas, and `Completes n` is
  liveness. `poolScript` in `Spec/PoolModel.lean` is the intended behaviour.
* Bad calls: ether, unknown selectors, short calldata and badly encoded arguments.
* Invariants: statements about every moment of every run, for any calldata, also for runs that fail.
  They do not depend on the scripts.

STRICT CLEAN-ROOM RULE:
- Modules under `Spec/` hold ONLY human-intent specifications, target predicates, state models,
  and security invariants (authored blind to bytecode!).
- They MUST NEVER import anything under `Proofs/`.
- Once locked in `harness_manifest.json`, the Prover MUST NOT modify files under `Spec/`.
-/

namespace AaveV3EthereumVerify.Spec.AavePoolEthImpl

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Code.AavePoolEthImpl

/-! ## Functions -/

/-- The functions of the requirement F-`n` do exactly what `poolScript` says, or stop early without
effect. This holds at any gas, for any caller, in any state, and whatever the callees do. -/
def Implements (n : Nat) : Prop :=
  Obeys CODE (fun request message w => request.call.requirement = n ∧ WellFormed request message w)
    poolScript

/-- With enough gas, the functions of F-`n` get to the end of what `poolScript` says. The last callee
may use all the gas that it gets. -/
def Completes (n : Nat) : Prop :=
  Finishes CODE
    (fun request message w => request.call.requirement = n ∧ WellFormed request message w ∧
      request.Affordable message w)
    poolScript

/-- The same, if all callees together leave enough gas for the work after the last call. -/
def CompletesInAll (n : Nat) : Prop :=
  FinishesIf ModestInAll CODE
    (fun request message w => request.call.requirement = n ∧ WellFormed request message w ∧
      request.Affordable message w)
    poolScript

/-- F-4: `initialize` works only below revision 12 or during an initialisation, and only with the right
provider. It sets the revision to 12, and leaves `initializing` as it was.

During an initialisation from revision 12 on, F-4 and I-3 contradict each other. There `initialising`
leaves open whether the call succeeds. -/
def f4_initialize : Prop := Implements 4
def f4_initialize_complete : Prop := Completes 4

/-- F-5: `multicall` delegatecalls the own account with each element in order, under the same sender,
and returns all results. The first failure undoes the whole batch and gives its reason. -/
def f5_multicall : Prop := Implements 5
def f5_multicall_complete : Prop := CompletesInAll 5

/-- F-6, I-6: `approvePositionManager` sets one entry in the row of the caller, and
`renouncePositionManagerRole` clears the entry of the caller. An event comes with each change, and only
with a change. -/
def f6_position_managers : Prop := Implements 6
def f6_position_managers_complete : Prop := Completes 6

/-- F-7, I-5, I-10: `supply`, `deposit` and `supplyWithPermit`. -/
def f7_supply : Prop := Implements 7
def f7_supply_complete : Prop := Completes 7

/-- F-8, I-5: `withdraw` always debits the caller. -/
def f8_withdraw : Prop := Implements 8
def f8_withdraw_complete : Prop := Completes 8

/-- F-9: `finalizeTransfer` is only for the aToken of the asset. -/
def f9_finalize_transfer : Prop := Implements 9
def f9_finalize_transfer_complete : Prop := Completes 9

/-- F-10, I-5: `borrow` passes the position and the eMode of `onBehalfOf`, and names the caller. -/
def f10_borrow : Prop := Implements 10
def f10_borrow_complete : Prop := Completes 10

/-- F-11, I-5, I-10: `repay`, `repayWithPermit` and `repayWithATokens`. The last one is only for the
debt of the caller. -/
def f11_repay : Prop := Implements 11
def f11_repay_complete : Prop := Completes 11

/-- F-12, I-5: `liquidationCall` passes the eMode of the borrower, and names the caller. -/
def f12_liquidation_call : Prop := Implements 12
def f12_liquidation_call_complete : Prop := Completes 12

/-- F-13, I-5: the collateral flag, for the caller, or for a user who made the caller a manager. -/
def f13_collateral_flag : Prop := Implements 13
def f13_collateral_flag_complete : Prop := Completes 13

/-- F-14, I-5: the eMode, for the caller, or for a user who made the caller a manager. -/
def f14_user_emode : Prop := Implements 14
def f14_user_emode_complete : Prop := Completes 14

/-- F-15, I-5: `flashLoan` waives the premium by the role of the caller, and of nobody else.

It takes any words as the assets, and uses the low 160 bits of each. Before it calls the library it has all
the arrays to encode. So its liveness, like that of F-5, is for callees that leave enough gas in all. -/
def f15_flash_loan : Prop := Implements 15
def f15_flash_loan_complete : Prop := CompletesInAll 15

/-- F-16, I-5: `flashLoanSimple` waives nothing. -/
def f16_flash_loan_simple : Prop := Implements 16
def f16_flash_loan_simple_complete : Prop := Completes 16

/-- F-17: `mintToTreasury`, for anyone. -/
def f17_mint_to_treasury : Prop := Implements 17
def f17_mint_to_treasury_complete : Prop := Completes 17

/-- F-18, I-4, I-5: `eliminateReserveDeficit` is only for the umbrella, and names it as the caller. -/
def f18_eliminate_deficit : Prop := Implements 18
def f18_eliminate_deficit_complete : Prop := Completes 18

/-- F-19, I-4: `rescueTokens` is only for a pool admin. -/
def f19_rescue_tokens : Prop := Implements 19
def f19_rescue_tokens_complete : Prop := Completes 19

/-- F-20, F-21, I-4: `initReserve` is only for the configurator, and counts a reserve that is new.

During the library call, `getReservesCount` still gives the old count. -/
def f21_init_reserve : Prop := Implements 21
def f21_init_reserve_complete : Prop := Completes 21

/-- F-20, F-22, I-4: the direct configuration writes, only for the configurator. -/
def f22_configuration : Prop := Implements 22
def f22_configuration_complete : Prop := CompletesInAll 22

/-- F-20, F-23, I-4: the library calls for the configurator. -/
def f23_configurator_calls : Prop := Implements 23
def f23_configurator_calls_complete : Prop := Completes 23

/-- F-24: `getReserveNormalizedIncome`.

This and all other views read the storage as it is at that moment, also while `G` is set. In the middle
of a library call, that is whatever the library has written so far. -/
def f24_normalized_income : Prop := Implements 24
def f24_normalized_income_complete : Prop := Completes 24

/-- F-25: `getReserveNormalizedVariableDebt`. -/
def f25_normalized_debt : Prop := Implements 25
def f25_normalized_debt_complete : Prop := Completes 25

/-- F-26: `getUserAccountData` returns what the library returns. -/
def f26_account_data : Prop := Implements 26
def f26_account_data_complete : Prop := Completes 26

/-- F-27: `getReserveData` returns the legacy struct. -/
def f27_reserve_data : Prop := Implements 27
def f27_reserve_data_complete : Prop := Completes 27

/-- F-28: all other views. -/
def f28_getters : Prop := Implements 28
def f28_getters_complete : Prop := Completes 28

/-! ## Bad calls -/

/-- No function takes ether. With a value, no call succeeds, and none gets to send anything. -/
def nonpayable : Prop := Rejects CODE fun message _ => message.value ≠ 0
def nonpayable_reverts : Prop := RevertsWithGas CODE fun message _ => message.value ≠ 0

/-- An unknown selector, short calldata, an argument that is not of its type, and an array, `bytes` or
struct that leaves the calldata: no such call succeeds, and none gets to send anything.

The assets of `flashLoan` are the one exception: there any words are well formed, as
`Spec/PoolInterface.lean` says. For the values that `Framed` leaves open, see the statements below. -/
def malformed_rejected : Prop := Rejects CODE fun message _ => ¬Framed message.calldata
def malformed_reverts : Prop := RevertsWithGas CODE fun message _ => ¬Framed message.calldata

/-- A `multicall` fails if one of its elements leaves the calldata, also after earlier elements ran. -/
def multicall_checks_elements : Prop :=
  Fails CODE fun message _ =>
    Undecodable MULTICALL message.calldata ∧ ¬PointsBack message.calldata

/-- F-5: if one of the calls that a `multicall` sends fails, the `multicall` fails as a whole, and the state
is as it was before.

This holds for any calldata, also for the batches that `PointsBack` leaves open. -/
def multicall_undone_if_one_fails : Prop :=
  ∀ (message : Msg) (state entry : TransactionState) (substate : Substate) (calls : List OutCall)
    (ended : Frame),
    CallOf CODE message → HasSelector message.calldata MULTICALL →
    Runs message state substate entry calls ended → (∃ c ∈ calls, c.ended.error ≠ none) →
    ended.error ≠ none ∧ ended.state.ReadsAs state

/-- `mintToTreasury` fails if one of the assets is no address. -/
def mint_to_treasury_checks_assets : Prop :=
  Fails CODE fun message _ => Undecodable 0x9cd19996 message.calldata

/-- `configureEModeCategory` fails if a member of the struct is not of its type, or if the label leaves
the calldata. -/
def configure_emode_checks_members : Prop :=
  Fails CODE fun message _ =>
    Undecodable 0x6302e0e4 message.calldata ∧ ¬PointsBack message.calldata

/-! ## I-3: one-time initialisation -/

/-- `message` calls `initialize` on an account with code that is at revision 12 or higher, and not in
the middle of an initialisation. The Pool and the bare implementation should both be such accounts, but that is
a fact about the chain. -/
def CallsInitializeAgain (message : Msg) (w : World) : Prop :=
  HasSelector message.calldata INITIALIZE ∧ HasCode w.base message.currentTarget ∧
    REVISION ≤ w.revision ∧ ¬w.Initializing

/-- I-3, F-4, T-2: from revision 12 on, `initialize` never succeeds, for anyone and any argument. -/
def i3_initialize_locked : Prop := Rejects CODE CallsInitializeAgain
def i3_initialize_reverts : Prop := RevertsWithGas CODE CallsInitializeAgain

/-- I-3, F-4: a call of `initialize` leaves `initializing` as it found it, for any sender, any calldata, any
gas and any account, and whether it succeeds or not.

`initialize` calls nobody (`quiet_functions_never_call`), and no other rule of `OwnWrite` names slot 1. So
under A-1 `initializing` stays false between top-level calls, and no other code ever sees it true. At the
start, its byte is that of a `bool`. -/
def i3_initializing_ends_as_it_began : Prop :=
  ∀ (message : Msg) (state : TransactionState) (substate : Substate) (ended : Frame),
    CallOf CODE message → HasSelector message.calldata INITIALIZE →
    Completed message state substate ended →
    let before := World.of state message.currentTarget
    let after := World.of ended.state message.currentTarget
    before.initializingByte.toNat ≤ 1 → after.initializingByte = before.initializingByte

/-! ## I-4: role gating -/

/-- Among `calls`, a STATICCALL asked `dest` for `input`, and the reply decodes to `answer`. -/
def Answered {α : Type} (message : Msg) (calls : List OutCall) (dest : Address) (input : ByteArray)
    (decode : Reply → Option α) (answer : α) : Prop :=
  ∃ c ∈ calls, c.Sends message .staticcall dest input ∧
    decode (c.reply message.currentTarget) = some answer

/-- The functions that ask for a role. -/
def RESTRICTED : List Nat := CONFIGURATOR_ONLY ++ [0xa1d2f3c4, 0xcea9d26f]

/-- In `calls`, the provider, or the ACL manager that it named, has confirmed that the caller has the
role that the function asks for. -/
inductive Authorised (message : Msg) (calls : List OutCall) : Prop
  /-- F-20: the pool configurator, for F-21 to F-23. -/
  | configurator (function : SelectorIn message.calldata CONFIGURATOR_ONLY)
      (named : Answered message calls PROVIDER GET_POOL_CONFIGURATOR Reply.asAddress message.caller)
  /-- F-18: the umbrella, for `eliminateReserveDeficit`. -/
  | umbrella (function : HasSelector message.calldata 0xa1d2f3c4)
      (named : Answered message calls PROVIDER (getAddressCall UMBRELLA_KEY) Reply.asAddress
        message.caller)
  /-- F-19: a pool admin, for `rescueTokens`. -/
  | poolAdmin (function : HasSelector message.calldata 0xcea9d26f) (acl : Address)
      (manager : Answered message calls PROVIDER GET_ACL_MANAGER Reply.asAddress acl)
      (admin : Answered message calls acl (isPoolAdminCall message.caller) Reply.asBool true)

/-- I-4, F-20, T-6: until its caller is authorised, a restricted function has written no storage and
has called no library. It has only asked questions in static calls. -/
def i4_role_gating : Prop :=
  ∀ (message : Msg) (state entry : TransactionState) (substate entrySubstate : Substate)
    (calls : List OutCall) (evm : Frame),
    CallOf CODE message → SelectorIn message.calldata RESTRICTED →
    Entered F message state substate entry entrySubstate →
    Visits message state substate calls evm → ¬Authorised message calls →
    (World.of evm.state message.currentTarget).storage =
        (World.of entry message.currentTarget).storage ∧
      ∀ c ∈ calls, ∃ dest input, c.Sends message .staticcall dest input

/-! ## I-5: caller binding -/

/-- Where the input of a library function carries the caller of the Pool: the selector, and the place
of the word after it. These are the library calls of F-7, F-8, F-10 to F-12, F-15, F-16 and F-18. -/
def CALLER_WORDS : List (Nat × Nat) :=
  [(0x66656e4e, 3), (0x186dea44, 4), (0x1e6473f9, 5), (0x38ca4d8a, 5), (0x83c1087d, 4),
    (0x2e7263ea, 5), (0xa1fe0e8d, 2), (0x7e9e608c, 2)]

/-- I-5, T-3, T-10: no library is ever told of another caller than the direct caller of the code.

The only exception is a `multicall`, whose elements are chosen by the caller and go to the own account.
There each element is a new call with the same sender, to which this applies again. -/
def i5_caller_is_named : Prop :=
  ∀ (message : Msg) (state : TransactionState) (substate : Substate) (calls : List OutCall)
    (evm : Frame),
    CallOf CODE message → ¬HasSelector message.calldata MULTICALL →
    Visits message state substate calls evm →
    ∀ c ∈ calls, ∀ place ∈ CALLER_WORDS, HasSelector c.message.calldata place.1 →
      calldataWord c.message.calldata place.2 = message.caller.toU256

/-- Where the input of a library function names the user whose position it changes without asking for
consent: `executeWithdraw`, `executeUseReserveAsCollateral` and `executeSetUserEMode`. The place is
that of the slot of the configuration of the user, and the user is the next word. -/
def USER_WORDS : List (Nat × Nat) := [(0x186dea44, 3), (0xd2309641, 3), (0x1eb87a9c, 4)]

/-- I-5, I-6, T-3, T-9: in F-8, F-13 and F-14 that user is the caller, or has made the caller a position
manager. The configuration slot is that of the same user. -/
def i5_user_consents : Prop :=
  ∀ (message : Msg) (state : TransactionState) (substate : Substate) (calls : List OutCall)
    (evm : Frame),
    CallOf CODE message → ¬HasSelector message.calldata MULTICALL →
    Visits message state substate calls evm →
    ∀ c ∈ calls, ∀ place ∈ USER_WORDS, HasSelector c.message.calldata place.1 →
      ∃ user, calldataWord c.message.calldata place.2 = userConfigSlot user ∧
        calldataWord c.message.calldata (place.2 + 1) = user.toU256 ∧
        (user = message.caller ∨
          (World.of c.caller.state message.currentTarget).Manages user message.caller)

/-! ## I-7: reentrancy -/

/-- I-7, F-15, F-16, F-19, T-8: while `G` is set, no guarded function, no flash loan and no rescue
succeeds, and none gets to send anything. -/
def i7_reentry_rejected : Prop :=
  Rejects CODE fun message w =>
    SelectorIn message.calldata (GUARDED ++ CHECKED_ONLY) ∧ w.Entered
def i7_reentry_reverts : Prop :=
  RevertsWithGas CODE fun message w =>
    SelectorIn message.calldata (GUARDED ++ CHECKED_ONLY) ∧ w.Entered

/-- I-7: a guarded function holds `G` at the moment of each call that it sends.

An earlier callee may be any code, and so may the other code of the account that this code runs on. So
the statement asks that the earlier callees left `G` set. For the Pool, `flag_held_during_calls` in
`Spec/System.lean` says that they do, and that `G` stays set inside each call. -/
def i7_flag_held_at_calls : Prop :=
  ∀ (message : Msg) (state : TransactionState) (substate : Substate) (earlier : List OutCall)
    (c : OutCall) (evm : Frame),
    CallOf CODE message → SelectorIn message.calldata GUARDED →
    Visits message state substate (earlier ++ [c]) evm →
    (∀ e ∈ earlier, (e.reply message.currentTarget).world.Entered) →
    (World.of c.caller.state message.currentTarget).Entered

/-- I-7, Q-2: `flashLoan`, `flashLoanSimple` and `rescueTokens` make each call with `G` clear. So the
receiver of a flash loan can use the Pool. -/
def i7_flag_clear_at_flash_loans : Prop :=
  ∀ (message : Msg) (state : TransactionState) (substate : Substate) (calls : List OutCall)
    (evm : Frame),
    CallOf CODE message → SelectorIn message.calldata CHECKED_ONLY →
    Visits message state substate calls evm →
    ∀ c ∈ calls, ¬(World.of c.caller.state message.currentTarget).Entered

/-- I-7, read-only reentrancy: whenever the code calls out, the storage is as the last callee left it,
or as it was at the start.

So whoever reads the Pool in the middle of a call sees no half-done write of the code itself. It may
still see what a library has written so far (A-1), and an old `_reservesCount` in F-21. -/
def i7_no_write_before_a_call : Prop :=
  ∀ (message : Msg) (state entry : TransactionState) (substate entrySubstate : Substate)
    (earlier : List OutCall) (c : OutCall) (evm : Frame),
    CallOf CODE message → Entered F message state substate entry entrySubstate →
    Visits message state substate (earlier ++ [c]) evm →
    (World.of c.caller.state message.currentTarget).storage =
      match earlier.getLast? with
      | some last => (last.reply message.currentTarget).world.storage
      | none => (World.of entry message.currentTarget).storage

/-- I-7: these functions never call out, whatever their calldata. So nobody can enter the Pool again
from inside one of them. -/
def quiet_functions_never_call : Prop :=
  ∀ (message : Msg) (state : TransactionState) (substate : Substate) (calls : List OutCall)
    (evm : Frame),
    CallOf CODE message → SelectorIn message.calldata QUIET →
    Visits message state substate calls evm → calls = []

/-- I-7: in a static call, a guarded function cannot set `G`. So it never succeeds, and never calls
out. -/
def guarded_functions_need_writes : Prop :=
  Rejects CODE fun message _ => message.isStatic = true ∧ SelectorIn message.calldata GUARDED

/-! ## I-8: the direct write set -/

/-- I-3: an account with code is initialised only up to revision 12, or while another initialisation is
in progress. That second case is F-4, and it contradicts I-3 above revision 12. -/
def MayInitialise (message : Msg) (w : World) : Prop :=
  HasCode w.base message.currentTarget → w.revision ≤ REVISION ∨ w.Initializing

/-- The writes that the code of the implementation may do itself, one word at a time. `w` is the world
before the write, and each rule gives the world after it. -/
inductive OwnWrite (message : Msg) (w : World) : World → Prop
  /-- The flag `G`, which is transient: a guarded function sets it to `true` or to `false`. -/
  | flag (function : SelectorIn message.calldata GUARDED) (value : Bool) :
      OwnWrite message w (w.tstore GUARD_SLOT (boolWord value))
  /-- F-4: the revision becomes 12. `revision_never_falls` draws I-3 from the premise. -/
  | revision (function : HasSelector message.calldata INITIALIZE) (may : MayInitialise message w) :
      OwnWrite message w (w.store REVISION_SLOT (natWord REVISION))
  /-- F-4: the byte of `initializing`. It is set only where the revision may be. -/
  | initializing (function : HasSelector message.calldata INITIALIZE) (value : Bool)
      (may : value = true → MayInitialise message w) :
      OwnWrite message w (w.storeField INITIALIZING_SLOT 0 1 (boolWord value))
  /-- F-22: the configuration of a listed reserve. -/
  | configuration (function : HasSelector message.calldata 0xf51e435b) (asset : Address)
      (listed : w.Listed asset) (value : U256) :
      OwnWrite message w (w.store (reserveSlot asset) value)
  /-- F-22: one of the three slots of an eMode category other than 0. -/
  | category (function : SelectorIn message.calldata CATEGORY_SETTERS) (id : BitVec 8)
      (notZero : id ≠ 0) (k : Nat) (inside : k < 3) (value : U256) :
      OwnWrite message w (w.store (categorySlot id + natWord k) value)
  /-- F-22: a word of the label of an eMode category other than 0, new or old.

  A label from calldata has less than `2 ^ 59` words. The second case is the label that the storage
  holds, whose length is half the word in its slot. -/
  | label (function : HasSelector message.calldata 0x6302e0e4) (id : BitVec 8) (notZero : id ≠ 0)
      (i : Nat)
      (inside : i < 2 ^ 59 ∨ 32 * i < (w.storage (World.labelSlot id)).toNat / 2) (value : U256) :
      OwnWrite message w (w.store (chunkSlot (World.labelSlot id) i) value)
  /-- F-22: the rest of an old label, in the one case that `label` misses. Its slot claims so many words
  that they run over that slot itself, at the word `j`. Then the length is wiped before the words after
  `j` are.

  No real message can get that far: its gas ends before the word `2 ^ 59`. -/
  | wipe (function : HasSelector message.calldata 0x6302e0e4) (id : BitVec 8) (notZero : id ≠ 0)
      (i j : Nat) (after : j < i) (inside : i < 2 ^ 250)
      (own : chunkSlot (World.labelSlot id) j = World.labelSlot id)
      (wiped : w.storage (World.labelSlot id) = 0) (unreal : ¬RealSize message) :
      OwnWrite message w (w.store (chunkSlot (World.labelSlot id) i) 0)
  /-- F-22: `_flashLoanPremium`. -/
  | premium (function : HasSelector message.calldata 0x9c1d5f00) (value : U256) :
      OwnWrite message w (w.storeField PREMIUM_SLOT 0 16 value)
  /-- F-21: `_reservesCount` goes up by 1. -/
  | count (function : HasSelector message.calldata 0x932f12c8)
      (fits : w.reservesCount.toNat + 1 < 2 ^ 16) :
      OwnWrite message w
        (w.storeField COUNT_SLOT 8 2 (natWord (w.reservesCount.toNat + 1)))
  /-- F-6, I-6: the caller sets an entry in its own row. -/
  | approve (function : HasSelector message.calldata 0xb8caa7c5) (manager : Address)
      (value : Bool) : OwnWrite message w (w.setManager message.caller manager value)
  /-- F-6, I-6: the caller gives up a role that it holds. -/
  | renounce (function : HasSelector message.calldata 0xfea149a6) (user : Address)
      (held : w.Manages user message.caller) :
      OwnWrite message w (w.setManager user message.caller false)

/-- I-3 follows from these rules: no write of `initialize`, the one function that names the slots 0 and
1, lowers the revision of an account with code.

The state above revision 12 with an initialisation in progress, where F-4 and I-3 contradict each other,
is left out. No write leads there. -/
theorem revision_never_falls {message : Msg} {w after : World} (write : OwnWrite message w after)
    (function : HasSelector message.calldata INITIALIZE)
    (code : HasCode w.base message.currentTarget)
    (settled : w.revision ≤ REVISION ∨ ¬w.Initializing) :
    w.revision ≤ after.revision ∧ (after.revision ≤ REVISION ∨ ¬after.Initializing) := by
  have low (may : MayInitialise message w) : w.revision ≤ REVISION :=
    (may code).elim id fun h => settled.resolve_right (not_not_intro h)
  have other {list : List Nat} (h : SelectorIn message.calldata list) : INITIALIZE ∈ list := by
    obtain ⟨selector, inside, has⟩ := h
    rwa [← function.same, has.same]
  have only {selector : Nat} (h : HasSelector message.calldata selector) : INITIALIZE = selector := by
    rw [← function.same, h.same]
  cases write with
  | flag guarded => exact absurd (other guarded) (by decide)
  | revision _ may =>
    have same : (w.store REVISION_SLOT (natWord REVISION)).revision = REVISION := by
      simp [World.revision, World.store, natWord, REVISION]
    rw [same]
    exact ⟨low may, .inl (Nat.le_refl _)⟩
  | initializing _ value may =>
    have same : (w.storeField INITIALIZING_SLOT 0 1 (boolWord value)).revision = w.revision := by
      simp [World.revision, World.storeField, World.store, REVISION_SLOT, INITIALIZING_SLOT]
    rw [same]
    refine ⟨Nat.le_refl _, ?_⟩
    cases value with
    | true => exact .inl (low (may rfl))
    | false =>
      exact .inr (not_not_intro (by
        simpa [World.initializingByte, World.storeField, World.store, boolWord] using
          field_setField_zero _ 1))
  | configuration h => exact absurd (only h) (by decide)
  | category h => exact absurd (other h) (by decide)
  | label h => exact absurd (only h) (by decide)
  | wipe h => exact absurd (only h) (by decide)
  | premium h => exact absurd (only h) (by decide)
  | count h => exact absurd (only h) (by decide)
  | approve h => exact absurd (only h) (by decide)
  | renounce h => exact absurd (only h) (by decide)

/-- I-8, I-3, I-6, T-6, T-9, T-12: each step of the code itself leaves the whole state alone, or does one
write of `OwnWrite`.

This holds for every step of every run: at any gas, for any caller and any calldata, and also in a run
that later fails. No rule names an index, a rate, a deficit, a virtual balance, a token address, or the
configuration or eMode of a user. `Authorised` says who may use the rules of F-21 and F-22, and
`revision_never_falls` why the revision only rises. -/
def i8_direct_write_set : Prop :=
  ∀ (message : Msg) (state : TransactionState) (substate : Substate) (calls : List OutCall)
    (evm after : Frame),
    CallOf CODE message → Visits message state substate calls evm →
    evm.running = true → step F evm = .ok (.next after) →
    after.state.ReadsAs evm.state ∨
      ∃ w, OwnWrite message (.of evm.state message.currentTarget) w ∧
        w.Is message.currentTarget after.state

/-! ## I-9: no custody by the entry layer -/

/-- The questions that the code may ask the provider. -/
def PROVIDER_QUESTIONS : List ByteArray :=
  [GET_PRICE_ORACLE, GET_ACL_MANAGER, GET_POOL_CONFIGURATOR, getAddressCall UMBRELLA_KEY,
    getAddressCall MOCK_STABLE_DEBT_KEY]

/-- The calls that the code of the implementation may send, after it has sent `earlier`. -/
inductive AllowedCall (message : Msg) (earlier : List OutCall) (c : OutCall) : Prop
  /-- Any function of one of the five libraries. -/
  | library (dest : Address) (known : dest ∈ LIBRARIES) (input : ByteArray)
      (sent : c.Sends message .delegatecall dest input)
  /-- An element of a `multicall`, to the own account. -/
  | element (function : HasSelector message.calldata MULTICALL) (input : ByteArray)
      (sent : c.Sends message .delegatecall message.currentTarget input)
  /-- A question to the provider. -/
  | provider (input : ByteArray) (known : input ∈ PROVIDER_QUESTIONS)
      (sent : c.Sends message .staticcall PROVIDER input)
  /-- A question about the caller, to the ACL manager that the provider has just named. -/
  | aclManager (acl : Address)
      (named : Answered message earlier PROVIDER GET_ACL_MANAGER Reply.asAddress acl)
      (input : ByteArray)
      (known : input = isPoolAdminCall message.caller ∨ input = isFlashBorrowerCall message.caller)
      (sent : c.Sends message .staticcall acl input)
  /-- The one CALL: `permit` on the asset of the call, with no ether. The owner is the caller, and the
  spender is the own account (I-10). -/
  | permit (function : SelectorIn message.calldata PERMIT_FUNCTIONS) (asset : Address)
      (named : calldataWord message.calldata 0 = asset.toU256) (amount deadline : U256)
      (v : BitVec 8) (r s : U256)
      (sent : c.Sends message .call asset
        (permitCall message.caller message.currentTarget amount deadline v r s))

/-- I-9, I-10, T-13: the code sends no other message than those of `AllowedCall`: no call to a token but
`permit`, no ether, and no creation. -/
def i9_outgoing_calls : Prop :=
  ∀ (message : Msg) (state : TransactionState) (substate : Substate) (earlier : List OutCall)
    (c : OutCall) (evm : Frame),
    CallOf CODE message → Visits message state substate (earlier ++ [c]) evm →
    AllowedCall message earlier c

/-! ## I-10: permit is optional -/

/-- The function that does the same without a permit. -/
def withoutPermit : PoolCall → Option PoolCall
  | .supplyWithPermit asset amount onBehalfOf referral _ _ _ _ =>
    some (.supply asset amount onBehalfOf referral)
  | .repayWithPermit asset amount mode onBehalfOf _ _ _ _ =>
    some (.repay asset amount mode onBehalfOf)
  | _ => none

/-- I-10, T-11: once the `permit` of a token with code has failed, the rest of the run is a run of the
plain function, as if the caller had called `supply` or `repay`: the same library call with the same
arguments, the same effect and the same answer. An asset without code makes the call revert (Q-4). -/
def i10_failed_permit_changes_nothing : Prop :=
  ∀ (request : Request) (plain : PoolCall) (message : Msg) (state entry : TransactionState)
    (substate : Substate) (permit : OutCall) (rest : List OutCall) (ended : Frame),
    CallOf CODE message → WellFormed request message (.of entry message.currentTarget) →
    withoutPermit request.call = some plain →
    Runs message state substate entry (permit :: rest) ended →
    HasCode permit.caller.state permit.message.currentTarget → permit.ended.error ≠ none →
    Behaves message state substate ended
      (poolScript ⟨plain, request.label⟩ message (.of entry message.currentTarget)) rest

end AaveV3EthereumVerify.Spec.AavePoolEthImpl
