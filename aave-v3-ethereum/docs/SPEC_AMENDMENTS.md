# Changes to the locked spec

## Correction 1 of the spec trial, 2027-01-01

The spec was tested on the bytecode before the proofs were finished. Its author, who never saw the bytecode, then corrected it from the notes below, and an independent checker, also blind, accepted the result. So the spec is no longer purely blind. Reports must say so.

# Corrections to the specification of `aave-v3-ethereum` (trial 01)

The locked specification was compared with what the contracts do. 17 of its 97 statements are false, and two true ones say nothing about
some calls that anyone can make. Five corrections are needed. All other statements hold, so please leave them as they are. One statement has
to go and one is new, so there will again be 97.

File names and line numbers are those of the locked files in `AaveV3EthereumVerify/Spec/`. Words and names used here:

- **The Pool** is the proxy with the implementation behind it. A **library** is one of the five logic libraries in `docs/SPEC.md`.
  The **provider** is `ADDRESSES_PROVIDER`.
- `user`, `other` and `asset` are three different accounts. None of them is one of the contracts above or a precompile. `umbrella` and
  `configurator` are the accounts that the provider names for these roles. Which addresses they all have does not matter: five different
  choices gave the same results.
- `user` sends each call, unless the text names another sender. No call carries ether.

| # | What is wrong | False statements | Statements that say nothing about such a call |
|---|---|---|---|
| 1 | `flashLoan` accepts asset words that are no addresses | `flash_loan_checks_assets` | `f15_flash_loan`, `f15_flash_loan_complete`, `pool_call`, `pool_call_complete` |
| 2 | After a call to an account without code, the implementation may also run out of gas | `f5_multicall`, `f8_withdraw`, `f11_repay`, `f18_eliminate_deficit`, `f21_init_reserve`, `f26_account_data`, `i10_failed_permit_changes_nothing`, `pool_call` | |
| 3 | A code of 2^256 bytes counts as no code | The eight of correction 2, and `f5_multicall_complete`, `f8_withdraw_complete`, `f11_repay_complete`, `f18_eliminate_deficit_complete`, `f21_init_reserve_complete`, `f26_account_data_complete`, `pool_call_complete` | |
| 4 | `flashLoan` can run out of gas if the ACL manager uses up its gas | `f15_flash_loan_complete` | |
| 5 | Nothing is said about a batch with an element whose offset points back | | `f5_multicall`, `f5_multicall_complete`, `multicall_checks_elements`, `pool_call`, `pool_call_complete` |

## 1. `flashLoan` accepts asset words that are no addresses

- **Statements**: `flash_loan_checks_assets` (`AavePoolEthImpl.lean:188`) is false. `f15_flash_loan` (`AavePoolEthImpl.lean:111`),
  `f15_flash_loan_complete` (`:112`), `pool_call` (`System.lean:91`) and `pool_call_complete` (`System.lean:111`) do not cover such a call,
  because the case `flashLoan` of `PoolCall.Decodes` (`PoolInterface.lean:188`) asks for clean addresses.
- **Input**: a call of `flashLoan` with 2^24 gas. The receiver and `onBehalfOf` are `user`. There is one asset word, the address `asset`
  plus 2^160. There is one amount, 5, and one mode, 0. `params` is empty and the referral code is 0.
- **What the statement claims**: the call fails.
- **What happens instead**: the call succeeds, at the implementation and through the Pool. All is as if the asset word were `asset`, and that
  is the asset that the library gets. The same is true for each of the upper 96 bits. `docs/SPEC.md` (line 54) says that badly encoded
  arguments revert, which is not so here. In `mintToTreasury` such a word does make the call revert, so `mint_to_treasury_checks_assets` is right.
- **Why it matters**: anyone can set such a bit. Then no statement says any more that the premium is waived only for the role of the caller,
  or which receiver, amounts and modes reach the library.
- **What a correct specification must achieve**: `flashLoan` takes any 256-bit words as `assets` and uses the low 160 bits of each.
  `f15_flash_loan`, `f15_flash_loan_complete`, `pool_call` and `pool_call_complete` cover these calls like any other. No statement claims that
  such a call fails, so `flash_loan_checks_assets` has to go, also from `obligations.json`. Once `Decodes` accepts any asset words, `Framed`
  (`PoolInterface.lean:229`) needs no case of its own for `flashLoan`.

## 2. After a call to an account without code, the implementation may also run out of gas

- **Statements**: `f5_multicall` (`AavePoolEthImpl.lean:68`), `f8_withdraw` (`:82`), `f11_repay` (`:95`), `f18_eliminate_deficit` (`:123`),
  `f21_init_reserve` (`:133`), `f26_account_data` (`:156`), `i10_failed_permit_changes_nothing` (`:535`) and `pool_call` (`System.lean:91`).
  They share the rule `Follows.noCodeReply` (`Run.lean:451` to `455`).
- **Input**: the library that the function uses has no code, and the gas is in the range below. In the last row it is the account itself
  that has no code: a new contract, whose constructor delegates the call to the implementation.

  | Call | Gas, if sent to the implementation | Gas, if sent to the Pool |
  |---|---|---|
  | `withdraw(asset, 1000, other)` | 9,503 to 9,643 | 14,673 to 14,816 |
  | `repay(asset, 1000, 2, other)` | 9,698 to 9,838 | 14,845 to 14,988 |
  | `repayWithATokens(asset, 1000, 2)` | 9,587 to 9,727 | 14,727 to 14,869 |
  | `repayWithPermit(asset, 1000, 2, other, 99, 27, 11, 12)`, where `asset` refuses the permit. This is also the input for `i10_failed_permit_changes_nothing`. | 12,917 to 13,057 | 18,172 to 18,314 |
  | `eliminateReserveDeficit(asset, 1000)`, sent by `umbrella` | 6,966 to 7,106 | 12,090 to 12,232 |
  | `initReserve(asset, other, user)`, sent by `configurator` | 9,345 to 9,485 | 14,513 to 14,655 |
  | `getUserAccountData(user)` | 10,826 to 10,976 | 16,008 to 16,161 |
  | `multicall([POOL_REVISION()])`, delegated by a constructor | 1,635 to 1,994 | not possible, because the Pool has code |

  This is the gas that the call itself gets, without what a transaction pays first. The ranges hold if the provider and `asset` need hardly
  any gas for their answers (here at most 153), and if the same transaction has not used the other contracts or the storage before. Otherwise
  they shift.
- **What the statement claims**: once the call to the account without code was sent, the implementation reverts. `pool_call` claims the same
  for the call that the Pool sends to the implementation.
- **What happens instead**: with this gas, the call to the account without code is sent and does nothing, and then the implementation runs
  out of gas. A call that was sent to the implementation ends like that. If it was sent to the Pool, the Pool then reverts with empty data and
  has less than 200 gas left, so the case `StoppedEarly` of `pool_call` does not cover it. With more gas the implementation reverts, as
  claimed. Either way nothing has changed. `docs/SPEC.md` (line 36) speaks only of a revert.
- **What a correct specification must achieve**: after a call to an account without code, the implementation reverts or stops early
  (`StoppedEarly`), as it may at any other point. It still never succeeds. With enough gas, the liveness statements still ask for the revert.
  The wider rule may apply to all functions.

## 3. A code of 2^256 bytes counts as no code

- **Statements**: the eight of correction 2, and `f5_multicall_complete` (`AavePoolEthImpl.lean:69`), `f8_withdraw_complete` (`:83`),
  `f11_repay_complete` (`:96`), `f18_eliminate_deficit_complete` (`:124`), `f21_init_reserve_complete` (`:134`),
  `f26_account_data_complete` (`:157`) and `pool_call_complete` (`System.lean:111`). The cause is that `Follows.call` (`Run.lean:437`) asks
  for `HasCode` (`Run.lean:223`).
- **Input**: any call of correction 2 with enough gas, where the library has a code of exactly 2^256 bytes, or a multiple of that, and gives
  a good answer. For `multicall`, it is the account itself that has such a code. No chain can have it, but the statements do not rule it out.
- **What the statement claims**: `HasCode` takes the size modulo 2^256, so it says that this account has no code. So the call must not succeed.
- **What happens instead**: the library runs and answers, and the call succeeds as with any other library. This is the one example that was
  not run, because no computer can hold such a code.
- **What a correct specification must achieve**: the call to a library, or to the own account in a batch, may count as done if the code of
  that account is not empty, whatever its size. It still never counts as done if the code is empty. Only the condition `coded` of
  `Follows.call` has to change. The other uses of `HasCode` are right.

## 4. `flashLoan` can run out of gas if the ACL manager uses up its gas

- **Statement**: `f15_flash_loan_complete` (`AavePoolEthImpl.lean:112`). It uses `Modest` (`Run.lean:498`), which does not limit the gas of
  the last callee.
- **Input**: a call of `flashLoan`, sent to the implementation with 2^24 gas, 670 assets, 670 amounts, 670 modes and empty `params` (64,676
  bytes of calldata). The provider answers with 65,536 bytes and uses 14,349 gas. The ACL manager gives a good answer of 65,536 bytes, but
  uses 16,438,806 gas, which is nearly all that it gets.
- **What the statement claims**: the call succeeds or reverts.
- **What happens instead**: it ends out of gas before the library is called. So the ACL manager is the last callee of this run, and nothing
  limits its gas. The same happens with 500 of each if the provider uses 4,180,158 gas. It also happens with answers of 32 bytes, if the three
  arrays and `params` share the same 900 words of calldata (29,060 bytes in all).
- **What a correct specification must achieve**: it claims that `flashLoan` gets to its end only if the callees before the library leave
  enough gas. The condition of `f5_multicall_complete` and `f22_configuration_complete` (`CompletesInAll`) is enough for that.
  `f16_flash_loan_simple_complete` is right as it is.

## 5. Nothing is said about a batch with an element whose offset points back

- **Statements**: `f5_multicall` (`AavePoolEthImpl.lean:68`), `f5_multicall_complete` (`:69`), `multicall_checks_elements` (`:179`),
  `pool_call` (`System.lean:91`) and `pool_call_complete` (`System.lean:111`). `PointsBack` (`PoolInterface.lean:253`) leaves these calls
  open, because the documents do not say if this is a bad encoding.
- **Input**: a call of `multicall` with five words after the selector: 96; 4; the selector of `POOL_REVISION()` and then 28 zero bytes; 1;
  2^256 − 96. The array starts at the fourth word and has one element. The offset of that element points back to the second word. There stands
  the length, 4, and the third word starts with these 4 bytes.
- **What the statements claim**: nothing.
- **What happens**: the call succeeds, at the implementation and through the Pool. It runs the element and returns one result, 32 bytes that
  hold the number 12. Anyone can write any batch in this way, and it then does the same as in the usual encoding.
- **What a correct specification must achieve**: a new statement for a `multicall` with any calldata, also for the calls that `PointsBack`
  leaves open. If one of the calls that the `multicall` sends fails, then the `multicall` fails as a whole, and the state is as it was before
  (F-5). Add it to `obligations.json`, for example as `multicall_undone_if_one_fails`. The exception in `multicall_checks_elements` has to
  stay, because such a batch can succeed.

## Comments that go with these corrections

- `PoolModel.lean:67`: "a library without code makes the function revert". It may also run out of gas (correction 2).
- `Run.lean:450`, above `noCodeReply`: "the code gives up after the call". It reverts or stops early (correction 2).
- `PoolInterface.lean:9`: "An argument that does not fit its type" is "not well formed". After correction 1, the assets of `flashLoan` are an
  exception.
- `PoolInterface.lean:228`: "Four functions also take values inside an array or a struct. `Framed` leaves these open." After correction 1, it
  has to leave only three of them open: `multicall`, `mintToTreasury` and `configureEModeCategory`.

```diff
--- a/Spec/AavePoolEthImpl.lean
+++ b/Spec/AavePoolEthImpl.lean
@@ -107,9 +107,12 @@
 def f14_user_emode : Prop := Implements 14
 def f14_user_emode_complete : Prop := Completes 14
 
-/-- F-15, I-5: `flashLoan` waives the premium by the role of the caller, and of nobody else. -/
+/-- F-15, I-5: `flashLoan` waives the premium by the role of the caller, and of nobody else.
+
+It takes any words as the assets, and uses the low 160 bits of each. Before it calls the library it has all
+the arrays to encode. So its liveness, like that of F-5, is for callees that leave enough gas in all. -/
 def f15_flash_loan : Prop := Implements 15
-def f15_flash_loan_complete : Prop := Completes 15
+def f15_flash_loan_complete : Prop := CompletesInAll 15
 
 /-- F-16, I-5: `flashLoanSimple` waives nothing. -/
 def f16_flash_loan_simple : Prop := Implements 16
@@ -180,13 +183,20 @@
   Fails CODE fun message _ =>
     Undecodable MULTICALL message.calldata ∧ ¬PointsBack message.calldata
 
+/-- F-5: if one of the calls that a `multicall` sends fails, the `multicall` fails as a whole, and the state
+is as it was before.
+
+This holds for any calldata, also for the batches that `PointsBack` leaves open. -/
+def multicall_undone_if_one_fails : Prop :=
+  ∀ (message : Msg) (state entry : TransactionState) (substate : Substate) (calls : List OutCall)
+    (ended : Frame),
+    CallOf CODE message → HasSelector message.calldata MULTICALL →
+    Runs message state substate entry calls ended → (∃ c ∈ calls, c.ended.error ≠ none) →
+    ended.error ≠ none ∧ ended.state.ReadsAs state
+
 /-- `mintToTreasury` fails if one of the assets is no address. -/
 def mint_to_treasury_checks_assets : Prop :=
   Fails CODE fun message _ => Undecodable 0x9cd19996 message.calldata
-
-/-- `flashLoan` fails if one of the assets is no address. -/
-def flash_loan_checks_assets : Prop :=
-  Fails CODE fun message _ => Undecodable 0xab9c4b5d message.calldata
 
 /-- `configureEModeCategory` fails if a member of the struct is not of its type, or if the label leaves
 the calldata. -/
--- a/Spec/Abi.lean
+++ b/Spec/Abi.lean
@@ -5,9 +5,9 @@
 
 * `encodeArgs` and `encodeCall` give the one canonical encoding of arguments, results and calls.
   The specification uses them for all that the contracts send and return.
-* `Args`, `ArrayAt` and `BytesAt` say what calldata means. They accept every encoding that a
+* `Args`, `ArrayAt` and `BytesAt` say what calldata means. They accept the encodings that a
   Solidity contract accepts, such as trailing bytes or tails in another order, and not only the
-  canonical one.
+  canonical one. They leave out an offset that points back (`PointsBack` in `Spec/PoolInterface.lean`).
 -/
 
 namespace AaveV3EthereumVerify.Spec
--- a/Spec/PoolInterface.lean
+++ b/Spec/PoolInterface.lean
@@ -8,11 +8,14 @@
 
 An argument that does not fit its type, a head that is cut short and an array that leaves the
 calldata are not well formed. Bytes after the arguments are allowed.
+
+The assets of `flashLoan` are the one exception, also to the rule of `docs/SPEC.md` that badly encoded
+arguments revert. Any words are well formed there, and each stands for the address in its low 160 bits.
 -/
 
 namespace AaveV3EthereumVerify.Spec
 
-open EthLib.Base (U256 Address)
+open EthLib.Base (U256 Address toAddressMasked)
 open EthLib.Execution.Evm
 open AaveV3EthereumVerify.Evm
 
@@ -185,9 +188,9 @@
       Args data 0x972b35fa [asset.toU256, boolWord use, user.toU256]
   | .setUserEMode id => Args data 0x28530a47 [numWord id]
   | .setUserEModeOnBehalfOf id user => Args data 0x4ba06814 [numWord id, user.toU256]
-  | .flashLoan receiver assets amounts modes onBehalfOf params referral =>
-      FlashLoanArgs data receiver (assets.map Address.toU256) amounts modes onBehalfOf params
-        referral
+  | .flashLoan receiver assets amounts modes onBehalfOf params referral => ∃ assetWords,
+      FlashLoanArgs data receiver assetWords amounts modes onBehalfOf params referral ∧
+      assets = assetWords.map toAddressMasked
   | .flashLoanSimple receiver asset amount params referral => ∃ atParams,
       Args data 0x42b0b77c [receiver.toU256, asset.toU256, amount, atParams, numWord referral] ∧
       BytesAt data 4 atParams params
@@ -225,16 +228,13 @@
 /-- The frame of the arguments is well formed: the selector is known, the heads are all there and of
 the right types, and each array, `bytes` or struct that a head points to lies inside the calldata.
 
-Four functions also take values inside an array or a struct. `Framed` leaves these open. -/
+Three functions also check values inside an array or a struct. `Framed` leaves these open. -/
 def Framed (data : ByteArray) : Prop :=
   (∃ call : PoolCall, call.Decodes data) ∨
   -- `multicall`: the offsets of the elements are any words.
   (∃ start offsets, Args data 0xac9650d8 [start] ∧ ArrayAt data 4 start offsets) ∨
   -- `mintToTreasury`: the assets are any words.
   (∃ start assets, Args data 0x9cd19996 [start] ∧ ArrayAt data 4 start assets) ∨
-  -- `flashLoan`: the assets are any words.
-  (∃ receiver assets amounts modes onBehalfOf params referral,
-    FlashLoanArgs data receiver assets amounts modes onBehalfOf params referral) ∨
   -- `configureEModeCategory`: the five members of the struct are any words.
   ∃ (id : BitVec 8) (start : U256), Args data 0x6302e0e4 [numWord id, start] ∧
     start.toNat < 2 ^ 64 ∧ 4 + start.toNat + 160 ≤ data.size
@@ -248,8 +248,9 @@
 /-- An offset inside an array or a struct is `2 ^ 255` or more: read as a signed number, it points
 back. Only an element of `multicall` and the label of `configureEModeCategory` have such an offset.
 
-The documents do not say if this is a bad encoding. The specification leaves these calls open, and
-`specifier-handoff.md` reports it. -/
+The documents do not say if this is a bad encoding. So no statement says that such a call fails, or that it
+does what `poolScript` says. A `multicall` of this kind can succeed. `multicall_undone_if_one_fails` and the
+invariants hold for it all the same. `specifier-handoff.md` reports this. -/
 def PointsBack (data : ByteArray) : Prop :=
   (HasSelector data 0xac9650d8 ∧
     let start := 4 + (calldataWord data 0).toNat
--- a/Spec/PoolModel.lean
+++ b/Spec/PoolModel.lean
@@ -64,8 +64,8 @@
 def askProvider (w : World) (input : ByteArray) (next : Address → Script) : Script :=
   ask w PROVIDER input Reply.asAddress next
 
-/-- Call a function of a library by DELEGATECALL. A failure is passed on with exactly its data, and a
-library without code makes the function revert. -/
+/-- Call a function of a library by DELEGATECALL. A failure is passed on with exactly its data. With a
+library without code the function never succeeds: it reverts, or it stops early. -/
 def library (w : World) (dest : Address) (selector : Nat) (args : List Abi)
     (next : Reply → Script) : Script :=
   .call .delegatecall dest (encodeCall selector args) .required w fun r =>
--- a/Spec/Run.lean
+++ b/Spec/Run.lean
@@ -430,11 +430,14 @@
   | revert {data : Option ByteArray} (reverted : Reverted start ended)
       (reason : ∀ d, data = some d → ended.output = d) :
       Follows message start before ended (.revert data) []
-  /-- A call that the script asks for, and then the rest of the script, from its real reply. -/
+  /-- A call that the script asks for, and then the rest of the script, from its real reply.
+
+  Where code is required, the code of `dest` is not empty, whatever its size. `HasCode` would ask too much
+  here: a code of `2 ^ 256` bytes, which no chain can hold, has the size 0 for it, but runs and answers. -/
   | call {kind : CallKind} {dest : Address} {input : ByteArray} {rule : CodeRule} {w : World}
       {next : Reply → Script} {c : OutCall} {rest : List OutCall}
       (sent : c.Sends message kind dest input) (now : w.Is message.currentTarget c.caller.state)
-      (coded : rule = .required → HasCode c.caller.state dest)
+      (coded : rule = .required → c.caller.state.getAccountCode dest ≠ .ok .empty)
       (tail : Follows message start before ended (next (c.reply message.currentTarget)) rest) :
       Follows message start before ended (.call kind dest input rule w next) (c :: rest)
   /-- At the limit of the call depth no message is sent, and the call counts as failed. -/
@@ -447,11 +450,13 @@
       {next : Reply → Script} (checks : rule ≠ .ignored) (empty : ¬HasCode w.base dest)
       (reverted : Reverted start ended) :
       Follows message start before ended (.call kind dest input rule w next) []
-  /-- The callee has no code, and the code gives up after the call, which did nothing. -/
+  /-- The callee has no code, and the code gives up after the call, which did nothing: it reverts, or it
+  stops early, as it may at any other point. It never succeeds. -/
   | noCodeReply {kind : CallKind} {dest : Address} {input : ByteArray} {rule : CodeRule} {w : World}
       {next : Reply → Script} {c : OutCall} (checks : rule ≠ .ignored)
       (empty : ¬HasCode w.base dest) (sent : c.Sends message kind dest input)
-      (now : w.Is message.currentTarget c.caller.state) (reverted : Reverted start ended) :
+      (now : w.Is message.currentTarget c.caller.state)
+      (gaveUp : StoppedEarly message start ended ∨ Reverted start ended) :
       Follows message start before ended (.call kind dest input rule w next) [c]
   /-- The first of two ways that the documents leave open. -/
   | one {one other : Script} {calls : List OutCall}
--- a/Spec/obligations.json
+++ b/Spec/obligations.json
@@ -67,8 +67,8 @@
     {"prop": "AaveV3EthereumVerify.Spec.AavePoolEthImpl.malformed_rejected", "requirements": ["F-4", "F-5", "F-6", "F-7", "F-8", "F-9", "F-10", "F-11", "F-12", "F-13", "F-14", "F-15", "F-16", "F-17", "F-18", "F-19", "F-20", "F-21", "F-22", "F-23", "F-24", "F-25", "F-26", "F-27", "F-28"]},
     {"prop": "AaveV3EthereumVerify.Spec.AavePoolEthImpl.malformed_reverts", "requirements": ["F-4", "F-5", "F-6", "F-7", "F-8", "F-9", "F-10", "F-11", "F-12", "F-13", "F-14", "F-15", "F-16", "F-17", "F-18", "F-19", "F-20", "F-21", "F-22", "F-23", "F-24", "F-25", "F-26", "F-27", "F-28"]},
     {"prop": "AaveV3EthereumVerify.Spec.AavePoolEthImpl.multicall_checks_elements", "requirements": ["F-5"]},
+    {"prop": "AaveV3EthereumVerify.Spec.AavePoolEthImpl.multicall_undone_if_one_fails", "requirements": ["F-5"]},
     {"prop": "AaveV3EthereumVerify.Spec.AavePoolEthImpl.mint_to_treasury_checks_assets", "requirements": ["F-17"]},
-    {"prop": "AaveV3EthereumVerify.Spec.AavePoolEthImpl.flash_loan_checks_assets", "requirements": ["F-15"]},
     {"prop": "AaveV3EthereumVerify.Spec.AavePoolEthImpl.configure_emode_checks_members", "requirements": ["F-22"]},
     {"prop": "AaveV3EthereumVerify.Spec.AavePoolEthImpl.i3_initialize_locked", "requirements": ["I-3", "F-4"]},
     {"prop": "AaveV3EthereumVerify.Spec.AavePoolEthImpl.i3_initialize_reverts", "requirements": ["I-3", "F-4"]},
```

## Correction 2 of the spec trial, 2027-01-01

The spec was tested on the bytecode before the proofs were finished. Its author, who never saw the bytecode, then corrected it from the notes below, and an independent checker, also blind, accepted the result. So the spec is no longer purely blind. Reports must say so.

# Corrections to the specification of `aave-v3-ethereum` (trial 02)

All 97 statements hold for the contracts, and the five corrections of trial 01 are right. But the 34 statements about liveness say nothing
about any call that a transaction can make: they only speak of calls with more gas than a transaction can give. One correction is needed, to
one number (section 1). Section 2 is optional. All other statements are right, so please leave them as they are. The number of statements
stays 97.

File names and line numbers are those of the current files in `AaveV3EthereumVerify/Spec/`. **The Pool** is the proxy with the implementation
behind it.

## 1. "Enough gas" may be more than any call can have

- **Statements**: all that end in `_complete` or `_reverts`, 34 in all.
  - Through `FinishesIf` (`Run.lean:519` to `531`, the number is in line 521): `f1_admin_functions_complete`, `f1_malformed_reverts`,
    `f2_delegation_complete`, `f2_admin_cannot_fall_back_complete` and `f3_initialize_reverts` in `AavePoolEth.lean`, and the 28 in
    `AavePoolEthImpl.lean`: `f4_initialize_complete` to `f28_getters_complete`, `nonpayable_reverts`, `malformed_reverts`,
    `i3_initialize_reverts` and `i7_reentry_reverts`.
  - By itself: `pool_call_complete` (`System.lean:111`, the number is in line 112).
  - `NonVacuousWitnesses` has the same mistake in `Shows` (`System.lean:363`): each of its runs starts with 16,777,216 gas.
- **Input**: any call in a transaction, for example `withdraw(asset, 1000, other)`, sent to the Pool with the highest gas limit that this fork
  allows, 16,777,216. Before the Pool runs, the transaction pays 21,000, and 4 for each zero byte and 16 for each other byte of the calldata.
  So the call starts with at most 16,756,216 gas, and with at least 15,707,640 if it has 64 KiB of calldata or less and the transaction has no
  access list and no authorizations. A call that another contract sends has less than its sender.
- **What the statements claim**: there is a number of at most `TX_MAX_GAS_LIMIT`, 16,777,216, such that each call with at least that much gas
  gets to its end. A larger number is always allowed in place of a smaller one, so this says the same as "each call with at least 16,777,216 gas
  gets to its end". It says nothing about a call with less. But in a transaction, no call ever has that much. Take a contract like this one
  whose `withdraw` runs out of gas if the Pool is called with less than 16,777,216 gas. It would satisfy all 97 statements, and nobody could ever
  withdraw in a transaction.
- **What happens instead**: the contracts do better than that. With 15,000,000 gas, each call that the 34 statements admit gets to its end. This
  was checked for a call to the Pool, for a call to the implementation, and for a call to the proxy by its admin, with callees that use and
  answer as much as the statements allow.
- **What a correct statement must achieve**: "enough" is a number that a transaction can hand to the contract together with the largest
  calldata that `Ready` admits (64 KiB), so at most 15,707,640. Please take 15,000,000. That leaves room for an access list, and for a few
  contracts between the transaction and the Pool. All limits on the callees, on the calldata and on the sizes in storage can stay as they are.
  It is enough to have one named number, for example `CALL_GAS`, and to use it in all three places:
  - `minGas ≤ CALL_GAS` in `FinishesIf` and in `pool_call_complete`;
  - `message.gas = CALL_GAS` in `Shows`. The seven parts of `NonVacuousWitnesses` were checked with 15,000,000 gas too.

## Comments that go with this correction

- `Run.lean:516`: "no more than a transaction may carry". The number must be no more than a transaction can hand to the contract that it calls.
- `System.lean:108`: the same words, for `pool_call_complete`.
- `System.lean:355`: "with the gas of one transaction". Right: with gas that one transaction can hand to the Pool.

`Run.lean:191` ("A transaction carries at most `2 ^ 24` gas") is right and can stay.

## 2. Optional: two conditions that no statement needs

Nothing is wrong here, and no stranger can use it. You may leave it as it is.

- **Statements**: `pool_call` (`System.lean:91`), `pool_call_complete` (line 111), `pool_refuses` (line 137) and `pool_code` (line 240). They speak only of
  a state that is `Live` (line 51).
- **What `Live` asks for**: among other things, that the Pool and the bare implementation are both at revision 12 or higher, and that no
  initialisation is in progress (`pool` and `bareImplementation`, lines 55 and 56).
- **What I found**: the four statements hold without these two conditions, and so does `NonVacuousWitnesses`.
- **Why it matters a little**: whether the real accounts are in that state is a fact about the chain that nobody in this project could look up yet.
  If one of them were not, the four statements would say nothing about the real Pool, although they are true of it.
- **What to do, if you like**: drop the two conditions, and `Initialised` (line 47), which nothing else uses.

## Two more comments, if you change the files anyway

No statement depends on these.

- `PoolInterface.lean:253` refers to `specifier-handoff.md`. There is no such file in the workspace.
- `AavePoolEthImpl.lean:176`, above `malformed_rejected`: "an argument that is not of its type" never succeeds. Since correction 1 of trial 01,
  the assets of `flashLoan` are an exception, as `PoolInterface.lean` says.

```diff
--- a/Spec/AavePoolEthImpl.lean
+++ b/Spec/AavePoolEthImpl.lean
@@ -174,7 +174,10 @@
 def nonpayable_reverts : Prop := RevertsWithGas CODE fun message _ => message.value ≠ 0
 
 /-- An unknown selector, short calldata, an argument that is not of its type, and an array, `bytes` or
-struct that leaves the calldata: no such call succeeds, and none gets to send anything. -/
+struct that leaves the calldata: no such call succeeds, and none gets to send anything.
+
+The assets of `flashLoan` are the one exception: there any words are well formed, as
+`Spec/PoolInterface.lean` says. For the values that `Framed` leaves open, see the statements below. -/
 def malformed_rejected : Prop := Rejects CODE fun message _ => ¬Framed message.calldata
 def malformed_reverts : Prop := RevertsWithGas CODE fun message _ => ¬Framed message.calldata
 
@@ -207,7 +210,8 @@
 /-! ## I-3: one-time initialisation -/
 
 /-- `message` calls `initialize` on an account with code that is at revision 12 or higher, and not in
-the middle of an initialisation. The Pool is such an account, and so is the bare implementation. -/
+the middle of an initialisation. The Pool and the bare implementation should both be such accounts, but that is
+a fact about the chain. -/
 def CallsInitializeAgain (message : Msg) (w : World) : Prop :=
   HasSelector message.calldata INITIALIZE ∧ HasCode w.base message.currentTarget ∧
     REVISION ≤ w.revision ∧ ¬w.Initializing
--- a/Spec/PoolInterface.lean
+++ b/Spec/PoolInterface.lean
@@ -250,7 +250,7 @@
 
 The documents do not say if this is a bad encoding. So no statement says that such a call fails, or that it
 does what `poolScript` says. A `multicall` of this kind can succeed. `multicall_undone_if_one_fails` and the
-invariants hold for it all the same. `specifier-handoff.md` reports this. -/
+invariants hold for it all the same. -/
 def PointsBack (data : ByteArray) : Prop :=
   (HasSelector data 0xac9650d8 ∧
     let start := 4 + (calldataWord data 0).toNat
--- a/Spec/Run.lean
+++ b/Spec/Run.lean
@@ -25,7 +25,7 @@
 open EthLib.Base (Fork U256 Address)
 open EthLib.Execution.Evm
 open EthLib.Execution.Evm.Logic
-open EthLib.Execution.Evm.GasCosts (TX_MAX_GAS_LIMIT)
+open EthLib.Execution.Evm.GasCosts (TX_BASE TX_MAX_GAS_LIMIT)
 open EthLib.Execution.State (EMPTY_CODE_HASH TransactionState)
 open EthLib.Execution.Transactions (HasCodes)
 open EthLib.Execution.Blocks (Log)
@@ -212,6 +212,21 @@
   depth : message.depth < STACK_DEPTH_LIMIT
   /-- The calldata is at most 64 KiB. -/
   calldata : message.calldata.size ≤ 2 ^ 16
+
+/-- The most gas that a liveness statement may call "enough".
+
+No call in a transaction ever has `TX_MAX_GAS_LIMIT` gas: before any code runs, the transaction pays for
+itself and for its calldata. A statement that asks for so much says nothing about any real call.
+
+This number is one that a transaction can hand to the contract that it calls, also with the largest calldata
+of `Ready`. What is left over is for an access list, and for a few contracts between the transaction and the
+Pool. -/
+def CALL_GAS : Nat := 15000000
+
+/-- A transaction with the highest gas limit can hand over `CALL_GAS`, even after it has paid for itself and
+for 64 KiB of calldata without a zero byte. -/
+theorem callGas_fits : TX_BASE + txDataNonZeroCost F * 2 ^ 16 + CALL_GAS ≤ TX_MAX_GAS_LIMIT := by
+  decide
 
 /-! ## What the code of one account reads and writes -/
 
@@ -513,12 +528,12 @@
 
 /-- Liveness: with enough gas `code` does all that the script says, and does not stop early.
 
-"Enough" is one number for all such calls, and no more than a transaction may carry. The run always
-has an outcome. That it follows the script to its end is only claimed for callees that leave `code`
-the gas for it, as `modest` says. -/
+"Enough" is one number for all such calls, and no more than a transaction can hand to the contract that it
+calls (`CALL_GAS`). The run always has an outcome. That it follows the script to its end is only claimed for
+callees that leave `code` the gas for it, as `modest` says. -/
 def FinishesIf {α : Type} (modest : List OutCall → Prop) (code : ByteArray)
     (covers : α → Msg → World → Prop) (script : α → Msg → World → Script) : Prop :=
-  ∃ minGas, minGas ≤ TX_MAX_GAS_LIMIT ∧
+  ∃ minGas, minGas ≤ CALL_GAS ∧
     ∀ (request : α) (message : Msg) (state entry : TransactionState)
       (substate entrySubstate : Substate),
       CallOf code message → minGas ≤ message.gas → Ready message state →
--- a/Spec/System.lean
+++ b/Spec/System.lean
@@ -26,7 +26,6 @@
 open EthLib.Base (Fork U256 Address)
 open EthLib.Execution.Evm
 open EthLib.Execution.Evm.Logic
-open EthLib.Execution.Evm.GasCosts (TX_MAX_GAS_LIMIT)
 open EthLib.Execution.State (TransactionState)
 open AaveV3EthereumVerify.Evm
 open AaveV3EthereumVerify.Spec.AavePoolEth (HasImplementation AuthorisedUpgrade)
@@ -42,18 +41,15 @@
   HoldsCode AaveV3EthereumVerify.Code.AavePoolEth.DEPLOYED_ADDRESS AaveV3EthereumVerify.Code.AavePoolEth.CODE state ∧
   HoldsCode AaveV3EthereumVerify.Code.AavePoolEthImpl.DEPLOYED_ADDRESS AaveV3EthereumVerify.Code.AavePoolEthImpl.CODE state
 
-/-- An account that `initialize` has set up: it is at revision 12 or higher, and no initialisation is
-in progress. -/
-def Initialised (w : World) : Prop := REVISION ≤ w.revision ∧ ¬w.Initializing
-
-/-- The Pool as `docs/SPEC.md` describes it: both contracts are deployed, the proxy points to the
-enrolled implementation, and both accounts are set up. -/
+/-- The Pool as `docs/SPEC.md` describes it: both contracts are deployed, and the proxy points to the
+enrolled implementation.
+
+The revision of the two accounts, and whether an initialisation is in progress, are left open: they are facts
+about the chain, and no statement below needs them. -/
 structure Live (state : TransactionState) : Prop where
   deployed : SystemDeployed state
   implementation :
     (World.of state POOL).storage IMPLEMENTATION_SLOT = POOL_IMPLEMENTATION.toU256
-  pool : Initialised (.of state POOL)
-  bareImplementation : Initialised (.of state POOL_IMPLEMENTATION)
 
 /-! ## What a user of the Pool gets -/
 
@@ -105,11 +101,12 @@
 /-- The same with enough gas: a call of the Pool gets to the end of what `poolScript` says, through the
 proxy and the implementation, and stops early in neither.
 
-"Enough" is one number for all requests, and no more than a transaction may carry. The liveness of each
-contract by itself does not give this, since the implementation gets only what the proxy leaves. The
-claim is for callees that leave the implementation the gas for its own work. -/
+"Enough" is one number for all requests, and no more than a transaction can hand to the contract that it
+calls (`CALL_GAS`). The liveness of each contract by itself does not give this, since the implementation gets
+only what the proxy leaves. The claim is for callees that leave the implementation the gas for its own
+work. -/
 def pool_call_complete : Prop :=
-  ∃ minGas, minGas ≤ TX_MAX_GAS_LIMIT ∧
+  ∃ minGas, minGas ≤ CALL_GAS ∧
     ∀ (request : Request) (message : Msg) (state entry : TransactionState)
       (substate entrySubstate : Substate),
       CallOf Code.AavePoolEth.CODE message → message.currentTarget = POOL →
@@ -352,7 +349,8 @@
 transaction of `user` calls the Pool with `data` and no ether, and `outcome` is true of the state
 before and of the end.
 
-The call meets the premises of the statements above all at once, with the gas of one transaction. -/
+The call meets the premises of the statements above all at once, with gas that one transaction can hand to
+the Pool. -/
 def Shows (stubs : List (Address × ByteArray)) (user : Address) (data : ByteArray)
     (outcome : TransactionState → Frame → Prop) : Prop :=
   ∃ (message : Msg) (state : TransactionState) (substate : Substate) (ended : Frame),
@@ -360,7 +358,7 @@
     (∀ stub ∈ stubs, state.getAccountCode stub.1 = .ok stub.2) ∧
     message.currentTarget = POOL ∧ message.codeAddress = some POOL ∧ message.caller = user ∧
     message.value = 0 ∧ message.shouldTransferValue = true ∧ message.isStatic = false ∧
-    message.depth = 0 ∧ message.gas = TX_MAX_GAS_LIMIT ∧ message.calldata = data ∧
+    message.depth = 0 ∧ message.gas = CALL_GAS ∧ message.calldata = data ∧
     Completed message state substate ended ∧ outcome state ended
 
 /-- The call succeeds with `output`, and `post` is true of the Pool after it. -/
```
