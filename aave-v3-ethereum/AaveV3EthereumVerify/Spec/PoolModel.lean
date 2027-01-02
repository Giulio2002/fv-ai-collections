import AaveV3EthereumVerify.Spec.PoolInterface

/-!
# The reference model of the Pool implementation (`AaveV3EthereumVerify.Spec.PoolModel`)

`poolScript` says for each function of F-4 to F-28 of `docs/SPEC.md` what it must do: which checks it
makes, in which order, which calls it sends and with which bytes, what it writes, and what it
returns. `WellFormed` says which calls that covers.

Two rules hold for every script.
* The caller is the direct caller of the Pool, `message.caller`. The origin of the transaction and the
  kind of the caller play no part.
* After a call the script goes on from the world that the callee left, whatever the callee did. So a
  value from storage is the value at that moment, and not the value at the start.
-/

namespace AaveV3EthereumVerify.Spec

open EthLib.Base (U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Evm

/-! ## The calls to code that is not enrolled -/

/-- `getPriceOracle()` -/
def GET_PRICE_ORACLE : ByteArray := encodeCall 0xfca513a8 []

/-- `getACLManager()` -/
def GET_ACL_MANAGER : ByteArray := encodeCall 0x707cd716 []

/-- `getPoolConfigurator()` -/
def GET_POOL_CONFIGURATOR : ByteArray := encodeCall 0x631adfca []

/-- `getAddress(bytes32)` -/
def getAddressCall (key : U256) : ByteArray := encodeCall 0x21f8a721 [.word key]

/-- `isPoolAdmin(address)` -/
def isPoolAdminCall (account : Address) : ByteArray := encodeCall 0x7be53ca1 [.word account.toU256]

/-- `isFlashBorrower(address)` -/
def isFlashBorrowerCall (account : Address) : ByteArray :=
  encodeCall 0xfa50f297 [.word account.toU256]

/-- `permit(address,address,uint256,uint256,uint8,bytes32,bytes32)` -/
def permitCall (owner spender : Address) (amount deadline : U256) (v : BitVec 8) (r s : U256) :
    ByteArray :=
  encodeCall 0xd505accf (words [owner.toU256, spender.toU256, amount, deadline, numWord v, r, s])

/-! ## Steps that many functions share -/

/-- Ask `dest` a question in a STATICCALL, and go on from the answer.

A static call changes nothing, so the world stays `w`. Without a usable answer the function reverts:
when the call failed, when the reply is too short, and when it is no value of the right type. -/
def ask {α : Type} (w : World) (dest : Address) (input : ByteArray) (decode : Reply → Option α)
    (next : α → Script) : Script :=
  .call .staticcall dest input .mayCheck w fun r =>
    match decode r with
    | some answer => next answer
    | none => .revert none

/-- Ask the provider for an address. -/
def askProvider (w : World) (input : ByteArray) (next : Address → Script) : Script :=
  ask w PROVIDER input Reply.asAddress next

/-- Call a function of a library by DELEGATECALL. A failure is passed on with exactly its data. With a
library without code the function never succeeds: it reverts, or it stops early. -/
def library (w : World) (dest : Address) (selector : Nat) (args : List Abi)
    (next : Reply → Script) : Script :=
  .call .delegatecall dest (encodeCall selector args) .required w fun r =>
    if r.ok then next r else .revert (some r.output)

/-- A guarded function: it reverts while `G` is set, and otherwise sets `G` before all else. -/
def guarded (w : World) (body : World → Script) : Script :=
  if w.Entered then .revert (some REENTRANT_CALL) else body w.enter

/-- A function that reverts while `G` is set, but does not set it (F-15, F-16, F-19). The documents do
not name the error. -/
def unentered (w : World) (body : Script) : Script :=
  if w.Entered then .revert none else body

/-- The end of a guarded function without a result: `G` is cleared, and all else is as the library left
it. `logs` are those of an earlier call. -/
def closing (logs : Array Log) (r : Reply) : Script :=
  .finish r.world.leave (logs ++ r.logs) .empty

/-- The end of a guarded function that returns the `uint256` of the library. -/
def closingWith (logs : Array Log) (r : Reply) : Script :=
  match r.asWord with
  | some value => .finish r.world.leave (logs ++ r.logs) (wordBytes value)
  | none => .revert none

/-- F-20: a guarded function that only the pool configurator may run. -/
def configuring (message : Msg) (w : World) (body : World → Script) : Script :=
  guarded w fun w => askProvider w GET_POOL_CONFIGURATOR fun configurator =>
    if configurator = message.caller then body w else .revert (some CALLER_NOT_POOL_CONFIGURATOR)

/-- F-7 and F-11: `asset.permit(caller, pool, ...)`, then the rest from the world that it left.

A failure is ignored (I-10), but an asset without code makes the function revert (Q-4). -/
def permitting (message : Msg) (w : World) (asset : Address) (amount deadline : U256) (v : BitVec 8)
    (r s : U256) (next : World → Array Log → Script) : Script :=
  .call .call asset (permitCall message.caller message.currentTarget amount deadline v r s) .required w
    fun reply => next reply.world reply.logs

/-- F-10 and F-11: a mode above 2 makes the function revert with `data`.

The documents do not say if this happens before or after the calls that come ahead of the library
call. So the revert may come here, or later in `script`, which has the same check. -/
def checkingMode (mode : U256) (data : Option ByteArray) (script : Script) : Script :=
  if mode.toNat ≤ 2 then script else .either (.revert data) script

/-- F-13 and F-14 on behalf of another user: only for a position manager of that user. -/
def managing (message : Msg) (w : World) (user : Address) (script : Script) : Script :=
  if w.Manages user message.caller then script else .revert (some CALLER_NOT_POSITION_MANAGER)

/-! ## User operations, once `G` is set -/

/-- F-7: `executeSupply`. -/
def supplying (message : Msg) (w : World) (logs : Array Log) (asset : Address) (amount : U256)
    (onBehalfOf : Address) (referral : BitVec 16) : Script :=
  library w SUPPLY_LOGIC 0x66656e4e
    (words [RESERVES, EMODE_CATEGORIES, userConfigSlot onBehalfOf, message.caller.toU256,
      asset.toU256, STRATEGY.toU256, amount, onBehalfOf.toU256, numWord referral,
      w.eMode onBehalfOf])
    (closing logs)

/-- F-11: `executeRepay`. -/
def repaying (message : Msg) (w : World) (logs : Array Log) (asset : Address) (amount mode : U256)
    (onBehalfOf : Address) (useATokens : Bool) : Script :=
  checkingMode mode none <| askProvider w GET_PRICE_ORACLE fun oracle =>
    if mode.toNat ≤ 2 then
      library w BORROW_LOGIC 0x38ca4d8a
        (words [RESERVES, RESERVES_LIST, EMODE_CATEGORIES, userConfigSlot onBehalfOf, asset.toU256,
          message.caller.toU256, STRATEGY.toU256, amount, mode, onBehalfOf.toU256,
          boolWord useATokens, oracle.toU256, w.eMode onBehalfOf])
        (closingWith logs)
    else .revert none

/-- F-13: `executeUseReserveAsCollateral`, for `user`. -/
def settingCollateral (w : World) (asset : Address) (use : Bool) (user : Address) : Script :=
  askProvider w GET_PRICE_ORACLE fun oracle =>
    library w SUPPLY_LOGIC 0xd2309641
      (words [RESERVES, RESERVES_LIST, EMODE_CATEGORIES, userConfigSlot user, user.toU256,
        asset.toU256, boolWord use, oracle.toU256, w.eMode user])
      (closing #[])

/-- F-14: `executeSetUserEMode`, for `user`. -/
def settingEMode (w : World) (id : BitVec 8) (user : Address) : Script :=
  askProvider w GET_PRICE_ORACLE fun oracle =>
    library w SUPPLY_LOGIC 0x1eb87a9c
      (words [RESERVES, RESERVES_LIST, EMODE_CATEGORIES, USERS_EMODE, userConfigSlot user,
        user.toU256, oracle.toU256, numWord id])
      (closing #[])

/-! ## Initialisation -/

/-- F-4: `initialize`, for the right provider if `right`.

The revision becomes 12, and `initializing` ends as it began, so slot 1 is unchanged. If another
initialisation is in progress, the revision may also be left to that one.

`docs/SPEC.md` contradicts itself where another initialisation is in progress and the revision is 12 or
more. F-4 says that the call succeeds and that the revision becomes 12. I-3 says that the call reverts,
and that the revision never falls. So the outcome is left open there: the call may do either. No write of
the Pool leads there, by `revision_never_falls` in `Spec/AavePoolEthImpl.lean`. -/
def initialising (w : World) (right : Bool) : Script :=
  let set := Script.finish (w.store REVISION_SLOT (natWord REVISION)) #[] .empty
  if w.Initializing then
    let nested := Script.either set (.finish w #[] .empty)
    if w.revision < REVISION then
      if right then nested else .revert (some INVALID_ADDRESSES_PROVIDER)
    else .either (.revert none) (if right then nested else .revert none)
  else if REVISION ≤ w.revision then .revert (some ALREADY_INITIALIZED)
  else if right then set
  else .revert (some INVALID_ADDRESSES_PROVIDER)

/-! ## Batches -/

/-- F-5: a DELEGATECALL to the own account for each element, in order, and then all the results.

DELEGATECALL keeps the sender. The first failure ends the batch with the same data, or with
`FailedCall` if there is none. -/
def batching (pool : Address) :
    (elements results : List ByteArray) → Array Log → World → Script
  | [], results, logs, w => .finish w logs (encodeArgs [.list (results.map .bytes)])
  | element :: rest, results, logs, w =>
    .call .delegatecall pool element .required w fun r =>
      if r.ok then batching pool rest (results ++ [r.output]) (logs ++ r.logs) r.world
      else .revert (some (if r.output.size = 0 then FAILED_CALL else r.output))

/-! ## Configuration writes -/

/-- F-22: the configurator sets one member of `_eModeCategories[id]`, for an `id` other than 0. -/
def settingCategory (message : Msg) (w : World) (id : BitVec 8) (slot : U256) (byte bytes : Nat)
    (value : U256) : Script :=
  configuring message w fun w =>
    if id = 0 then .revert (some EMODE_CATEGORY_RESERVED)
    else .finish (w.storeField (categorySlot id + slot) byte bytes value).leave #[] .empty

/-- F-22: `w'` is `w` after `configureEModeCategory` and with `G` clear.

The five members are set, the label as Solidity lays out strings. The three bitmaps, the unused bytes
and every other slot are kept. The words of an old label that the new one does not use may be wiped. -/
structure Configured (w : World) (id : BitVec 8) (ltv threshold bonus : BitVec 16) (isolated : Bool)
    (old label : ByteArray) (w' : World) : Prop where
  base : w'.base = w.base
  transient : w'.transient = w.leave.transient
  numbers : w'.storage (categorySlot id) =
    setField (setField (setField (setField (w.storage (categorySlot id))
      0 2 (numWord ltv)) 2 2 (numWord threshold)) 4 2 (numWord bonus)) 22 1 (boolWord isolated)
  text : w'.HoldsString (World.labelSlot id) label
  wiped : ∀ i, chunks label ≤ i → i < chunks old →
    let slot := chunkSlot (World.labelSlot id) i
    w'.storage slot = w.storage slot ∨ w'.storage slot = 0
  others : ∀ slot, slot ≠ categorySlot id → slot ≠ World.labelSlot id →
    (∀ i, i < max (chunks old) (chunks label) → slot ≠ chunkSlot (World.labelSlot id) i) →
    w'.storage slot = w.storage slot

/-! ## Interest (F-24, F-25) -/

/-- `1e27`. -/
def RAY : Nat := 10 ^ 27

/-- The seconds of a year of 365 days. -/
def YEAR : Nat := 31536000

/-- `rayMul(a, b)`: the product, rounded half up, or nothing if it does not fit a word. -/
def rayMul (a b : Nat) : Option Nat :=
  if a * b + RAY / 2 < 2 ^ 256 then some ((a * b + RAY / 2) / RAY) else none

/-- F-24, for an index and a rate that were stored at the time `last`. -/
def normalizedIncome (index rate last now : Nat) : Option Nat :=
  if last = now then some index else rayMul (RAY + rate * (now - last) / YEAR) index

/-- F-25, for an index and a rate that were stored at the time `last`. -/
def normalizedDebt (index rate last now : Nat) : Option Nat :=
  if last = now then some index
  else do
    let q := rate * (now - last) / YEAR
    let third ← rayMul q (q / 6)
    let second ← rayMul q (q / 2 + third)
    rayMul (RAY + q + second) index

/-! ## Views -/

/-- The addresses of `_reservesList`, in order and without the gaps. -/
def World.reservesList (w : World) : List U256 :=
  ((List.range w.reservesCount.toNat).map fun i => w.listed (natWord i)).filter (· ≠ 0)

/-- F-24 to F-28: what a view answers. It writes nothing, and does not look at `G`.

`label` is the label that the storage holds for the eMode category that the call names. -/
def viewScript (view : PoolView) (label : ByteArray) (message : Msg) (w : World) : Script :=
  let answer (values : List U256) : Script := .finish w #[] (encodeArgs (words values))
  let now := message.blockEnv.timestamp.toNat
  match view with
  | .ADDRESSES_PROVIDER => answer [PROVIDER.toU256]
  | .FLASHLOAN_PREMIUM_TOTAL => answer [w.premium]
  | .FLASHLOAN_PREMIUM_TO_PROTOCOL => answer [10000]
  | .MAX_NUMBER_RESERVES => answer [natWord MAX_RESERVES]
  | .POOL_REVISION => answer [natWord REVISION]
  | .RESERVE_INTEREST_RATE_STRATEGY => answer [STRATEGY.toU256]
  | .UMBRELLA => answer [UMBRELLA_KEY]
  | .getBorrowLogic => answer [BORROW_LOGIC.toU256]
  | .getFlashLoanLogic => answer [FLASH_LOAN_LOGIC.toU256]
  | .getLiquidationLogic => answer [LIQUIDATION_LOGIC.toU256]
  | .getPoolLogic => answer [POOL_LOGIC.toU256]
  | .getSupplyLogic => answer [SUPPLY_LOGIC.toU256]
  | .getConfiguration asset => answer [w.configuration asset]
  | .getEModeCategoryBorrowableBitmap id => answer [w.borrowableBitmap id]
  | .getEModeCategoryCollateralBitmap id => answer [w.collateralBitmap id]
  | .getEModeCategoryCollateralConfig id =>
    answer [w.ltv id, w.liquidationThreshold id, w.liquidationBonus id]
  | .getEModeCategoryData id =>
    -- The address is the price source, a removed feature.
    .finish w #[] (encodeArgs [.struct
      [.word (w.ltv id), .word (w.liquidationThreshold id), .word (w.liquidationBonus id), .word 0,
        .bytes label]])
  | .getEModeCategoryLabel _ => .finish w #[] (encodeArgs [.bytes label])
  | .getEModeCategoryLtvzeroBitmap id => answer [w.ltvzeroBitmap id]
  | .getIsEModeCategoryIsolated id => answer [boolWord (w.isolated id ≠ 0)]
  | .getLiquidationGracePeriod asset => answer [w.gracePeriodUntil asset]
  | .getReserveAToken asset => answer [w.aToken asset]
  | .getReserveAddressById id => answer [w.listed (numWord id)]
  | .getReserveData asset =>
    askProvider w (getAddressCall MOCK_STABLE_DEBT_KEY) fun mockStableDebt =>
      -- The three zeros are the stable rate, `unbacked` and `isolationModeTotalDebt`.
      answer [w.configuration asset, w.liquidityIndex asset, w.liquidityRate asset,
        w.variableBorrowIndex asset, w.variableBorrowRate asset, 0, w.lastUpdate asset,
        w.reserveId asset, w.aToken asset, mockStableDebt.toU256, w.variableDebtToken asset,
        STRATEGY.toU256, w.accruedToTreasury asset, 0, 0]
  | .getReserveDeficit asset => answer [w.deficit asset]
  | .getReserveNormalizedIncome asset =>
    match normalizedIncome (w.liquidityIndex asset).toNat (w.liquidityRate asset).toNat
        (w.lastUpdate asset).toNat now with
    | some value => answer [natWord value]
    | none => .revert none
  | .getReserveNormalizedVariableDebt asset =>
    match normalizedDebt (w.variableBorrowIndex asset).toNat (w.variableBorrowRate asset).toNat
        (w.lastUpdate asset).toNat now with
    | some value => answer [natWord value]
    | none => .revert none
  | .getReserveVariableDebtToken asset => answer [w.variableDebtToken asset]
  | .getReservesCount => answer [w.reservesCount]
  | .getReservesList => .finish w #[] (encodeArgs [.list (words w.reservesList)])
  | .getUserAccountData user =>
    -- A library call, and so the one view that DELEGATECALLs. A-1 covers what the library does.
    askProvider w GET_PRICE_ORACLE fun oracle =>
      library w POOL_LOGIC 0x26ec273f
        (words [RESERVES, RESERVES_LIST, EMODE_CATEGORIES, w.userConfig user, user.toU256,
          oracle.toU256, w.eMode user])
        fun r => match r.asWords 6 with
          | some values => .finish r.world r.logs (encodeArgs (words values))
          | none => .revert none
  | .getUserConfiguration user => answer [w.userConfig user]
  | .getUserEMode user => answer [w.eMode user]
  | .getVirtualUnderlyingBalance asset => answer [w.virtualBalance asset]
  | .isApprovedPositionManager user manager => answer [boolWord (w.Manages user manager)]

/-! ## All the functions -/

/-- A request to the Pool: a call, and the label that the storage holds for the eMode category that the
call names. Only three functions read or replace that label. For the others it says nothing. -/
structure Request where
  call : PoolCall
  label : ByteArray

/-- What the Pool does for a request, in the world `w` in which its code starts. -/
def poolScript (request : Request) (message : Msg) (w : World) : Script :=
  let caller := message.caller
  let pool := message.currentTarget
  match request.call with
  -- F-4
  | .initialize provider => initialising w (provider = PROVIDER)
  -- F-5
  | .multicall elements => batching pool elements [] #[] w
  -- F-6
  | .approvePositionManager manager approve =>
    if decide (w.Manages caller manager) = approve then .finish w #[] .empty
    else .finish (w.setManager caller manager approve)
      #[if approve then managerApproved pool caller manager else managerRevoked pool caller manager]
      .empty
  | .renouncePositionManagerRole user =>
    if w.Manages user caller then
      .finish (w.setManager user caller false) #[managerRevoked pool user caller] .empty
    else .finish w #[] .empty
  -- F-7
  | .supply asset amount onBehalfOf referral | .deposit asset amount onBehalfOf referral =>
    guarded w fun w => supplying message w #[] asset amount onBehalfOf referral
  | .supplyWithPermit asset amount onBehalfOf referral deadline v r s =>
    guarded w fun w => permitting message w asset amount deadline v r s fun w logs =>
      supplying message w logs asset amount onBehalfOf referral
  -- F-8
  | .withdraw asset amount recipient => guarded w fun w =>
    askProvider w GET_PRICE_ORACLE fun oracle =>
      library w SUPPLY_LOGIC 0x186dea44
        (words [RESERVES, RESERVES_LIST, EMODE_CATEGORIES, userConfigSlot caller, caller.toU256,
          asset.toU256, STRATEGY.toU256, amount, recipient.toU256, oracle.toU256, w.eMode caller])
        (closingWith #[])
  -- F-9
  | .finalizeTransfer asset sender recipient scaledAmount scaledBalanceFromBefore =>
    guarded w fun w =>
      if w.aToken asset = caller.toU256 then
        askProvider w GET_PRICE_ORACLE fun oracle =>
          library w SUPPLY_LOGIC 0x8a5dadd1
            (words [RESERVES, RESERVES_LIST, EMODE_CATEGORIES, USERS_CONFIG, asset.toU256,
              sender.toU256, recipient.toU256, scaledAmount, scaledBalanceFromBefore, oracle.toU256,
              w.eMode sender])
            (closing #[])
      else .revert (some CALLER_NOT_A_TOKEN)
  -- F-10
  | .borrow asset amount mode referral onBehalfOf => guarded w fun w =>
    checkingMode mode (some (panic 0x21)) <| askProvider w GET_PRICE_ORACLE fun oracle =>
      if mode.toNat ≤ 2 then
        library w BORROW_LOGIC 0x1e6473f9
          (words [RESERVES, RESERVES_LIST, EMODE_CATEGORIES, userConfigSlot onBehalfOf, asset.toU256,
            caller.toU256, onBehalfOf.toU256, STRATEGY.toU256, amount, mode, numWord referral,
            boolWord true, oracle.toU256, w.eMode onBehalfOf])
          (closing #[])
      else .revert (some (panic 0x21))
  -- F-11
  | .repay asset amount mode onBehalfOf =>
    guarded w fun w => repaying message w #[] asset amount mode onBehalfOf false
  | .repayWithPermit asset amount mode onBehalfOf deadline v r s => guarded w fun w =>
    checkingMode mode none <| permitting message w asset amount deadline v r s fun w logs =>
      repaying message w logs asset amount mode onBehalfOf false
  | .repayWithATokens asset amount mode =>
    guarded w fun w => repaying message w #[] asset amount mode caller true
  -- F-12
  | .liquidationCall collateral debt borrower debtToCover receiveAToken => guarded w fun w =>
    askProvider w GET_PRICE_ORACLE fun oracle =>
      library w LIQUIDATION_LOGIC 0x83c1087d
        (words [RESERVES, RESERVES_LIST, USERS_CONFIG, EMODE_CATEGORIES, caller.toU256, debtToCover,
          collateral.toU256, debt.toU256, borrower.toU256, boolWord receiveAToken, oracle.toU256,
          w.eMode borrower, STRATEGY.toU256])
        (closing #[])
  -- F-13
  | .setUserUseReserveAsCollateral asset use =>
    guarded w fun w => settingCollateral w asset use caller
  | .setUserUseReserveAsCollateralOnBehalfOf asset use user =>
    guarded w fun w => managing message w user (settingCollateral w asset use user)
  -- F-14
  | .setUserEMode id => guarded w fun w => settingEMode w id caller
  | .setUserEModeOnBehalfOf id user =>
    guarded w fun w => managing message w user (settingEMode w id user)
  -- F-15
  | .flashLoan receiver assets amounts modes onBehalfOf params referral => unentered w <|
    askProvider w GET_ACL_MANAGER fun acl =>
      ask w acl (isFlashBorrowerCall caller) Reply.asBool fun waived =>
        library w FLASH_LOAN_LOGIC 0x2e7263ea
          (words [RESERVES, RESERVES_LIST, EMODE_CATEGORIES, userConfigSlot onBehalfOf] ++
            [.struct [.word caller.toU256, .word receiver.toU256,
              .list (words (assets.map Address.toU256)), .list (words amounts), .list (words modes),
              .word STRATEGY.toU256, .word onBehalfOf.toU256, .bytes params,
              .word (numWord referral), .word w.premium, .word PROVIDER.toU256, .word pool.toU256,
              .word (boolWord waived)]])
          fun r => .finish r.world r.logs .empty
  -- F-16
  | .flashLoanSimple receiver asset amount params referral => unentered w <|
    library w FLASH_LOAN_LOGIC 0xa1fe0e8d
      [.word (reserveSlot asset),
        .struct [.word caller.toU256, .word receiver.toU256, .word asset.toU256,
          .word STRATEGY.toU256, .word amount, .bytes params, .word (numWord referral),
          .word w.premium]]
      fun r => .finish r.world r.logs .empty
  -- F-17
  | .mintToTreasury assets => guarded w fun w =>
    library w POOL_LOGIC 0x48c2ca8c
      [.word RESERVES, .list (words (assets.map Address.toU256))] (closing #[])
  -- F-18
  | .eliminateReserveDeficit asset amount => guarded w fun w =>
    askProvider w (getAddressCall UMBRELLA_KEY) fun umbrella =>
      if umbrella = caller then
        library w LIQUIDATION_LOGIC 0x7e9e608c
          (words [RESERVES, userConfigSlot caller, caller.toU256, asset.toU256, STRATEGY.toU256,
            amount])
          (closingWith #[])
      else .revert (some CALLER_NOT_UMBRELLA)
  -- F-19
  | .rescueTokens token recipient amount => unentered w <|
    askProvider w GET_ACL_MANAGER fun acl =>
      ask w acl (isPoolAdminCall caller) Reply.asBool fun isAdmin =>
        if isAdmin then
          library w POOL_LOGIC 0x87b322b2 (words [token.toU256, recipient.toU256, amount])
            fun r => .finish r.world r.logs .empty
        else .revert (some CALLER_NOT_POOL_ADMIN)
  -- F-21
  | .initReserve asset aToken variableDebtToken => configuring message w fun w =>
    library w POOL_LOGIC 0x69fc1bdf
      (words [RESERVES, RESERVES_LIST, asset.toU256, aToken.toU256, variableDebtToken.toU256,
        w.reservesCount, natWord MAX_RESERVES])
      fun r => match r.asBool with
        | some true =>
          let count := r.world.reservesCount.toNat + 1
          if count < 2 ^ 16 then
            .finish (r.world.storeField COUNT_SLOT 8 2 (natWord count)).leave r.logs .empty
          else .revert none
        | some false => .finish r.world.leave r.logs .empty
        | none => .revert none
  -- F-22
  | .setConfiguration asset configuration => configuring message w fun w =>
    if asset.toU256 = 0 then .revert (some ZERO_ADDRESS_NOT_VALID)
    else if w.Listed asset then
      .finish (w.store (reserveSlot asset) configuration).leave #[] .empty
    else .revert (some ASSET_NOT_LISTED)
  | .updateFlashloanPremium premium => configuring message w fun w =>
    .finish (w.storeField PREMIUM_SLOT 0 16 (numWord premium)).leave #[] .empty
  | .configureEModeCategory id ltv threshold bonus isolated label => configuring message w fun w =>
    if id = 0 then .revert (some EMODE_CATEGORY_RESERVED)
    else .finishIn (Configured w id ltv threshold bonus isolated request.label label) #[] .empty
  | .configureEModeCategoryCollateralBitmap id bitmap =>
    settingCategory message w id 0 6 16 (numWord bitmap)
  | .configureEModeCategoryBorrowableBitmap id bitmap =>
    settingCategory message w id 2 0 16 (numWord bitmap)
  | .configureEModeCategoryLtvzeroBitmap id bitmap =>
    settingCategory message w id 2 16 16 (numWord bitmap)
  | .configureEModeCategoryIsolated id isolated =>
    settingCategory message w id 0 22 1 (boolWord isolated)
  -- F-23
  | .syncIndexesState asset => configuring message w fun w =>
    library w POOL_LOGIC 0xd4934153 (words [reserveSlot asset]) (closing #[])
  | .syncRatesState asset => configuring message w fun w =>
    library w POOL_LOGIC 0x41a8c05e (words [reserveSlot asset, asset.toU256, STRATEGY.toU256])
      (closing #[])
  | .setLiquidationGracePeriod asset expiry => configuring message w fun w =>
    if w.Listed asset then
      library w POOL_LOGIC 0x6ae43813 (words [RESERVES, asset.toU256, numWord expiry]) (closing #[])
    else .revert (some ASSET_NOT_LISTED)
  -- F-24 to F-28
  | .view function => viewScript function request.label message w

/-! ## The calls that the scripts cover -/

/-- The words of a label of `count` words lie apart from the three slots of its category.

They start at a Keccak hash, so an overlap is not known to happen. -/
def LabelApart (id : BitVec 8) (count : Nat) : Prop :=
  ∀ i < count, ∀ k < 3, chunkSlot (World.labelSlot id) i ≠ categorySlot id + natWord k

/-- What a few functions take for granted, besides a well-formed call. The live Pool meets it. -/
def Request.Assumes (request : Request) (message : Msg) (w : World) : Prop :=
  match request.call with
  -- The account that the code runs on is a contract, as the proxy and the implementation are. The byte
  -- of a `bool` in storage is 0 or 1.
  | .initialize _ => HasCode w.base message.currentTarget ∧ w.initializingByte.toNat ≤ 1
  | .approvePositionManager manager _ => (w.managerByte message.caller manager).toNat ≤ 1
  -- The storage holds some label for the category, in the layout of Solidity.
  | .configureEModeCategory id _ _ _ _ label =>
    w.HoldsString (World.labelSlot id) request.label ∧ request.label.size < 2 ^ 32 ∧
      LabelApart id (max (chunks request.label) (chunks label))
  | .view (.getEModeCategoryData id) | .view (.getEModeCategoryLabel id) =>
    w.HoldsString (World.labelSlot id) request.label ∧ request.label.size < 2 ^ 32
  -- Times have 40 bits, and no reserve was updated in the future.
  | .view (.getReserveNormalizedIncome asset) | .view (.getReserveNormalizedVariableDebt asset) =>
    message.blockEnv.timestamp.toNat < 2 ^ 40 ∧
      (w.lastUpdate asset).toNat ≤ message.blockEnv.timestamp.toNat
  | _ => True

/-- `message` makes this request: well-formed calldata, no ether, and what the function assumes. -/
structure WellFormed (request : Request) (message : Msg) (w : World) : Prop where
  decodes : request.call.Decodes message.calldata
  value : message.value = 0
  /-- If the function looks at `G`, then the slot of `G` holds the word of a `bool`. -/
  flag : SelectorIn message.calldata (GUARDED ++ CHECKED_ONLY) → (w.transient GUARD_SLOT).toNat ≤ 1
  assumes : request.Assumes message w

/-- What only the liveness statements ask for on top: the call may write if the function does, and the
sizes in storage are such that one transaction can pay for the work. -/
def Request.Affordable (request : Request) (message : Msg) (w : World) : Prop :=
  match request.call with
  | .view (.getEModeCategoryData _) | .view (.getEModeCategoryLabel _) => request.label.size ≤ 1024
  | .view .getReservesList => w.reservesCount.toNat ≤ MAX_RESERVES
  | .view _ => True
  | .configureEModeCategory _ _ _ _ _ label =>
    message.isStatic = false ∧ label.size ≤ 1024 ∧ request.label.size ≤ 1024
  -- Many elements may name the same bytes, so their sizes count apart from that of the calldata.
  | .multicall elements =>
    message.isStatic = false ∧ elements.length ≤ 256 ∧
      (elements.map ByteArray.size).sum ≤ 2 ^ 16
  | _ => message.isStatic = false

/-- The number of the requirement F-n of `docs/SPEC.md` that describes a function. -/
def PoolCall.requirement : PoolCall → Nat
  | .initialize _ => 4
  | .multicall _ => 5
  | .approvePositionManager _ _ | .renouncePositionManagerRole _ => 6
  | .supply _ _ _ _ | .deposit _ _ _ _ | .supplyWithPermit _ _ _ _ _ _ _ _ => 7
  | .withdraw _ _ _ => 8
  | .finalizeTransfer _ _ _ _ _ => 9
  | .borrow _ _ _ _ _ => 10
  | .repay _ _ _ _ | .repayWithPermit _ _ _ _ _ _ _ _ | .repayWithATokens _ _ _ => 11
  | .liquidationCall _ _ _ _ _ => 12
  | .setUserUseReserveAsCollateral _ _ | .setUserUseReserveAsCollateralOnBehalfOf _ _ _ => 13
  | .setUserEMode _ | .setUserEModeOnBehalfOf _ _ => 14
  | .flashLoan _ _ _ _ _ _ _ => 15
  | .flashLoanSimple _ _ _ _ _ => 16
  | .mintToTreasury _ => 17
  | .eliminateReserveDeficit _ _ => 18
  | .rescueTokens _ _ _ => 19
  | .initReserve _ _ _ => 21
  | .setConfiguration _ _ | .updateFlashloanPremium _ | .configureEModeCategory _ _ _ _ _ _
  | .configureEModeCategoryCollateralBitmap _ _ | .configureEModeCategoryBorrowableBitmap _ _
  | .configureEModeCategoryLtvzeroBitmap _ _ | .configureEModeCategoryIsolated _ _ => 22
  | .syncIndexesState _ | .syncRatesState _ | .setLiquidationGracePeriod _ _ => 23
  | .view (.getReserveNormalizedIncome _) => 24
  | .view (.getReserveNormalizedVariableDebt _) => 25
  | .view (.getUserAccountData _) => 26
  | .view (.getReserveData _) => 27
  | .view _ => 28

end AaveV3EthereumVerify.Spec
