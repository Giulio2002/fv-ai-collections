import AaveV3EthereumVerify.Spec.Layout

/-!
# The interface of the Pool implementation (`AaveV3EthereumVerify.Spec.PoolInterface`)

`PoolCall` lists every function of Appendix A of `docs/SPEC.md`, with typed arguments, and
`PoolCall.Decodes` says which calldata is a well-formed call of it.

An argument that does not fit its type, a head that is cut short and an array that leaves the
calldata are not well formed. Bytes after the arguments are allowed.

The assets of `flashLoan` are the one exception, also to the rule of `docs/SPEC.md` that badly encoded
arguments revert. Any words are well formed there, and each stands for the address in its low 160 bits.
-/

namespace AaveV3EthereumVerify.Spec

open EthLib.Base (U256 Address toAddressMasked)
open EthLib.Execution.Evm
open AaveV3EthereumVerify.Evm

/-- The view functions of the Pool. -/
inductive PoolView where
  | ADDRESSES_PROVIDER
  | FLASHLOAN_PREMIUM_TOTAL
  | FLASHLOAN_PREMIUM_TO_PROTOCOL
  | MAX_NUMBER_RESERVES
  | POOL_REVISION
  | RESERVE_INTEREST_RATE_STRATEGY
  | UMBRELLA
  | getBorrowLogic
  | getFlashLoanLogic
  | getLiquidationLogic
  | getPoolLogic
  | getSupplyLogic
  | getConfiguration (asset : Address)
  | getEModeCategoryBorrowableBitmap (id : BitVec 8)
  | getEModeCategoryCollateralBitmap (id : BitVec 8)
  | getEModeCategoryCollateralConfig (id : BitVec 8)
  | getEModeCategoryData (id : BitVec 8)
  | getEModeCategoryLabel (id : BitVec 8)
  | getEModeCategoryLtvzeroBitmap (id : BitVec 8)
  | getIsEModeCategoryIsolated (id : BitVec 8)
  | getLiquidationGracePeriod (asset : Address)
  | getReserveAToken (asset : Address)
  | getReserveAddressById (id : BitVec 16)
  | getReserveData (asset : Address)
  | getReserveDeficit (asset : Address)
  | getReserveNormalizedIncome (asset : Address)
  | getReserveNormalizedVariableDebt (asset : Address)
  | getReserveVariableDebtToken (asset : Address)
  | getReservesCount
  | getReservesList
  | getUserAccountData (user : Address)
  | getUserConfiguration (user : Address)
  | getUserEMode (user : Address)
  | getVirtualUnderlyingBalance (asset : Address)
  | isApprovedPositionManager (user manager : Address)

/-- The functions of the Pool. -/
inductive PoolCall where
  | initialize (provider : Address)
  | multicall (items : List ByteArray)
  | approvePositionManager (manager : Address) (approve : Bool)
  | renouncePositionManagerRole (user : Address)
  | supply (asset : Address) (amount : U256) (onBehalfOf : Address) (referral : BitVec 16)
  | deposit (asset : Address) (amount : U256) (onBehalfOf : Address) (referral : BitVec 16)
  | supplyWithPermit (asset : Address) (amount : U256) (onBehalfOf : Address)
      (referral : BitVec 16) (deadline : U256) (v : BitVec 8) (r s : U256)
  | withdraw (asset : Address) (amount : U256) (recipient : Address)
  | finalizeTransfer (asset sender recipient : Address)
      (scaledAmount scaledBalanceFromBefore : U256)
  | borrow (asset : Address) (amount mode : U256) (referral : BitVec 16) (onBehalfOf : Address)
  | repay (asset : Address) (amount mode : U256) (onBehalfOf : Address)
  | repayWithPermit (asset : Address) (amount mode : U256) (onBehalfOf : Address)
      (deadline : U256) (v : BitVec 8) (r s : U256)
  | repayWithATokens (asset : Address) (amount mode : U256)
  | liquidationCall (collateral debt borrower : Address) (debtToCover : U256)
      (receiveAToken : Bool)
  | setUserUseReserveAsCollateral (asset : Address) (use : Bool)
  | setUserUseReserveAsCollateralOnBehalfOf (asset : Address) (use : Bool) (user : Address)
  | setUserEMode (id : BitVec 8)
  | setUserEModeOnBehalfOf (id : BitVec 8) (user : Address)
  | flashLoan (receiver : Address) (assets : List Address) (amounts modes : List U256)
      (onBehalfOf : Address) (params : ByteArray) (referral : BitVec 16)
  | flashLoanSimple (receiver asset : Address) (amount : U256) (params : ByteArray)
      (referral : BitVec 16)
  | mintToTreasury (assets : List Address)
  | eliminateReserveDeficit (asset : Address) (amount : U256)
  | rescueTokens (token recipient : Address) (amount : U256)
  | initReserve (asset aToken variableDebtToken : Address)
  | setConfiguration (asset : Address) (configuration : U256)
  | updateFlashloanPremium (premium : BitVec 128)
  | configureEModeCategory (id : BitVec 8) (ltv threshold bonus : BitVec 16) (isolated : Bool)
      (label : ByteArray)
  | configureEModeCategoryCollateralBitmap (id : BitVec 8) (bitmap : BitVec 128)
  | configureEModeCategoryBorrowableBitmap (id : BitVec 8) (bitmap : BitVec 128)
  | configureEModeCategoryLtvzeroBitmap (id : BitVec 8) (bitmap : BitVec 128)
  | configureEModeCategoryIsolated (id : BitVec 8) (isolated : Bool)
  | syncIndexesState (asset : Address)
  | syncRatesState (asset : Address)
  | setLiquidationGracePeriod (asset : Address) (expiry : BitVec 40)
  | view (function : PoolView)

/-- The word of a number of fewer bits. -/
abbrev numWord {n : Nat} (x : BitVec n) : U256 := x.setWidth 256

/-- The selector and the arguments of a view. -/
def PoolView.head : PoolView → Nat × List U256
  | .ADDRESSES_PROVIDER => (0x0542975c, [])
  | .FLASHLOAN_PREMIUM_TOTAL => (0x074b2e43, [])
  | .FLASHLOAN_PREMIUM_TO_PROTOCOL => (0x6a99c036, [])
  | .MAX_NUMBER_RESERVES => (0xf8119d51, [])
  | .POOL_REVISION => (0x0148170e, [])
  | .RESERVE_INTEREST_RATE_STRATEGY => (0x1b8feb0e, [])
  | .UMBRELLA => (0x71459c15, [])
  | .getBorrowLogic => (0x2be29fa7, [])
  | .getFlashLoanLogic => (0x348fde0f, [])
  | .getLiquidationLogic => (0x911a3413, [])
  | .getPoolLogic => (0xd3350155, [])
  | .getSupplyLogic => (0x870e7744, [])
  | .getConfiguration asset => (0xc44b11f7, [asset.toU256])
  | .getEModeCategoryBorrowableBitmap id => (0x903a2c71, [numWord id])
  | .getEModeCategoryCollateralBitmap id => (0xb0771dba, [numWord id])
  | .getEModeCategoryCollateralConfig id => (0xb286f467, [numWord id])
  | .getEModeCategoryData id => (0x6c6f6ae1, [numWord id])
  | .getEModeCategoryLabel id => (0x2083e183, [numWord id])
  | .getEModeCategoryLtvzeroBitmap id => (0xfd89dee5, [numWord id])
  | .getIsEModeCategoryIsolated id => (0x05f68acb, [numWord id])
  | .getLiquidationGracePeriod asset => (0x5c9a8b18, [asset.toU256])
  | .getReserveAToken asset => (0xcff027d9, [asset.toU256])
  | .getReserveAddressById id => (0x52751797, [numWord id])
  | .getReserveData asset => (0x35ea6a75, [asset.toU256])
  | .getReserveDeficit asset => (0xc952485d, [asset.toU256])
  | .getReserveNormalizedIncome asset => (0xd15e0053, [asset.toU256])
  | .getReserveNormalizedVariableDebt asset => (0x386497fd, [asset.toU256])
  | .getReserveVariableDebtToken asset => (0x365090a0, [asset.toU256])
  | .getReservesCount => (0x72218d04, [])
  | .getReservesList => (0xd1946dbc, [])
  | .getUserAccountData user => (0xbf92857c, [user.toU256])
  | .getUserConfiguration user => (0x4417a583, [user.toU256])
  | .getUserEMode user => (0xeddf1b79, [user.toU256])
  | .getVirtualUnderlyingBalance asset => (0x6fb07f96, [asset.toU256])
  | .isApprovedPositionManager user manager => (0xf9c2bd87, [user.toU256, manager.toU256])

/-- The calldata is a call of `flashLoan` whose array of assets has the words `assets`. -/
def FlashLoanArgs (data : ByteArray) (receiver : Address) (assets amounts modes : List U256)
    (onBehalfOf : Address) (params : ByteArray) (referral : BitVec 16) : Prop :=
  ∃ atAssets atAmounts atModes atParams,
    Args data 0xab9c4b5d [receiver.toU256, atAssets, atAmounts, atModes, onBehalfOf.toU256,
      atParams, numWord referral] ∧
    ArrayAt data 4 atAssets assets ∧ ArrayAt data 4 atAmounts amounts ∧
    ArrayAt data 4 atModes modes ∧ BytesAt data 4 atParams params

/-- The calldata is a well-formed call of the function, with these arguments. -/
def PoolCall.Decodes (data : ByteArray) : PoolCall → Prop
  | .initialize provider => Args data 0xc4d66de8 [provider.toU256]
  | .multicall items => ∃ start, Args data 0xac9650d8 [start] ∧ BytesListAt data 4 start items
  | .approvePositionManager manager approve =>
      Args data 0xb8caa7c5 [manager.toU256, boolWord approve]
  | .renouncePositionManagerRole user => Args data 0xfea149a6 [user.toU256]
  | .supply asset amount onBehalfOf referral =>
      Args data 0x617ba037 [asset.toU256, amount, onBehalfOf.toU256, numWord referral]
  | .deposit asset amount onBehalfOf referral =>
      Args data 0xe8eda9df [asset.toU256, amount, onBehalfOf.toU256, numWord referral]
  | .supplyWithPermit asset amount onBehalfOf referral deadline v r s =>
      Args data 0x02c205f0 [asset.toU256, amount, onBehalfOf.toU256, numWord referral, deadline,
        numWord v, r, s]
  | .withdraw asset amount recipient =>
      Args data 0x69328dec [asset.toU256, amount, recipient.toU256]
  | .finalizeTransfer asset sender recipient scaledAmount scaledBalanceFromBefore =>
      Args data 0x12772993 [asset.toU256, sender.toU256, recipient.toU256, scaledAmount,
        scaledBalanceFromBefore]
  | .borrow asset amount mode referral onBehalfOf =>
      Args data 0xa415bcad [asset.toU256, amount, mode, numWord referral, onBehalfOf.toU256]
  | .repay asset amount mode onBehalfOf =>
      Args data 0x573ade81 [asset.toU256, amount, mode, onBehalfOf.toU256]
  | .repayWithPermit asset amount mode onBehalfOf deadline v r s =>
      Args data 0xee3e210b [asset.toU256, amount, mode, onBehalfOf.toU256, deadline, numWord v,
        r, s]
  | .repayWithATokens asset amount mode => Args data 0x2dad97d4 [asset.toU256, amount, mode]
  | .liquidationCall collateral debt borrower debtToCover receiveAToken =>
      Args data 0x00a718a9 [collateral.toU256, debt.toU256, borrower.toU256, debtToCover,
        boolWord receiveAToken]
  | .setUserUseReserveAsCollateral asset use =>
      Args data 0x5a3b74b9 [asset.toU256, boolWord use]
  | .setUserUseReserveAsCollateralOnBehalfOf asset use user =>
      Args data 0x972b35fa [asset.toU256, boolWord use, user.toU256]
  | .setUserEMode id => Args data 0x28530a47 [numWord id]
  | .setUserEModeOnBehalfOf id user => Args data 0x4ba06814 [numWord id, user.toU256]
  | .flashLoan receiver assets amounts modes onBehalfOf params referral => ∃ assetWords,
      FlashLoanArgs data receiver assetWords amounts modes onBehalfOf params referral ∧
      assets = assetWords.map toAddressMasked
  | .flashLoanSimple receiver asset amount params referral => ∃ atParams,
      Args data 0x42b0b77c [receiver.toU256, asset.toU256, amount, atParams, numWord referral] ∧
      BytesAt data 4 atParams params
  | .mintToTreasury assets => ∃ atAssets, Args data 0x9cd19996 [atAssets] ∧
      ArrayAt data 4 atAssets (assets.map Address.toU256)
  | .eliminateReserveDeficit asset amount => Args data 0xa1d2f3c4 [asset.toU256, amount]
  | .rescueTokens token recipient amount =>
      Args data 0xcea9d26f [token.toU256, recipient.toU256, amount]
  | .initReserve asset aToken variableDebtToken =>
      Args data 0x932f12c8 [asset.toU256, aToken.toU256, variableDebtToken.toU256]
  | .setConfiguration asset configuration => Args data 0xf51e435b [asset.toU256, configuration]
  | .updateFlashloanPremium premium => Args data 0x9c1d5f00 [numWord premium]
  | .configureEModeCategory id ltv threshold bonus isolated label => ∃ start atLabel,
      Args data 0x6302e0e4 [numWord id, start] ∧ start.toNat < 2 ^ 64 ∧
      4 + start.toNat + 160 ≤ data.size ∧
      (List.range 5).map (fun i => loadWord data (4 + start.toNat + 32 * i) 32) =
        [numWord ltv, numWord threshold, numWord bonus, boolWord isolated, atLabel] ∧
      BytesAt data (4 + start.toNat) atLabel label
  | .configureEModeCategoryCollateralBitmap id bitmap =>
      Args data 0x92380ecb [numWord id, numWord bitmap]
  | .configureEModeCategoryBorrowableBitmap id bitmap =>
      Args data 0xff72158a [numWord id, numWord bitmap]
  | .configureEModeCategoryLtvzeroBitmap id bitmap =>
      Args data 0x10870f75 [numWord id, numWord bitmap]
  | .configureEModeCategoryIsolated id isolated =>
      Args data 0xad57f436 [numWord id, boolWord isolated]
  | .syncIndexesState asset => Args data 0xab2b51f6 [asset.toU256]
  | .syncRatesState asset => Args data 0x98c7da4e [asset.toU256]
  | .setLiquidationGracePeriod asset expiry =>
      Args data 0xb1a99e26 [asset.toU256, numWord expiry]
  | .view function => Args data function.head.1 function.head.2

/-! ## Badly encoded calls -/

/-- The frame of the arguments is well formed: the selector is known, the heads are all there and of
the right types, and each array, `bytes` or struct that a head points to lies inside the calldata.

Three functions also check values inside an array or a struct. `Framed` leaves these open. -/
def Framed (data : ByteArray) : Prop :=
  (∃ call : PoolCall, call.Decodes data) ∨
  -- `multicall`: the offsets of the elements are any words.
  (∃ start offsets, Args data 0xac9650d8 [start] ∧ ArrayAt data 4 start offsets) ∨
  -- `mintToTreasury`: the assets are any words.
  (∃ start assets, Args data 0x9cd19996 [start] ∧ ArrayAt data 4 start assets) ∨
  -- `configureEModeCategory`: the five members of the struct are any words.
  ∃ (id : BitVec 8) (start : U256), Args data 0x6302e0e4 [numWord id, start] ∧
    start.toNat < 2 ^ 64 ∧ 4 + start.toNat + 160 ≤ data.size

/-- The calldata selects the function `selector`, and no arguments of it are encoded there.

The bound on the size only leaves out calldata that no transaction can carry. -/
def Undecodable (selector : Nat) (data : ByteArray) : Prop :=
  HasSelector data selector ∧ data.size < 2 ^ 48 ∧ ¬∃ call : PoolCall, call.Decodes data

/-- An offset inside an array or a struct is `2 ^ 255` or more: read as a signed number, it points
back. Only an element of `multicall` and the label of `configureEModeCategory` have such an offset.

The documents do not say if this is a bad encoding. So no statement says that such a call fails, or that it
does what `poolScript` says. A `multicall` of this kind can succeed. `multicall_undone_if_one_fails` and the
invariants hold for it all the same. -/
def PointsBack (data : ByteArray) : Prop :=
  (HasSelector data 0xac9650d8 ∧
    let start := 4 + (calldataWord data 0).toNat
    ∃ i, i < (loadWord data start 32).toNat ∧
      2 ^ 255 ≤ (loadWord data (start + 32 + 32 * i) 32).toNat) ∨
  (HasSelector data 0x6302e0e4 ∧
    2 ^ 255 ≤ (loadWord data (4 + (calldataWord data 1).toNat + 128) 32).toNat)

/-! ## Groups of functions, by selector -/

/-- `multicall` -/
def MULTICALL : Nat := 0xac9650d8

/-- `initialize` -/
def INITIALIZE : Nat := 0xc4d66de8

/-- The guarded functions: they revert while `G` is set, and hold `G` while they run. -/
def GUARDED : List Nat :=
  [0x617ba037, 0xe8eda9df, 0x02c205f0, 0x69328dec, 0x12772993, 0xa415bcad, 0x573ade81, 0xee3e210b,
    0x2dad97d4, 0x00a718a9, 0x5a3b74b9, 0x972b35fa, 0x28530a47, 0x4ba06814, 0x9cd19996, 0xa1d2f3c4,
    0x932f12c8, 0xf51e435b, 0x9c1d5f00, 0x6302e0e4, 0x92380ecb, 0xff72158a, 0x10870f75, 0xad57f436,
    0xab2b51f6, 0x98c7da4e, 0xb1a99e26]

/-- `flashLoan`, `flashLoanSimple` and `rescueTokens`: they revert while `G` is set, and do not set
it. -/
def CHECKED_ONLY : List Nat := [0xab9c4b5d, 0x42b0b77c, 0xcea9d26f]

/-- The functions that only the pool configurator may call (F-21 to F-23). -/
def CONFIGURATOR_ONLY : List Nat :=
  [0x932f12c8, 0xf51e435b, 0x9c1d5f00, 0x6302e0e4, 0x92380ecb, 0xff72158a, 0x10870f75, 0xad57f436,
    0xab2b51f6, 0x98c7da4e, 0xb1a99e26]

/-- The five functions that write an eMode category (F-22). -/
def CATEGORY_SETTERS : List Nat := [0x6302e0e4, 0x92380ecb, 0xff72158a, 0x10870f75, 0xad57f436]

/-- `supplyWithPermit` and `repayWithPermit`. -/
def PERMIT_FUNCTIONS : List Nat := [0x02c205f0, 0xee3e210b]

/-- The functions that never call out: `initialize`, the two functions for position managers, and all
views but `getReserveData` and `getUserAccountData`. -/
def QUIET : List Nat :=
  [0xc4d66de8, 0xb8caa7c5, 0xfea149a6, 0x0542975c, 0x074b2e43, 0x6a99c036, 0xf8119d51, 0x0148170e,
    0x1b8feb0e, 0x71459c15, 0x2be29fa7, 0x348fde0f, 0x911a3413, 0xd3350155, 0x870e7744, 0xc44b11f7,
    0x903a2c71, 0xb0771dba, 0xb286f467, 0x6c6f6ae1, 0x2083e183, 0xfd89dee5, 0x05f68acb, 0x5c9a8b18,
    0xcff027d9, 0x52751797, 0xc952485d, 0xd15e0053, 0x386497fd, 0x365090a0, 0x72218d04, 0xd1946dbc,
    0x4417a583, 0xeddf1b79, 0x6fb07f96, 0xf9c2bd87]

/-- The calldata has one of these selectors. -/
def SelectorIn (data : ByteArray) (selectors : List Nat) : Prop :=
  ∃ selector ∈ selectors, HasSelector data selector

end AaveV3EthereumVerify.Spec
