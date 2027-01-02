import AaveV3EthereumVerify.Proofs.Pool.Trees.Users
import AaveV3EthereumVerify.Proofs.Pool.Trees.Settings
import AaveV3EthereumVerify.Proofs.Pool.Trees.FlashLoans
import AaveV3EthereumVerify.Proofs.Pool.Trees.Configurator
import AaveV3EthereumVerify.Proofs.Pool.Trees.Views
import AaveV3EthereumVerify.Proofs.Pool.Trees.Getters

/-!
# All functions of the implementation (`AaveV3EthereumVerify.Proofs.Pool.Functions`)
-/

namespace AaveV3EthereumVerify.Proofs.Pool

/-- The 69 functions. -/
def FUNCTIONS : List Fn :=
  [supplyFn, depositFn, supplyWithPermitFn, withdrawFn, borrowFn, repayFn, repayWithPermitFn,
    repayWithATokensFn, liquidationCallFn, finalizeTransferFn, setUserUseReserveAsCollateralFn,
    setUserUseReserveAsCollateralOnBehalfOfFn, setUserEModeFn, setUserEModeOnBehalfOfFn,
    approvePositionManagerFn, renouncePositionManagerRoleFn, multicallFn, mintToTreasuryFn, initializeFn,
    rescueTokensFn, eliminateReserveDeficitFn, flashLoanFn, flashLoanSimpleFn, initReserveFn,
    setConfigurationFn, updateFlashloanPremiumFn, configureEModeCategoryFn,
    configureEModeCategoryCollateralBitmapFn, configureEModeCategoryBorrowableBitmapFn,
    configureEModeCategoryLtvzeroBitmapFn, configureEModeCategoryIsolatedFn, syncIndexesStateFn,
    syncRatesStateFn, setLiquidationGracePeriodFn, getReserveDataFn, getUserAccountDataFn,
    getReserveNormalizedVariableDebtFn, getReserveNormalizedIncomeFn, getEModeCategoryLabelFn,
    getEModeCategoryDataFn, getReservesListFn, getEModeCategoryCollateralConfigFn, getLiquidationGracePeriodFn,
    getReserveAddressByIdFn, isApprovedPositionManagerFn, getVirtualUnderlyingBalanceFn, poolRevisionFn,
    addressesProviderFn, getIsEModeCategoryIsolatedFn, flashloanPremiumTotalFn, reserveInterestRateStrategyFn,
    getBorrowLogicFn, getFlashLoanLogicFn, getReserveVariableDebtTokenFn, getUserConfigurationFn,
    flashloanPremiumToProtocolFn, umbrellaFn, getReservesCountFn, getSupplyLogicFn,
    getEModeCategoryBorrowableBitmapFn, getLiquidationLogicFn, getEModeCategoryCollateralBitmapFn,
    getConfigurationFn, getReserveDeficitFn, getReserveATokenFn, getPoolLogicFn, getUserEModeFn,
    maxNumberReservesFn, getEModeCategoryLtvzeroBitmapFn]

/-- The executor finds these trees. -/
theorem functions_are : ∀ f ∈ FUNCTIONS, f.Is := by
  simp only [FUNCTIONS, List.forall_mem_cons]
  exact ⟨supply_is, deposit_is, supplyWithPermit_is, withdraw_is, borrow_is, repay_is, repayWithPermit_is,
    repayWithATokens_is, liquidationCall_is, finalizeTransfer_is, setUserUseReserveAsCollateral_is,
    setUserUseReserveAsCollateralOnBehalfOf_is, setUserEMode_is, setUserEModeOnBehalfOf_is,
    approvePositionManager_is, renouncePositionManagerRole_is, multicall_is, mintToTreasury_is, initialize_is,
    rescueTokens_is, eliminateReserveDeficit_is, flashLoan_is, flashLoanSimple_is, initReserve_is,
    setConfiguration_is, updateFlashloanPremium_is, configureEModeCategory_is,
    configureEModeCategoryCollateralBitmap_is, configureEModeCategoryBorrowableBitmap_is,
    configureEModeCategoryLtvzeroBitmap_is, configureEModeCategoryIsolated_is, syncIndexesState_is,
    syncRatesState_is, setLiquidationGracePeriod_is, getReserveData_is, getUserAccountData_is,
    getReserveNormalizedVariableDebt_is, getReserveNormalizedIncome_is, getEModeCategoryLabel_is,
    getEModeCategoryData_is, getReservesList_is, getEModeCategoryCollateralConfig_is,
    getLiquidationGracePeriod_is, getReserveAddressById_is, isApprovedPositionManager_is,
    getVirtualUnderlyingBalance_is, poolRevision_is, addressesProvider_is, getIsEModeCategoryIsolated_is,
    flashloanPremiumTotal_is, reserveInterestRateStrategy_is, getBorrowLogic_is, getFlashLoanLogic_is,
    getReserveVariableDebtToken_is, getUserConfiguration_is, flashloanPremiumToProtocol_is, umbrella_is,
    getReservesCount_is, getSupplyLogic_is, getEModeCategoryBorrowableBitmap_is, getLiquidationLogic_is,
    getEModeCategoryCollateralBitmap_is, getConfiguration_is, getReserveDeficit_is, getReserveAToken_is,
    getPoolLogic_is, getUserEMode_is, maxNumberReserves_is, getEModeCategoryLtvzeroBitmap_is, fun _ h => nomatch h⟩

end AaveV3EthereumVerify.Proofs.Pool
