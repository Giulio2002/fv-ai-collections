import AaveV3EthereumVerify.Proofs.Pool.Setup

/-!
# All that the code does: the getters (`AaveV3EthereumVerify.Proofs.Pool.Trees.Getters`)

Written by `tools/write_trees.py` from what the executor finds. Each theorem `*_is` lets the kernel run the executor
on the bytecode and compare.
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Execution.Evm.Logic
open AaveV3EthereumVerify.Proofs.Sym

/-- `POOL_REVISION()` -/
def poolRevisionTree : Tree :=
  .stop [.word (.lit 0xc)]

def poolRevisionFn : Fn where
  selector := 0x0148170e
  tree := poolRevisionTree

set_option maxRecDepth 100000 in
theorem poolRevision_is : poolRevisionFn.Is := Fn.is_of_test (by decide +kernel)

/-- `ADDRESSES_PROVIDER()` -/
def addressesProviderTree : Tree :=
  .stop [.word (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e)]

def addressesProviderFn : Fn where
  selector := 0x0542975c
  tree := addressesProviderTree

set_option maxRecDepth 100000 in
theorem addressesProvider_is : addressesProviderFn.Is := Fn.is_of_test (by decide +kernel)

/-- `getIsEModeCategoryIsolated(uint8)` -/
def getIsEModeCategoryIsolatedTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) 0xff) <|
  .read (.sload (.hash2 (low 0xff (cd 4)) (.lit 0x37))) 0 <|
  .stop [.word (flag (low' (.bin .div (.var 0) (.lit 0x100000000000000000000000000000000000000000000)) 0xff))]

def getIsEModeCategoryIsolatedFn : Fn where
  selector := 0x05f68acb
  tree := getIsEModeCategoryIsolatedTree

set_option maxRecDepth 100000 in
theorem getIsEModeCategoryIsolated_is : getIsEModeCategoryIsolatedFn.Is := Fn.is_of_test (by decide +kernel)

/-- `FLASHLOAN_PREMIUM_TOTAL()` -/
def flashloanPremiumTotalTree : Tree :=
  .read (.sload (.lit 0x3a)) 0 <|
  .stop [.word (low' (low 0xffffffffffffffffffffffffffffffff (.var 0)) 0xffffffffffffffffffffffffffffffff)]

def flashloanPremiumTotalFn : Fn where
  selector := 0x074b2e43
  tree := flashloanPremiumTotalTree

set_option maxRecDepth 100000 in
theorem flashloanPremiumTotal_is : flashloanPremiumTotalFn.Is := Fn.is_of_test (by decide +kernel)

/-- `RESERVE_INTEREST_RATE_STRATEGY()` -/
def reserveInterestRateStrategyTree : Tree :=
  .stop [.word (.lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb)]

def reserveInterestRateStrategyFn : Fn where
  selector := 0x1b8feb0e
  tree := reserveInterestRateStrategyTree

set_option maxRecDepth 100000 in
theorem reserveInterestRateStrategy_is : reserveInterestRateStrategyFn.Is := Fn.is_of_test (by decide +kernel)

/-- `getBorrowLogic()` -/
def getBorrowLogicTree : Tree :=
  .stop [.word (.lit 0x52da0ce88202d1542543598d1e1e27f0d344726a)]

def getBorrowLogicFn : Fn where
  selector := 0x2be29fa7
  tree := getBorrowLogicTree

set_option maxRecDepth 100000 in
theorem getBorrowLogic_is : getBorrowLogicFn.Is := Fn.is_of_test (by decide +kernel)

/-- `getFlashLoanLogic()` -/
def getFlashLoanLogicTree : Tree :=
  .stop [.word (.lit 0xc27a4d7ac0623b129919786d88714ef16132beae)]

def getFlashLoanLogicFn : Fn where
  selector := 0x348fde0f
  tree := getFlashLoanLogicTree

set_option maxRecDepth 100000 in
theorem getFlashLoanLogic_is : getFlashLoanLogicFn.Is := Fn.is_of_test (by decide +kernel)

/-- `getReserveVariableDebtToken(address)` -/
def getReserveVariableDebtTokenTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) B160) <|
  .read (.sload (plus 6 (.hash2 (low B160 (cd 4)) (.lit 0x34)))) 0 <|
  .stop [.word (low' (low' (.var 0) B160) B160)]

def getReserveVariableDebtTokenFn : Fn where
  selector := 0x365090a0
  tree := getReserveVariableDebtTokenTree

set_option maxRecDepth 100000 in
theorem getReserveVariableDebtToken_is : getReserveVariableDebtTokenFn.Is := Fn.is_of_test (by decide +kernel)

/-- `getUserConfiguration(address)` -/
def getUserConfigurationTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) B160) <|
  .read (.sload (.hash2 (low B160 (cd 4)) (.lit 0x35))) 0 <|
  .stop [.word (.var 0)]

def getUserConfigurationFn : Fn where
  selector := 0x4417a583
  tree := getUserConfigurationTree

set_option maxRecDepth 100000 in
theorem getUserConfiguration_is : getUserConfigurationFn.Is := Fn.is_of_test (by decide +kernel)

/-- `FLASHLOAN_PREMIUM_TO_PROTOCOL()` -/
def flashloanPremiumToProtocolTree : Tree :=
  .stop [.word (.lit 0x2710)]

def flashloanPremiumToProtocolFn : Fn where
  selector := 0x6a99c036
  tree := flashloanPremiumToProtocolTree

set_option maxRecDepth 100000 in
theorem flashloanPremiumToProtocol_is : flashloanPremiumToProtocolFn.Is := Fn.is_of_test (by decide +kernel)

/-- `UMBRELLA()` -/
def umbrellaTree : Tree :=
  .stop [.word (.lit 0x554d4252454c4c41000000000000000000000000000000000000000000000000)]

def umbrellaFn : Fn where
  selector := 0x71459c15
  tree := umbrellaTree

set_option maxRecDepth 100000 in
theorem umbrella_is : umbrellaFn.Is := Fn.is_of_test (by decide +kernel)

/-- `getReservesCount()` -/
def getReservesCountTree : Tree :=
  .read (.sload (.lit 0x3b)) 0 <|
  .stop [.word (low 0xffff (.bin .div (.var 0) (.lit 0x10000000000000000)))]

def getReservesCountFn : Fn where
  selector := 0x72218d04
  tree := getReservesCountTree

set_option maxRecDepth 100000 in
theorem getReservesCount_is : getReservesCountFn.Is := Fn.is_of_test (by decide +kernel)

/-- `getSupplyLogic()` -/
def getSupplyLogicTree : Tree :=
  .stop [.word (.lit 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564)]

def getSupplyLogicFn : Fn where
  selector := 0x870e7744
  tree := getSupplyLogicTree

set_option maxRecDepth 100000 in
theorem getSupplyLogic_is : getSupplyLogicFn.Is := Fn.is_of_test (by decide +kernel)

/-- `getEModeCategoryBorrowableBitmap(uint8)` -/
def getEModeCategoryBorrowableBitmapTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) 0xff) <|
  .read (.sload (plus 2 (.hash2 (low 0xff (cd 4)) (.lit 0x37)))) 0 <|
  .stop [.word (low' (low 0xffffffffffffffffffffffffffffffff (.var 0)) 0xffffffffffffffffffffffffffffffff)]

def getEModeCategoryBorrowableBitmapFn : Fn where
  selector := 0x903a2c71
  tree := getEModeCategoryBorrowableBitmapTree

set_option maxRecDepth 100000 in
theorem getEModeCategoryBorrowableBitmap_is : getEModeCategoryBorrowableBitmapFn.Is :=
  Fn.is_of_test (by decide +kernel)

/-- `getLiquidationLogic()` -/
def getLiquidationLogicTree : Tree :=
  .stop [.word (.lit 0x96d5686812e33ab509eccdb38c89d15607b2a413)]

def getLiquidationLogicFn : Fn where
  selector := 0x911a3413
  tree := getLiquidationLogicTree

set_option maxRecDepth 100000 in
theorem getLiquidationLogic_is : getLiquidationLogicFn.Is := Fn.is_of_test (by decide +kernel)

/-- `getEModeCategoryCollateralBitmap(uint8)` -/
def getEModeCategoryCollateralBitmapTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) 0xff) <|
  .read (.sload (.hash2 (low 0xff (cd 4)) (.lit 0x37))) 0 <|
  .stop [.word (low' (low 0xffffffffffffffffffffffffffffffff (.bin .div (.var 0) (.lit 0x1000000000000)))
      0xffffffffffffffffffffffffffffffff)]

def getEModeCategoryCollateralBitmapFn : Fn where
  selector := 0xb0771dba
  tree := getEModeCategoryCollateralBitmapTree

set_option maxRecDepth 100000 in
theorem getEModeCategoryCollateralBitmap_is : getEModeCategoryCollateralBitmapFn.Is :=
  Fn.is_of_test (by decide +kernel)

/-- `getConfiguration(address)` -/
def getConfigurationTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) B160) <|
  .read (.sload (.hash2 (low B160 (cd 4)) (.lit 0x34))) 0 <|
  .stop [.word (.var 0)]

def getConfigurationFn : Fn where
  selector := 0xc44b11f7
  tree := getConfigurationTree

set_option maxRecDepth 100000 in
theorem getConfiguration_is : getConfigurationFn.Is := Fn.is_of_test (by decide +kernel)

/-- `getReserveDeficit(address)` -/
def getReserveDeficitTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) B160) <|
  .read (.sload (plus 3 (.hash2 (low B160 (cd 4)) (.lit 0x34)))) 0 <|
  .stop [.word (low 0xffffffffffffffffffffffffffffffff (.var 0))]

def getReserveDeficitFn : Fn where
  selector := 0xc952485d
  tree := getReserveDeficitTree

set_option maxRecDepth 100000 in
theorem getReserveDeficit_is : getReserveDeficitFn.Is := Fn.is_of_test (by decide +kernel)

/-- `getReserveAToken(address)` -/
def getReserveATokenTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) B160) <|
  .read (.sload (plus 4 (.hash2 (low B160 (cd 4)) (.lit 0x34)))) 0 <|
  .stop [.word (low' (low' (.var 0) B160) B160)]

def getReserveATokenFn : Fn where
  selector := 0xcff027d9
  tree := getReserveATokenTree

set_option maxRecDepth 100000 in
theorem getReserveAToken_is : getReserveATokenFn.Is := Fn.is_of_test (by decide +kernel)

/-- `getPoolLogic()` -/
def getPoolLogicTree : Tree :=
  .stop [.word (.lit 0xd70593841c57cbaa04957cc3eace95708e48853b)]

def getPoolLogicFn : Fn where
  selector := 0xd3350155
  tree := getPoolLogicTree

set_option maxRecDepth 100000 in
theorem getPoolLogic_is : getPoolLogicFn.Is := Fn.is_of_test (by decide +kernel)

/-- `getUserEMode(address)` -/
def getUserEModeTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) B160) <|
  .read (.sload (.hash2 (low B160 (cd 4)) (.lit 0x38))) 0 <|
  .stop [.word (low 0xff (.var 0))]

def getUserEModeFn : Fn where
  selector := 0xeddf1b79
  tree := getUserEModeTree

set_option maxRecDepth 100000 in
theorem getUserEMode_is : getUserEModeFn.Is := Fn.is_of_test (by decide +kernel)

/-- `MAX_NUMBER_RESERVES()` -/
def maxNumberReservesTree : Tree :=
  .stop [.word (.lit 0x80)]

def maxNumberReservesFn : Fn where
  selector := 0xf8119d51
  tree := maxNumberReservesTree

set_option maxRecDepth 100000 in
theorem maxNumberReserves_is : maxNumberReservesFn.Is := Fn.is_of_test (by decide +kernel)

/-- `getEModeCategoryLtvzeroBitmap(uint8)` -/
def getEModeCategoryLtvzeroBitmapTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) 0xff) <|
  .read (.sload (plus 2 (.hash2 (low 0xff (cd 4)) (.lit 0x37)))) 0 <|
  .stop [.word (low' (low 0xffffffffffffffffffffffffffffffff (.bin .div (.var 0) (.lit
      0x100000000000000000000000000000000))) 0xffffffffffffffffffffffffffffffff)]

def getEModeCategoryLtvzeroBitmapFn : Fn where
  selector := 0xfd89dee5
  tree := getEModeCategoryLtvzeroBitmapTree

set_option maxRecDepth 100000 in
theorem getEModeCategoryLtvzeroBitmap_is : getEModeCategoryLtvzeroBitmapFn.Is := Fn.is_of_test (by decide +kernel)

end AaveV3EthereumVerify.Proofs.Pool
