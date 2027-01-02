import AaveV3EthereumVerify.Proofs.Pool.EnoughLoans

/-!
# The liveness of `flashLoan` (`AaveV3EthereumVerify.Proofs.Corrected.FlashLoan`)

The code gets to its end if all callees together leave enough gas. `Pool/EnoughLoans.lean` proves this. That the assets
may be any words is part of `PoolCall.Decodes`.
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open AaveV3EthereumVerify.Spec

theorem f15_flash_loan_complete : AavePoolEthImpl.f15_flash_loan_complete := flash_loan_completes

end AaveV3EthereumVerify.Proofs.Pool
