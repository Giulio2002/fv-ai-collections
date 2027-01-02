import AaveV3EthereumVerify.Proofs.Pool.Little

/-! # The same trees with little gas: part three (`AaveV3EthereumVerify.Proofs.Pool.Little.Three`) -/

namespace AaveV3EthereumVerify.Proofs.Pool

open AaveV3EthereumVerify.Proofs.Sym

theorem quick_three : quickAll (FUNCTIONS.drop 46) = true := by decide +kernel

end AaveV3EthereumVerify.Proofs.Pool
