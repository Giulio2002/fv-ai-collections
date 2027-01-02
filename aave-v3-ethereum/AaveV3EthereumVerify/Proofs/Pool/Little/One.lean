import AaveV3EthereumVerify.Proofs.Pool.Little

/-! # The same trees with little gas: part one (`AaveV3EthereumVerify.Proofs.Pool.Little.One`) -/

namespace AaveV3EthereumVerify.Proofs.Pool

open AaveV3EthereumVerify.Proofs.Sym

theorem quick_one : quickAll (FUNCTIONS.take 23) = true := by decide +kernel

end AaveV3EthereumVerify.Proofs.Pool
