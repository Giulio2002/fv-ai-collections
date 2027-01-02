import AaveV3EthereumVerify.Proofs.Pool.Little

/-! # The same trees with little gas: part two (`AaveV3EthereumVerify.Proofs.Pool.Little.Two`) -/

namespace AaveV3EthereumVerify.Proofs.Pool

open AaveV3EthereumVerify.Proofs.Sym

theorem quick_two : quickAll ((FUNCTIONS.drop 23).take 23) = true := by decide +kernel

end AaveV3EthereumVerify.Proofs.Pool
