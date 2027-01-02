import Lake
open Lake DSL

/-! Project-wide EVM bytecode verification of `aave-v3-ethereum` using ethereum/EthLib. -/

package «AaveV3EthereumVerify» where
  allowNonModules := true

require EthLib from git "https://github.com/ethereum/EthLib" @ "ec6013cbd2731ae76c3d67ebf932cb89c24d795d"

@[default_target]
lean_lib «AaveV3EthereumVerify» where
  allowNonModules := true
