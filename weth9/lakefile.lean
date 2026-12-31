import Lake
open Lake DSL

/-! Project-wide EVM bytecode verification of `weth9` using ethereum/EthLib. -/

package «Weth9Verify» where
  allowNonModules := true

require EthLib from git "https://github.com/ethereum/EthLib" @ "ec6013cbd2731ae76c3d67ebf932cb89c24d795d"

@[default_target]
lean_lib «Weth9Verify» where
  allowNonModules := true
