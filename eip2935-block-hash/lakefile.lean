import Lake
open Lake DSL

/-! Project-wide EVM bytecode verification of `eip2935-block-hash` using ethereum/EthLib. -/

package «Eip2935BlockHashVerify» where
  allowNonModules := true

require EthLib from git "https://github.com/ethereum/EthLib" @ "ec6013cbd2731ae76c3d67ebf932cb89c24d795d"

@[default_target]
lean_lib «Eip2935BlockHashVerify» where
  allowNonModules := true
