import AaveV3EthereumVerify.Code.AavePoolEthImpl
import AaveV3EthereumVerify.Spec.AavePoolEthImpl

/-!
# Bytecode Proofs for `aave_pool_eth_impl` (`AaveV3EthereumVerify.Proofs.AavePoolEthImpl`)

Write per-contract EthLib `Spec`/`SpecG`/`SpecOn` bytecode proofs and concrete
counterexample refutations here. Keep all specification definitions in
`AaveV3EthereumVerify/Spec/AavePoolEthImpl.lean`.
-/

namespace AaveV3EthereumVerify.Proofs.AavePoolEthImpl

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open AaveV3EthereumVerify.Code.AavePoolEthImpl
open AaveV3EthereumVerify.Spec.AavePoolEthImpl

/-! ## Local EthLib stepping tactics bound to this contract's `CODE` -/

local syntax "code_fact" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| code_fact) =>
    `(tactic| evm_code [getElem_CODE, pushData_CODE, validJumpDestinations_CODE, size_CODE])
  | `(tactic| code_fact [$ls,*]) =>
    `(tactic| evm_code [getElem_CODE, pushData_CODE, validJumpDestinations_CODE, size_CODE, $ls,*])

local macro "code_dest" : tactic => `(tactic| evm_dest [validJumpDestinations_CODE])
local macro "code_step" : tactic =>
  `(tactic| evm_step [getElem_CODE, pushData_CODE, validJumpDestinations_CODE, size_CODE])
local macro "code_stepG" : tactic =>
  `(tactic| evm_stepG [getElem_CODE, pushData_CODE, validJumpDestinations_CODE, size_CODE])
local macro "code_stepK" : tactic =>
  `(tactic| evm_stepK [getElem_CODE, pushData_CODE, validJumpDestinations_CODE, size_CODE])

theorem pinned_code_size : AaveV3EthereumVerify.Code.AavePoolEthImpl.CODE.size = AaveV3EthereumVerify.Code.AavePoolEthImpl.CODE_SIZE :=
  size_CODE

end AaveV3EthereumVerify.Proofs.AavePoolEthImpl
