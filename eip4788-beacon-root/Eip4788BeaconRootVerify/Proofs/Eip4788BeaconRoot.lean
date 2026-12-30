import Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot
import Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot

/-!
# Bytecode Proofs for `eip4788-beacon-root` (`Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot`)

Write per-contract EthLib `Spec`/`SpecG`/`SpecOn` bytecode proofs and concrete
counterexample refutations here. Keep all specification definitions in
`Eip4788BeaconRootVerify/Spec/Eip4788BeaconRoot.lean`.
-/

namespace Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot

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

theorem pinned_code_size : CODE.size = CODE_SIZE :=
  size_CODE

end Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot
