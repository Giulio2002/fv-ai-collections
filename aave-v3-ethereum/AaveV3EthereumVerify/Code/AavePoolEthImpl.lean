import AaveV3EthereumVerify.Code.AavePoolEthImpl.Bytes
import EthLib.Execution.Proofs.Evm.Logic.NatCode
import EthLib.Execution.Proofs.Evm.Logic.Template
import EthLib.Execution.Proofs.Evm.Logic.Steps

/-!
# Irreducible EVM runtime bytecode of `aave_pool_eth_impl`

Pinned to Keccak-256 `0xe334f592d8ff872871487568216f48dfbe98822bbf8c9c2ec55242db3a07028e` (21814 bytes).
-/

namespace AaveV3EthereumVerify.Code.AavePoolEthImpl

open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.Logic.NatCode

def DEPLOYED_ADDRESS : EthLib.Base.Address := EthLib.Base.Address.ofNat 0x4295fe69b3e978eb511e4558b4407ad871612fcb

/-- The byte at index `i` of the runtime bytecode, or `0` past its end. -/
abbrev codeByte (i : Nat) : UInt8 := natByte CODE_NAT CODE_SIZE i

/-- The pinned runtime bytecode of `aave_pool_eth_impl`. -/
@[irreducible] def CODE : ByteArray := ofNat CODE_NAT CODE_SIZE

theorem CODE_eq : CODE = ofNat CODE_NAT CODE_SIZE := by
  unfold CODE; rfl

theorem size_CODE : CODE.size = CODE_SIZE := by
  rw [CODE_eq, size_ofNat]

theorem getElem_CODE (i : Nat) (h : i < CODE.size) : CODE[i] = codeByte i := by
  revert h
  rw [CODE_eq]
  exact getElem_ofNat _ _ i

theorem byteAtOrZero_CODE (i : Nat) : EthLib.Base.byteAtOrZero CODE i = codeByte i := by
  rw [CODE_eq, byteAtOrZero_ofNat]

theorem pushData_CODE (pc k : Nat) :
    pushData CODE pc k = pushData (ofNat CODE_NAT CODE_SIZE) pc k := by
  rw [CODE_eq]

theorem validJumpDestinations_CODE :
    validJumpDestinations CODE = validJumpDestinations (ofNat CODE_NAT CODE_SIZE) := by
  rw [CODE_eq]

theorem isValidJumpDest_CODE (d : Nat) :
    isValidJumpDest (validJumpDestinations CODE) d = true ↔ d ∈ jumpDests CODE_NAT CODE_SIZE := by
  rw [CODE_eq]
  exact isValidJumpDest_ofNat_iff

theorem holds_CODE {o : Nat} {bytes : ByteArray} (h : holdsNat CODE_NAT CODE_SIZE o bytes = true) :
    Holds CODE o bytes := by
  rw [CODE_eq]
  exact holds_ofNat h

end AaveV3EthereumVerify.Code.AavePoolEthImpl
