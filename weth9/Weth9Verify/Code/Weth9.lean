import Weth9Verify.Code.Weth9.Bytes
import EthLib.Execution.Proofs.Evm.Logic.NatCode
import EthLib.Execution.Proofs.Evm.Logic.Template
import EthLib.Execution.Proofs.Evm.Logic.Steps

/-!
# Irreducible EVM runtime bytecode of `weth9`

Pinned to Keccak-256 `0xd0a06b12ac47863b5c7be4185c2deaad1c61557033f56c7d4ea74429cbb25e23` (3124 bytes).
-/

namespace Weth9Verify.Code.Weth9

open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.Logic.NatCode

def DEPLOYED_ADDRESS : EthLib.Base.Address := EthLib.Base.Address.ofNat 0xc02aaa39b223fe8d0a0e5c4f27ead9083c756cc2

/-- The byte at index `i` of the runtime bytecode, or `0` past its end. -/
abbrev codeByte (i : Nat) : UInt8 := natByte CODE_NAT CODE_SIZE i

/-- The pinned runtime bytecode of `weth9`. -/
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

end Weth9Verify.Code.Weth9
