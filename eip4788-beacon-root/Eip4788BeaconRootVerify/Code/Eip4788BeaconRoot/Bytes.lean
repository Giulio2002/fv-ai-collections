-- Auto-generated from data/eip4788-beacon-root.runtime.hex; DO NOT EDIT.
import EthLib.Execution.Proofs.Evm.Logic.NatCode

/-!
# Runtime bytecode words for `eip4788-beacon-root`

Keccak-256: `0xf57acd40259872606d76197ef052f3d35588dadf919ee1f0e3cb9b62d3f4b02c` (97 bytes).
-/

namespace Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot

/-- The 97-byte runtime bytecode of `eip4788-beacon-root` as 32-byte big-endian words. -/
def CODE_WORDS : List Nat :=
  [
    0x0000000000000000000000000000000000000000000000000000000000000033,
    0x73fffffffffffffffffffffffffffffffffffffffe14604d5760203614602457,
    0x5f5ffd5b5f35801560495762001fff810690815414603c575f5ffd5b62001fff,
    0x01545f5260205ff35b5f5ffd5b62001fff42064281555f359062001fff015500
  ]

/-- The runtime bytecode as a single big-endian natural number. -/
def CODE_NAT : Nat := EthLib.Execution.Evm.Logic.NatCode.ofWords CODE_WORDS

/-- Exact length of the runtime bytecode in bytes. -/
def CODE_SIZE : Nat := 97

end Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot
