-- Auto-generated from data/eip2935-block-hash.runtime.hex; DO NOT EDIT.
import EthLib.Execution.Proofs.Evm.Logic.NatCode

/-!
# Runtime bytecode words for `eip2935-block-hash`

Keccak-256: `0x6e49e66782037c0555897870e29fa5e552daf4719552131a0abce779daec0a5d` (83 bytes).
-/

namespace Eip2935BlockHashVerify.Code.Eip2935BlockHash

/-- The 83-byte runtime bytecode of `eip2935-block-hash` as 32-byte big-endian words. -/
def CODE_WORDS : List Nat :=
  [
    0x000000000000000000000000003373ffffffffffffffffffffffffffffffffff,
    0xfffffe14604657602036036042575f35600143038111604257611fff81430311,
    0x604257611fff9006545f5260205ff35b5f5ffd5b5f35611fff60014303065500
  ]

/-- The runtime bytecode as a single big-endian natural number. -/
def CODE_NAT : Nat := EthLib.Execution.Evm.Logic.NatCode.ofWords CODE_WORDS

/-- Exact length of the runtime bytecode in bytes. -/
def CODE_SIZE : Nat := 83

end Eip2935BlockHashVerify.Code.Eip2935BlockHash
