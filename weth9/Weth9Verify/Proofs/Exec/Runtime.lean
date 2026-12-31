import Weth9Verify.Spec.System

/-!
# The pinned code is the documented one (`Weth9Verify.Proofs.Exec.Runtime`)

The kernel computes the Keccak-256 hash of the 3,124 bytes. It reads each lane from the one number
that stands for the code, because a walk through a `ByteArray` would take too much memory.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (U256)
open EthLib.Cryptography.Hash.Keccak
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open Weth9Verify.Code.Weth9
open Weth9Verify.Spec.System

/-- The lane at byte `i` of the code `n`. -/
def laneN (n size i : Nat) : UInt64 :=
  let b := NatCode.natByte n size
  (b i).toUInt64 ||| (b (i + 1)).toUInt64 <<< 8 ||| (b (i + 2)).toUInt64 <<< 16 |||
  (b (i + 3)).toUInt64 <<< 24 ||| (b (i + 4)).toUInt64 <<< 32 ||| (b (i + 5)).toUInt64 <<< 40 |||
  (b (i + 6)).toUInt64 <<< 48 ||| (b (i + 7)).toUInt64 <<< 56

theorem laneAt_ofNat (n size : Nat) :
    Internal.laneAt (NatCode.ofNat n size) = laneN n size := by
  funext i
  simp only [Internal.laneAt, laneN, NatCode.byteAtOrZero_ofNat]

/-- The hash of the code `n`, as four lanes. -/
def fastHash (n size : Nat) : Lanes4 :=
  Id.run (Internal.keccak256Read (fun S => pure (keccakF S)) size (laneN n size))

theorem keccak_ofNat (n size : Nat) :
    EthLib.Cryptography.Hash.Keccak.keccak256 (NatCode.ofNat n size) =
      (fastHash n size).bytes := by
  simp only [EthLib.Cryptography.Hash.Keccak.keccak256, keccak256With, keccak256ToLanesWith,
    laneAt_ofNat, NatCode.size_ofNat, fastHash]
  rfl

theorem fastHash_CODE :
    U256.fromBeBytes (fastHash CODE_NAT CODE_SIZE).bytes = RUNTIME_HASH := by
  decide +kernel

/-- **I-1**, the pinned code is the enrolled runtime code. -/
theorem i1_documented_runtime_holds : i1_documented_runtime := by
  refine ⟨size_CODE.trans rfl, ?_⟩
  show U256.fromBeBytes (EthLib.Cryptography.Hash.Keccak.keccak256 CODE) = _
  rw [CODE_eq, keccak_ofNat]
  exact fastHash_CODE

end Weth9Verify.Proofs.Exec
