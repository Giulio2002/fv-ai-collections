import AaveV3EthereumVerify.Proofs.Sym.Blob
import EthLib.Cryptography.Proofs.Hash.Keccak.Basic

/-!
# Keccak hashes that the kernel computes (`AaveV3EthereumVerify.Proofs.Sym.Digest`)

`hashes c n h` runs Keccak-256 on the `n` bytes of the number `c`. The kernel of Lean can evaluate it, also for the
codes of the two contracts.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (U256 Hash32)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic.NatCode
open EthLib.Cryptography.Hash.Keccak
open AaveV3EthereumVerify.Spec

/-- The lane of 8 bytes at `i` of the code `c` of `n` bytes, with the first byte lowest. -/
def lane (c n i : Nat) : UInt64 :=
  (natByte c n i).toUInt64 |||
  (natByte c n (i + 1)).toUInt64 <<< 8 |||
  (natByte c n (i + 2)).toUInt64 <<< 16 |||
  (natByte c n (i + 3)).toUInt64 <<< 24 |||
  (natByte c n (i + 4)).toUInt64 <<< 32 |||
  (natByte c n (i + 5)).toUInt64 <<< 40 |||
  (natByte c n (i + 6)).toUInt64 <<< 48 |||
  (natByte c n (i + 7)).toUInt64 <<< 56

theorem laneAt_ofNat (c n i : Nat) : Internal.laneAt (ofNat c n) i = lane c n i := by
  simp only [Internal.laneAt, lane, byteAtOrZero_ofNat]

/-- The hash that is this number. -/
def digest (h : Nat) : Hash32 := EthLib.Base.U256.toBeBytes (BitVec.ofNat 256 h)

/-- The bytes `c` have the hash `h`. -/
def hashes (c n h : Nat) : Bool :=
  Internal.squeeze256 (Id.run (Internal.spongeAbsorb (fun S => pure (keccakF S)) RATE_256 0x01 n (lane c n))) ==
    digest h

theorem keccak_of_hashes {c n h : Nat} (ok : hashes c n h = true) : keccak256 (ofNat c n) = digest h := by
  rw [keccak256_eq_squeeze256, size_ofNat, funext (laneAt_ofNat c n)]
  have same : ∀ a b : Hash32, (a == b) = true → a = b := fun a b h => eq_of_beq h
  exact same _ _ ok

theorem digest_word (h : Nat) : EthLib.Base.U256.fromBeBytes (digest h) = BitVec.ofNat 256 h :=
  EthLib.Base.U256.fromBeBytes_toBeBytes _

theorem digest_ne {a b : Nat} (h : a % P ≠ b % P) : digest a ≠ digest b := fun same => h <| by
  have := congrArg (fun x => (EthLib.Base.U256.fromBeBytes x).toNat) same
  simpa only [digest_word, BitVec.toNat_ofNat] using this

theorem empty_hash : EthLib.Execution.State.EMPTY_CODE_HASH =
    digest 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470 := by
  have : keccak256 (ofNat 0 0) = _ := keccak_of_hashes (c := 0) (n := 0)
    (h := 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470) (by decide +kernel)
  rw [← this]
  unfold EthLib.Execution.State.EMPTY_CODE_HASH
  exact congrArg _ Blob.bytes_empty.symm

/-- The hash of two words. -/
theorem keccak_pair {a b h : Nat} (ok : hashes ((Blob.word a).append (Blob.word b)).n 64 h = true) :
    keccak (wordBytes (BitVec.ofNat 256 a) ++ wordBytes (BitVec.ofNat 256 b)) = BitVec.ofNat 256 h := by
  rw [← Blob.bytes_word, ← Blob.bytes_word, ← Blob.bytes_append, ← digest_word, ← keccak_of_hashes ok]
  rfl

end AaveV3EthereumVerify.Proofs.Sym
