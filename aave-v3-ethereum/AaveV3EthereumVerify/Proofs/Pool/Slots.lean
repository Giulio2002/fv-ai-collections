import AaveV3EthereumVerify.Proofs.Pool.Slots.One
import AaveV3EthereumVerify.Proofs.Pool.Slots.Two
import AaveV3EthereumVerify.Proofs.Pool.Slots.Three
import AaveV3EthereumVerify.Proofs.Pool.Slots.Four

/-!
# The slots of the labels (`AaveV3EthereumVerify.Proofs.Pool.Slots`)
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Base (U256)
open EthLib.Execution.Evm
open AaveV3EthereumVerify.Spec

theorem far_part : ∀ b, b < 32 → farApart8 (8 * b) = true
  | 0, _ => far_0
  | 1, _ => far_8
  | 2, _ => far_16
  | 3, _ => far_24
  | 4, _ => far_32
  | 5, _ => far_40
  | 6, _ => far_48
  | 7, _ => far_56
  | 8, _ => far_64
  | 9, _ => far_72
  | 10, _ => far_80
  | 11, _ => far_88
  | 12, _ => far_96
  | 13, _ => far_104
  | 14, _ => far_112
  | 15, _ => far_120
  | 16, _ => far_128
  | 17, _ => far_136
  | 18, _ => far_144
  | 19, _ => far_152
  | 20, _ => far_160
  | 21, _ => far_168
  | 22, _ => far_176
  | 23, _ => far_184
  | 24, _ => far_192
  | 25, _ => far_200
  | 26, _ => far_208
  | 27, _ => far_216
  | 28, _ => far_224
  | 29, _ => far_232
  | 30, _ => far_240
  | 31, _ => far_248
  | b + 32, h => absurd h (by omega)

/-- The words of a label do not run over the end of the storage, and the first `2 ^ 65` of them do not come to the
slot of the label. -/
theorem far_apart (id : BitVec 8) :
    (keccak (wordBytes (World.labelSlot id))).toNat + 2 ^ 60 ≤ 2 ^ 256 ∧
      2 ^ 65 ≤ ((World.labelSlot id).toNat + 2 ^ 256 - (keccak (wordBytes (World.labelSlot id))).toNat) % 2 ^ 256 := by
  have h := List.all_eq_true.mp (far_part (id.toNat / 8) (by omega)) (id.toNat % 8)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [Nat.div_add_mod, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  unfold farApart at h
  rw [Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩

end AaveV3EthereumVerify.Proofs.Pool
