import AaveV3EthereumVerify.Spec.AavePoolEthImpl

/-!
# Where the labels of the eMode categories are (`AaveV3EthereumVerify.Proofs.Pool.Slots.Test`)

The words of a long label start at the hash of its slot. For each of the 255 categories the kernel computes this
hash, and checks two facts: the words of a label do not run over the end of the storage, and the first words do not
come to the slot of the label itself.
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Base (U256)
open EthLib.Execution.Evm
open AaveV3EthereumVerify.Spec

/-- The two facts, for the slot `slot` of a label. -/
def farApart (slot : U256) : Bool :=
  let start := (keccak (wordBytes slot)).toNat
  Nat.ble (start + 2 ^ 60) (2 ^ 256) && Nat.ble (2 ^ 65) ((slot.toNat + 2 ^ 256 - start) % 2 ^ 256)

/-- The facts for eight categories, from number `i` on. -/
def farApart8 (i : Nat) : Bool := (List.range 8).all fun j => farApart (World.labelSlot (BitVec.ofNat 8 (i + j)))

end AaveV3EthereumVerify.Proofs.Pool
