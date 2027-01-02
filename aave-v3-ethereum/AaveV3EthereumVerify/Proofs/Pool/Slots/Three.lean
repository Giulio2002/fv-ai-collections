import AaveV3EthereumVerify.Proofs.Pool.Slots.Test

/-!
# The slots of labels, part 3 of 4 (`AaveV3EthereumVerify.Proofs.Pool.Slots.Three`)
-/

namespace AaveV3EthereumVerify.Proofs.Pool

set_option maxRecDepth 100000

theorem far_128 : farApart8 128 = true := by decide +kernel
theorem far_136 : farApart8 136 = true := by decide +kernel
theorem far_144 : farApart8 144 = true := by decide +kernel
theorem far_152 : farApart8 152 = true := by decide +kernel
theorem far_160 : farApart8 160 = true := by decide +kernel
theorem far_168 : farApart8 168 = true := by decide +kernel
theorem far_176 : farApart8 176 = true := by decide +kernel
theorem far_184 : farApart8 184 = true := by decide +kernel

end AaveV3EthereumVerify.Proofs.Pool
