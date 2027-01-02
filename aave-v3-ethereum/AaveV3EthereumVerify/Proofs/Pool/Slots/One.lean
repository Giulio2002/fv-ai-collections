import AaveV3EthereumVerify.Proofs.Pool.Slots.Test

/-!
# The slots of labels, part 1 of 4 (`AaveV3EthereumVerify.Proofs.Pool.Slots.One`)
-/

namespace AaveV3EthereumVerify.Proofs.Pool

set_option maxRecDepth 100000

theorem far_0 : farApart8 0 = true := by decide +kernel
theorem far_8 : farApart8 8 = true := by decide +kernel
theorem far_16 : farApart8 16 = true := by decide +kernel
theorem far_24 : farApart8 24 = true := by decide +kernel
theorem far_32 : farApart8 32 = true := by decide +kernel
theorem far_40 : farApart8 40 = true := by decide +kernel
theorem far_48 : farApart8 48 = true := by decide +kernel
theorem far_56 : farApart8 56 = true := by decide +kernel

end AaveV3EthereumVerify.Proofs.Pool
