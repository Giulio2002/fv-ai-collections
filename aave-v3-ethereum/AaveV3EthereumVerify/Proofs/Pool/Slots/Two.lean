import AaveV3EthereumVerify.Proofs.Pool.Slots.Test

/-!
# The slots of labels, part 2 of 4 (`AaveV3EthereumVerify.Proofs.Pool.Slots.Two`)
-/

namespace AaveV3EthereumVerify.Proofs.Pool

set_option maxRecDepth 100000

theorem far_64 : farApart8 64 = true := by decide +kernel
theorem far_72 : farApart8 72 = true := by decide +kernel
theorem far_80 : farApart8 80 = true := by decide +kernel
theorem far_88 : farApart8 88 = true := by decide +kernel
theorem far_96 : farApart8 96 = true := by decide +kernel
theorem far_104 : farApart8 104 = true := by decide +kernel
theorem far_112 : farApart8 112 = true := by decide +kernel
theorem far_120 : farApart8 120 = true := by decide +kernel

end AaveV3EthereumVerify.Proofs.Pool
