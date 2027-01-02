import AaveV3EthereumVerify.Proofs.Pool.Slots.Test

/-!
# The slots of labels, part 4 of 4 (`AaveV3EthereumVerify.Proofs.Pool.Slots.Four`)
-/

namespace AaveV3EthereumVerify.Proofs.Pool

set_option maxRecDepth 100000

theorem far_192 : farApart8 192 = true := by decide +kernel
theorem far_200 : farApart8 200 = true := by decide +kernel
theorem far_208 : farApart8 208 = true := by decide +kernel
theorem far_216 : farApart8 216 = true := by decide +kernel
theorem far_224 : farApart8 224 = true := by decide +kernel
theorem far_232 : farApart8 232 = true := by decide +kernel
theorem far_240 : farApart8 240 = true := by decide +kernel
theorem far_248 : farApart8 248 = true := by decide +kernel

end AaveV3EthereumVerify.Proofs.Pool
