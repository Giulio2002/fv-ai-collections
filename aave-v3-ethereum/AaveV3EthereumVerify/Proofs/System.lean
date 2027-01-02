import AaveV3EthereumVerify.Spec.System
import AaveV3EthereumVerify.Proofs.Dispatch
import AaveV3EthereumVerify.Proofs.AavePoolEth
import AaveV3EthereumVerify.Proofs.AavePoolEthImpl
import AaveV3EthereumVerify.Proofs.Proxy.All
import AaveV3EthereumVerify.Proofs.Pool.All
import AaveV3EthereumVerify.Proofs.Both.All
import AaveV3EthereumVerify.Proofs.Corrected.FlashLoan
import AaveV3EthereumVerify.Proofs.Corrected.Multicall
import AaveV3EthereumVerify.Proofs.Corrected.Operations
import AaveV3EthereumVerify.Proofs.Corrected.Permit
import AaveV3EthereumVerify.Proofs.Corrected.PoolCall
import AaveV3EthereumVerify.Proofs.Corrected.Undone
import AaveV3EthereumVerify.Proofs.Both.HeavyLibraries
import AaveV3EthereumVerify.Proofs.Both.EnoughGas
import AaveV3EthereumVerify.Proofs.Both.UncleanAsset
import AaveV3EthereumVerify.Proofs.Both.PremisesHold

/-!
# Project-Wide Composed System Proofs (`AaveV3EthereumVerify.Proofs.System`)

Compose the individual contract bytecode proofs of `aave-v3-ethereum` under EthLib's
`MessageRunner` / `SpecOn` / `runFrame` to prove end-to-end cross-contract invariants
(or concrete cross-contract counterexample refutations).
-/

namespace AaveV3EthereumVerify.Proofs.System

open AaveV3EthereumVerify.Spec.System

theorem all_pinned_code_sizes :
    AaveV3EthereumVerify.Code.AavePoolEth.CODE.size = AaveV3EthereumVerify.Code.AavePoolEth.CODE_SIZE ∧ AaveV3EthereumVerify.Code.AavePoolEthImpl.CODE.size = AaveV3EthereumVerify.Code.AavePoolEthImpl.CODE_SIZE :=
  ⟨AaveV3EthereumVerify.Proofs.AavePoolEth.pinned_code_size, AaveV3EthereumVerify.Proofs.AavePoolEthImpl.pinned_code_size⟩

end AaveV3EthereumVerify.Proofs.System
