import AaveV3EthereumVerify.Proofs.Both.Witnesses

/-!
# `flashLoan` takes an asset word that is no address (`AaveV3EthereumVerify.Proofs.Both.UncleanAsset`)

`docs/SPEC.md`, section 4, says that badly encoded arguments revert. Here is a transaction to the two contracts, as they are
deployed, whose array of assets holds the word `2 ^ 160 + ASSET`, which is no address, and it succeeds (`[INACCURACY-1]` in
`docs/FINDINGS.md`). Small test contracts (`STUBS`) stand in for the provider, the ACL manager and the library. The locked
statements allow this: there any word is a well-formed asset, and stands for the address in its low 160 bits.

The kernel evaluates the run from the first to the last step, as it does for `NonVacuousWitnesses`.
-/

namespace AaveV3EthereumVerify.Proofs.Both

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.System
open AaveV3EthereumVerify.Proofs.Sym

namespace Unclean

set_option maxRecDepth 1000000

/-- `flashLoan(USER, [2^160 + ASSET], [5], [0], USER, "", 0)`. The word of the asset has bit 160 set. -/
def LOAN : Blob := ⟨0xab9c4b5d000000000000000000000000111111111111111111111111111111111111111100000000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000001200000000000000000000000000000000000000000000000000000000000000160000000000000000000000000111111111111111111111111111111111111111100000000000000000000000000000000000000000000000000000000000001a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000001222222222222222222222222222222222222222200000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 452⟩

/-- The provider names an ACL manager, which says "no flash borrower", and the library accepts. -/
abbrev STUBS : List Host :=
  [accepts PROVIDER_N ACL_MANAGER_N 0xc23d9394327c383b94f535f4ffe06f8d3fb687eae5ee7d92f1b55929b22b8337,
    accepts ACL_MANAGER_N 0 0xd3701c01e89e0ef24e4a0239cbf3aacc26db0bebc6cd03754d17f86f7d57ad04,
    accepts FLASH_LOAN_LOGIC_N 0 0xd3701c01e89e0ef24e4a0239cbf3aacc26db0bebc6cd03754d17f86f7d57ad04]

theorem selector_word : (calldataSelector LOAN.bytes).toNat = 0xab9c4b5d := by
  unfold calldataSelector calldataHead
  show (bitwiseShr _ (loadWord LOAN.bytes 0 32)).toNat = _
  rw [Blob.loadWord_bytes]
  decide +kernel

theorem assets_offset : calldataWord LOAN.bytes 1 = BitVec.ofNat 256 0xe0 := by
  show loadWord LOAN.bytes (4 + 32 * 1) 32 = _
  rw [Blob.loadWord_bytes]
  decide +kernel

theorem assets_count : loadWord LOAN.bytes 228 32 = BitVec.ofNat 256 1 := by
  rw [Blob.loadWord_bytes]
  decide +kernel

theorem asset_word : loadWord LOAN.bytes 260 32 = BitVec.ofNat 256 (2 ^ 160 + ASSET_N) := by
  rw [Blob.loadWord_bytes]
  decide +kernel

theorem stubs_ready : ready STUBS = true := by decide +kernel

/-- As a transaction of `USER` to the Pool, with `STUBS` beside it, this calldata succeeds. -/
theorem dirty_asset_through_the_proxy :
    Shows (STUBS.map fun h => (addr h.place, h.bytes)) (addr USER_N) LOAN.bytes (Succeeds .empty fun _ => True) :=
  succeeds STUBS USER_N LOAN ⟨0, 0⟩ [] rfl rfl rfl (by decide +kernel) stubs_ready (by decide) (by decide +kernel)
    fun _ _ => trivial

end Unclean

/-- `flashLoan(USER, [2 ^ 160 + ASSET], [5], [0], USER, "", 0)`: the array of assets starts at byte `4 + 0xe0` of the calldata, has one
element, and this word is no address. As a transaction of `USER` to the Pool, with `STUBS` beside it, the call succeeds. -/
def FlashLoanTakesAnUncleanAsset : Prop :=
  (calldataSelector Unclean.LOAN.bytes).toNat = 0xab9c4b5d ∧
  calldataWord Unclean.LOAN.bytes 1 = BitVec.ofNat 256 0xe0 ∧
  loadWord Unclean.LOAN.bytes (4 + 0xe0) 32 = BitVec.ofNat 256 1 ∧
  loadWord Unclean.LOAN.bytes (4 + 0xe0 + 32) 32 = BitVec.ofNat 256 (2 ^ 160 + ASSET_N) ∧
  Shows (Unclean.STUBS.map fun h => (addr h.place, h.bytes)) (addr USER_N) Unclean.LOAN.bytes (Succeeds .empty fun _ => True)

theorem flash_loan_takes_an_unclean_asset : FlashLoanTakesAnUncleanAsset :=
  ⟨Unclean.selector_word, Unclean.assets_offset, Unclean.assets_count, Unclean.asset_word, Unclean.dirty_asset_through_the_proxy⟩

end AaveV3EthereumVerify.Proofs.Both
