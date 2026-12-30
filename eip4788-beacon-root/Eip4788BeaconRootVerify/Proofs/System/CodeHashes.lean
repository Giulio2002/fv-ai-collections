import Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Rules
import EthLib.Execution.Proofs.Blocks.SystemCall.HistoryStorage
import EthLib.Execution.Proofs.Blocks.SystemCall.WithdrawalRequests
import EthLib.Execution.Proofs.Blocks.SystemCall.ConsolidationRequests

/-!
# The hashes of the four system contracts

The first byte of each Keccak-256 hash. The four bytes differ, and none is the first byte of the hash
of the empty code. This is all that `WholeBlock` needs to know about the hashes.

The kernel needs some seconds for the two longer codes, so these facts have a file of their own.
-/

namespace Eip4788BeaconRootVerify.Proofs.System.CodeHashes

open EthLib.Base (Hash32)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Evm (CodeHyp)
open EthLib.Execution.State (EMPTY_CODE_HASH)
open EthLib.Execution.Blocks
open Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Rules

theorem code_first : (keccak256 CODE)[0] = 0xf5 := by
  rw [CODE_eq, CODE_NAT_eq]
  decide +kernel

theorem history_first : (keccak256 HistoryStorage.CODE)[0] = 0x6e := by decide +kernel

theorem withdrawal_first : (keccak256 WithdrawalRequests.CODE)[0] = 0x03 := by decide +kernel

theorem consolidation_first : (keccak256 ConsolidationRequests.CODE)[0] = 0x78 := by
  decide +kernel

theorem empty_first : EMPTY_CODE_HASH[0] = 0xc5 := by decide +kernel

/-- Hashes with different first bytes are different. -/
theorem ne_of_first {a b : Hash32} {x y : UInt8} (ha : a[0] = x) (hb : b[0] = y) (h : x ≠ y) :
    a ≠ b := by
  rintro rfl
  exact h (ha.symm.trans hb)

theorem withdrawal_codeHyp : CodeHyp WithdrawalRequests.CODE :=
  ⟨ne_of_first withdrawal_first empty_first (by decide), WithdrawalRequests.delegatedAddress_CODE⟩

theorem consolidation_codeHyp : CodeHyp ConsolidationRequests.CODE :=
  ⟨ne_of_first consolidation_first empty_first (by decide),
    ConsolidationRequests.delegatedAddress_CODE⟩

end Eip4788BeaconRootVerify.Proofs.System.CodeHashes
