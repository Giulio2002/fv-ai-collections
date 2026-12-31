import Weth9Verify.Proofs.Exec.Functions
import Weth9Verify.Proofs.Exec.Ledger

/-!
# What a collision of storage slots would do (`Weth9Verify.Proofs.Exec.Collision`)

The specs assume `SlotsApart`: no two entries of the accounts that take part share a slot. That rests
on Keccak-256. For all accounts together it would be false, because there are more allowances than
slots.

This module shows that the assumption is needed. If a balance slot were also an allowance slot,
`approve` would set that balance to any amount, without any ether.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (Address U256)
open EthLib.Execution.Evm
open EthLib.Execution.State
open Weth9Verify.Evm
open Weth9Verify.Spec.Weth9
open Weth9Verify.Spec.System

/-- If `balanceOf[owner]` and `allowance[caller][guy]` had the same slot, a successful
`approve(guy, wad)` would set the balance of `owner` to `wad`. -/
theorem approve_mints_of_collision {owner guy : Address} {wad : U256} {msg : Msg}
    {before : TransactionState} {sub : Substate} {ended : Frame} (calls : CallsWeth msg)
    (deployed : Deployed before) (asks : decode msg.calldata = .approve guy wad)
    (ends : Ends msg before sub ended) (ok : ended.error = none)
    -- The collision that `SlotsApart` excludes.
    (collision : balanceSlot owner = allowanceSlot msg.caller guy) :
    balanceOf ended.state owner = wad := by
  obtain ⟨entry, entrySub, -, sets, -⟩ :=
    f4_approve_effect_holds guy wad msg before sub ended calls deployed asks ends ok
  unfold balanceOf
  rw [SetsStorage.store sets, collision]
  exact Store.set_same _ _ _

end Weth9Verify.Proofs.Exec
