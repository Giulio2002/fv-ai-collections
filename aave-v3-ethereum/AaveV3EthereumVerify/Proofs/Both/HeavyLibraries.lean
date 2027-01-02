import AaveV3EthereumVerify.Proofs.Corrected.PoolCall

/-!
# A call of the Pool whose library needs a lot of gas (`AaveV3EthereumVerify.Proofs.Both.HeavyLibraries`)

`pool_call_complete` promises an end only if all callees together use at most `2 ^ 22` gas. For all functions but three the
contracts do better: the last callee, which is the library, may use all the gas that it gets. Only `multicall`, `flashLoan` and
`configureEModeCategory` have much to do after a callee that may be the last one.

`pool_call_complete_heavy` proves this through the proxy and the implementation, with the same 15,000,000 gas. It implies
`pool_call_complete` (`implies_obligation`). It is no obligation: `Summary.lean` exports it as an extra.
-/

namespace AaveV3EthereumVerify.Proofs.Both

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.System

/-- The functions that have much to do after a callee that may be the last one. -/
def Long : PoolCall → Prop
  | .multicall _ | .flashLoan _ _ _ _ _ _ _ | .configureEModeCategory _ _ _ _ _ _ => True
  | _ => False

/-- The callees leave the implementation what it needs: all but the last use at most `2 ^ 22` gas together, and each answers
with at most 64 KiB. For three functions this limit is for all callees together. -/
def Leaves (call : PoolCall) (calls : List OutCall) : Prop :=
  Modest calls ∧ (Long call → ModestInAll calls)

/-- `pool_call_complete`, with `Leaves` in place of `ModestInAll`. -/
def PoolCallCompleteHeavy : Prop :=
  ∃ minGas, minGas ≤ CALL_GAS ∧
    ∀ (request : Request) (message : Msg) (state entry : TransactionState)
      (substate entrySubstate : Substate),
      CallOf Code.AavePoolEth.CODE message → message.currentTarget = POOL →
      message.caller ≠ PROXY_ADMIN → message.depth + 1 < STACK_DEPTH_LIMIT →
      minGas ≤ message.gas → Ready message state →
      Entered F message state substate entry entrySubstate → Live entry →
      WellFormed request message (.of entry POOL) →
      request.Affordable message (.of entry POOL) →
      ∃ (c : OutCall) (start : TransactionState) (calls : List OutCall) (ended : Frame),
        Completed message state substate ended ∧ Runs message state substate entry [c] ended ∧
        Runs c.message c.caller.state c.caller.substate.child start calls c.ended ∧
        (Leaves request.call calls →
          (ended.error = none ∨ ended.error = some .revert) ∧
          (c.ended.error = none ∨ c.ended.error = some .revert) ∧
          Handed message entry substate ended c ∧
          Follows c.message c.caller.state c.caller.substate.child c.ended
            (poolScript request c.message (.of start POOL)) calls)

theorem leaves_of_inAll {call : PoolCall} {calls : List OutCall} (h : ModestInAll calls) : Leaves call calls :=
  ⟨⟨Pool.gas_inAll h, Pool.replies_inAll h⟩, fun _ => h⟩

/-- Callees that leave more will do too. -/
theorem weaker {m1 m2 : List OutCall → Prop} {covers : Request → Msg → World → Prop} (h : Pool.Enough m1 covers)
    (less : ∀ calls, m2 calls → m1 calls) : Pool.Enough m2 covers := by
  intro request M state entry substate entrySubstate ended call enough small entered hc completed
  obtain ⟨calls, runs, follows⟩ := h request M state entry substate entrySubstate ended call enough small entered hc completed
  exact ⟨calls, runs, fun modest => follows (less _ modest)⟩

/-- Each function gets to its end with 14,500,000 gas, if its callees leave what it needs. -/
theorem enough_leaves (call : PoolCall) : Pool.Enough (Leaves call) fun request _ _ => request.call = call := by
  have usual : ∀ {n : Nat}, Pool.EnoughFor Modest n → call.requirement = n →
      Pool.Enough (Leaves call) fun request _ _ => request.call = call := fun h hn =>
    weaker (h.mono fun request M w _ _ same => by rw [same]; exact hn) fun _ m => m.1
  have long : ∀ {n : Nat}, Pool.EnoughFor ModestInAll n → call.requirement = n → Long call →
      Pool.Enough (Leaves call) fun request _ _ => request.call = call := fun h hn yes =>
    weaker (h.mono fun request M w _ _ same => by rw [same]; exact hn) fun _ m => m.2 yes
  have simple : call.requirement = 22 → (∀ id ltv threshold bonus isolated label,
      call ≠ .configureEModeCategory id ltv threshold bonus isolated label) →
      Pool.Enough (Leaves call) fun request _ _ => request.call = call := fun hn other =>
    weaker (Pool.enough_of_served.mono fun request M w _ wf same => by
      refine Pool.configuration_serves (by rw [same]; exact hn) wf fun id ltv threshold bonus isolated label is => ?_
      exact absurd (same.symm.trans is) (other id ltv threshold bonus isolated label)) fun _ m => m.1
  cases call with
  | view function => cases function with
    | getReserveNormalizedIncome _ => exact usual (Pool.enough_of_serves Pool.serves_24) rfl
    | getReserveNormalizedVariableDebt _ => exact usual (Pool.enough_of_serves Pool.serves_25) rfl
    | getUserAccountData _ => exact usual (Pool.enough_of_serves Pool.serves_26) rfl
    | getReserveData _ => exact usual (Pool.enough_of_serves Pool.serves_27) rfl
    | _ => exact usual Pool.getters_enough rfl
  | «initialize» _ => exact usual (Pool.enough_of_serves Pool.serves_4) rfl
  | multicall _ => exact long Pool.multicall_enough rfl trivial
  | approvePositionManager _ _ | renouncePositionManagerRole _ => exact usual (Pool.enough_of_serves Pool.serves_6) rfl
  | supply _ _ _ _ | deposit _ _ _ _ | supplyWithPermit _ _ _ _ _ _ _ _ =>
    exact usual (Pool.enough_of_serves Pool.serves_7) rfl
  | withdraw _ _ _ => exact usual (Pool.enough_of_serves Pool.serves_8) rfl
  | finalizeTransfer _ _ _ _ _ => exact usual (Pool.enough_of_serves Pool.serves_9) rfl
  | borrow _ _ _ _ _ => exact usual (Pool.enough_of_serves Pool.serves_10) rfl
  | repay _ _ _ _ | repayWithPermit _ _ _ _ _ _ _ _ | repayWithATokens _ _ _ =>
    exact usual (Pool.enough_of_serves Pool.serves_11) rfl
  | liquidationCall _ _ _ _ _ => exact usual (Pool.enough_of_serves Pool.serves_12) rfl
  | setUserUseReserveAsCollateral _ _ | setUserUseReserveAsCollateralOnBehalfOf _ _ _ =>
    exact usual (Pool.enough_of_serves Pool.serves_13) rfl
  | setUserEMode _ | setUserEModeOnBehalfOf _ _ => exact usual (Pool.enough_of_serves Pool.serves_14) rfl
  | flashLoan _ _ _ _ _ _ _ => exact long Pool.loans_enough rfl trivial
  | flashLoanSimple _ _ _ _ _ => exact usual (Pool.enough_of_serves Pool.serves_16) rfl
  | mintToTreasury _ => exact usual Pool.mint_enough rfl
  | eliminateReserveDeficit _ _ => exact usual (Pool.enough_of_serves Pool.serves_18) rfl
  | rescueTokens _ _ _ => exact usual (Pool.enough_of_serves Pool.serves_19) rfl
  | initReserve _ _ _ => exact usual (Pool.enough_of_serves Pool.serves_21) rfl
  | configureEModeCategory _ _ _ _ _ _ => exact long Pool.configuration_enough rfl trivial
  | setConfiguration _ _ | updateFlashloanPremium _ | configureEModeCategoryCollateralBitmap _ _
  | configureEModeCategoryBorrowableBitmap _ _ | configureEModeCategoryLtvzeroBitmap _ _
  | configureEModeCategoryIsolated _ _ => exact simple rfl (fun _ _ _ _ _ _ h => nomatch h)
  | syncIndexesState _ | syncRatesState _ | setLiquidationGracePeriod _ _ =>
    exact usual (Pool.enough_of_serves Pool.serves_23) rfl

/-! ## The answer -/

section
open AaveV3EthereumVerify.Proofs.Sym AaveV3EthereumVerify.Proofs.Pool AaveV3EthereumVerify.Code.AavePoolEthImpl
open EthLib.Execution.Blocks (Log)

/-- `Pool.answer_of_request`, where only the replies in a batch are counted together. -/
theorem answer_light {M : Msg} {state entry : TransactionState} {substate : Substate} {calls : List OutCall} {ended : Frame}
    {request : Request} (call : CallOf CODE M) (code : HasCode entry M.currentTarget)
    (wf : WellFormed request M (.of entry M.currentTarget)) (afford : request.Affordable M (.of entry M.currentTarget))
    (runs : Runs M state substate entry calls ended)
    (follows : Follows M state substate ended (poolScript request M (.of entry M.currentTarget)) calls)
    (why : ended.error = none ∨ ended.error = some .revert) (light : LightCalls calls)
    (small : ∀ items, request.call = .multicall items → repliesOf calls ≤ 2 ^ 16) : ended.output.size ≤ 2 ^ 17 := by
  have usual : ∀ {sel heads}, Args M.calldata sel heads →
      (FUNCTIONS.any fun f => Nat.beq f.selector sel && f.brief true) = true → ended.output.size ≤ 2 ^ 17 := fun A known =>
    answer_of_args A known call wf.value runs (why.elim (fun h => .inr ⟨rfl, h⟩) .inl) light
  have long : ∀ {sel heads out w}, Args M.calldata sel heads →
      (FUNCTIONS.any fun f => Nat.beq f.selector sel && f.brief false) = true →
      Follows M state substate ended (.finish w #[] out) calls → out.size ≤ 2 ^ 17 → ended.output.size ≤ 2 ^ 17 := by
    intro sel heads out w A known h fits
    rcases why with ok | reverted
    · cases h with
      | finish _ returned _ _ => rw [returned]; exact fits
      | early stopped => exact absurd stopped (no_early (.inl ok))
    · exact answer_of_args A known call wf.value runs (.inl reverted) light
  have decodes := wf.decodes
  obtain ⟨asked, label⟩ := request
  cases asked with
  | multicall items => exact answer_of_request call code wf afford runs follows why (small items rfl)
  | flashLoan _ _ _ _ _ _ _ => obtain ⟨_, ⟨_, _, _, _, A, -⟩, -⟩ := decodes; exact usual A (by decide +kernel)
  | flashLoanSimple _ _ _ _ _ => obtain ⟨_, A, -⟩ := decodes; exact usual A (by decide +kernel)
  | mintToTreasury _ => obtain ⟨_, A, -⟩ := decodes; exact usual A (by decide +kernel)
  | configureEModeCategory _ _ _ _ _ _ => obtain ⟨_, _, A, -⟩ := decodes; exact usual A (by decide +kernel)
  | view function => cases function with
    | getEModeCategoryData id =>
      have few : label.size ≤ 1024 := afford
      exact long decodes (by simp only [PoolView.head]; decide +kernel) follows
        (Nat.le_trans (size_category _ _ _ _ label) (by omega))
    | getEModeCategoryLabel id =>
      have few : label.size ≤ 1024 := afford
      exact long decodes (by simp only [PoolView.head]; decide +kernel) follows
        (Nat.le_trans (size_text label) (by omega))
    | getReservesList =>
      have few : (World.of entry M.currentTarget).reservesCount.toNat ≤ 128 := afford
      have := length_reservesList (.of entry M.currentTarget)
      exact long decodes (by decide +kernel) follows (by rw [size_list]; omega)
    | _ => exact usual decodes (by simp only [PoolView.head]; decide +kernel)
  | _ => exact usual decodes (by decide +kernel)

end

/-! ## The whole -/

/-- With 15,000,000 gas a call of the Pool gets to the end of what the script says, also if its library uses all the gas that it
gets. -/
theorem pool_call_complete_heavy : PoolCallCompleteHeavy := by
  refine ⟨15000000, (by decide : 15000000 ≤ Sym.GAS_BOUND), ?_⟩
  intro request M state entry substate entrySubstate call at_ other deep enough ready entered live wf afford
  have free := no_proxy_function wf.decodes
  have delegated : AavePoolEth.IsDelegated M := ⟨other, .inl free⟩
  have shallow : M.depth < STACK_DEPTH_LIMIT := Nat.lt_of_succ_lt deep
  obtain ⟨ended, completed⟩ := Sym.completed_of_ready ready entered
  obtain ⟨calls, stopped, runs, path, halted, rolled⟩ :=
    Sym.stopped_of_completed call.noPrecompile entered completed
  rcases Proxy.i2_others_only_delegate M state entry substate entrySubstate calls stopped call other entered
    (by rw [at_]; exact live_has live) ⟨entry, entrySubstate, entered, path⟩ with rfl | ⟨c, rfl, sends, is⟩
  · -- The run does not end before its call.
    exfalso
    obtain ⟨why, follows⟩ := Proxy.delegation_finishes call enough ready.calldata delegated completed runs (by decide)
      (fun _ h => nomatch h)
    have follows : Follows M state substate ended (.call .delegatecall (World.of entry M.currentTarget).implementation
      M.calldata .ignored (.of entry M.currentTarget) fun r => if r.ok then .finish r.world r.logs r.output else
        .revert (some r.output)) [] := follows
    cases follows with
    | refused limit _ => exact absurd shallow (Nat.not_lt.mpr limit)
    | noCode checks _ _ => exact absurd rfl checks
    | early stopped => exact Pool.no_early why stopped
  have share := Proxy.share_of_proxy call other free (selector_of_decodes wf.decodes) ready.calldata shallow enough path rfl
    sends.gas
  obtain ⟨gas, ran⟩ := completed_of_path path c List.mem_cons_self (by rw [sends.target]; nofun)
  have wf' := wellFormed_handed sends is (by rw [at_]; exact wf)
  have afford' := affordable_handed (request := request) sends is (by rw [at_]; exact afford)
  have to_implementation : c.Sends M .delegatecall POOL_IMPLEMENTATION M.calldata := by
    rw [at_, live_implementation live] at sends
    exact sends
  have callee := callee_of call live gas to_implementation is
  have account : c.message.currentTarget = POOL := sends.currentTarget.trans at_
  obtain ⟨inner, innerRuns, innerEnds⟩ := enough_leaves request.call request c.message c.caller.state c.caller.state
    c.caller.substate.child c.caller.substate.child c.ended callee share (by rw [sends.calldata]; exact ready.calldata)
    (entered_of_sends sends) ⟨rfl, wf', afford'⟩ ran
  refine ⟨c, c.caller.state, inner, ended, completed, runs, innerRuns, fun leaves => ?_⟩
  obtain ⟨innerWhy, innerFollows⟩ := innerEnds leaves
  have brief := answer_light callee (by rw [account]; rw [at_] at is; exact Sym.hasCode_of_is is (pool_has_code live))
    wf' afford' innerRuns innerFollows innerWhy leaves.1.replies
    (fun items same => (leaves.2 (by rw [same]; trivial)).replies)
  obtain ⟨why, follows⟩ := Proxy.delegation_finishes call enough ready.calldata delegated completed runs (Nat.le_refl 1)
    (fun oc ho => by rw [List.mem_singleton.mp ho]; exact brief)
  have follows : Follows M state substate ended (.call .delegatecall (World.of entry M.currentTarget).implementation
    M.calldata .ignored (.of entry M.currentTarget) fun r => if r.ok then .finish r.world r.logs r.output else
      .revert (some r.output)) [c] := follows
  cases follows with
  | refused limit _ => exact absurd shallow (Nat.not_lt.mpr limit)
  | noCodeReply checks _ _ _ _ => exact absurd rfl checks
  | call _ _ _ tail =>
    rcases handed_of call at_ wf.value entered live to_implementation is gas ran tail with early | ⟨-, handed, -⟩
    · exact absurd early (Pool.no_early why)
    · rw [account] at innerFollows
      exact ⟨why, innerWhy, handed, innerFollows⟩

/-- So it says more than the obligation. -/
theorem implies_obligation (h : PoolCallCompleteHeavy) : System.pool_call_complete := by
  obtain ⟨least, fits, h⟩ := h
  refine ⟨least, fits, ?_⟩
  intro request M state entry substate entrySubstate call at_ other deep enough ready entered live wf afford
  obtain ⟨c, start, calls, ended, completed, runs, inner, ends⟩ :=
    h request M state entry substate entrySubstate call at_ other deep enough ready entered live wf afford
  exact ⟨c, start, calls, ended, completed, runs, inner, fun modest => ends (leaves_of_inAll modest)⟩

end AaveV3EthereumVerify.Proofs.Both
