import AaveV3EthereumVerify.Proofs.Both.Link
import AaveV3EthereumVerify.Proofs.Corrected.Multicall
import AaveV3EthereumVerify.Proofs.Corrected.Operations
import AaveV3EthereumVerify.Proofs.Pool.All
import AaveV3EthereumVerify.Proofs.Pool.Answers
import AaveV3EthereumVerify.Proofs.Proxy.Share

/-!
# A call of the Pool, through both contracts (`AaveV3EthereumVerify.Proofs.Corrected.PoolCall`)

`f2_delegation` says what the proxy does, and the 24 statements `Implements n` say what the implementation does. The message
in between keeps the sender, the value, the account and the calldata, so a request to the Pool is the same request to the
implementation.
-/

namespace AaveV3EthereumVerify.Proofs.Both

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.System
open AaveV3EthereumVerify.Spec.AavePoolEthImpl (Implements)

variable {M : Msg} {state entry : TransactionState} {substate : Substate} {request : Request} {ended : Frame}

/-- Every function of the Pool is proved. -/
theorem implements_call (call : PoolCall) : Implements call.requirement := by
  cases call with
  | view function => cases function with
    | getReserveNormalizedIncome _ => exact Pool.f24_normalized_income
    | getReserveNormalizedVariableDebt _ => exact Pool.f25_normalized_debt
    | getUserAccountData _ => exact Pool.f26_account_data
    | getReserveData _ => exact Pool.f27_reserve_data
    | _ => exact Pool.f28_getters
  | «initialize» _ => exact Pool.f4_initialize
  | multicall _ => exact Pool.f5_multicall
  | approvePositionManager _ _ | renouncePositionManagerRole _ => exact Pool.f6_position_managers
  | supply _ _ _ _ | deposit _ _ _ _ | supplyWithPermit _ _ _ _ _ _ _ _ => exact Pool.f7_supply
  | withdraw _ _ _ => exact Pool.f8_withdraw
  | finalizeTransfer _ _ _ _ _ => exact Pool.f9_finalize_transfer
  | borrow _ _ _ _ _ => exact Pool.f10_borrow
  | repay _ _ _ _ | repayWithPermit _ _ _ _ _ _ _ _ | repayWithATokens _ _ _ => exact Pool.f11_repay
  | liquidationCall _ _ _ _ _ => exact Pool.f12_liquidation_call
  | setUserUseReserveAsCollateral _ _ | setUserUseReserveAsCollateralOnBehalfOf _ _ _ => exact Pool.f13_collateral_flag
  | setUserEMode _ | setUserEModeOnBehalfOf _ _ => exact Pool.f14_user_emode
  | flashLoan _ _ _ _ _ _ _ => exact Pool.f15_flash_loan
  | flashLoanSimple _ _ _ _ _ => exact Pool.f16_flash_loan_simple
  | mintToTreasury _ => exact Pool.f17_mint_to_treasury
  | eliminateReserveDeficit _ _ => exact Pool.f18_eliminate_deficit
  | rescueTokens _ _ _ => exact Pool.f19_rescue_tokens
  | initReserve _ _ _ => exact Pool.f21_init_reserve
  | setConfiguration _ _ | updateFlashloanPremium _ | configureEModeCategory _ _ _ _ _ _
  | configureEModeCategoryCollateralBitmap _ _ | configureEModeCategoryBorrowableBitmap _ _
  | configureEModeCategoryLtvzeroBitmap _ _ | configureEModeCategoryIsolated _ _ => exact Pool.f22_configuration
  | syncIndexesState _ | syncRatesState _ | setLiquidationGracePeriod _ _ => exact Pool.f23_configurator_calls

/-- No function of the implementation has a selector of the proxy. -/
theorem no_proxy_function {call : PoolCall} (h : call.Decodes M.calldata) : AavePoolEth.CallsNoProxyFunction M := by
  have key : ∀ {sel : Nat} {heads : List U256}, Args M.calldata sel heads →
      sel ∉ AavePoolEth.INITIALIZE_SELECTOR :: AavePoolEth.ADMIN_SELECTORS → AavePoolEth.CallsNoProxyFunction M := by
    intro sel heads A no
    have other : ∀ k ∈ AavePoolEth.INITIALIZE_SELECTOR :: AavePoolEth.ADMIN_SELECTORS, ¬HasSelector M.calldata k :=
      fun k hk has => no (by rw [← A.same, has.same]; exact hk)
    exact ⟨other _ List.mem_cons_self, fun k hk => other k (List.mem_cons_of_mem _ hk)⟩
  cases call with
  | multicall _ => obtain ⟨_, A, -⟩ := h; exact key A (by decide)
  | flashLoan _ _ _ _ _ _ _ => obtain ⟨_, ⟨_, _, _, _, A, -⟩, -⟩ := h; exact key A (by decide)
  | flashLoanSimple _ _ _ _ _ => obtain ⟨_, A, -⟩ := h; exact key A (by decide)
  | mintToTreasury _ => obtain ⟨_, A, -⟩ := h; exact key A (by decide)
  | configureEModeCategory _ _ _ _ _ _ => obtain ⟨_, _, A, -⟩ := h; exact key A (by decide)
  | view function => cases function <;> exact key h (by simp only [PoolView.head]; decide)
  | _ => exact key h (by decide)

/-! ## The message in between -/

variable {c : OutCall} {input : ByteArray} {dest : Address}

/-- What a request assumes does not depend on other accounts, except for the code of the own one. -/
theorem assumes_same {M' : Msg} {w w' : World} (storage : w'.storage = w.storage)
    (code : HasCode w.base M.currentTarget → HasCode w'.base M'.currentTarget) (caller : M'.caller = M.caller)
    (block : M'.blockEnv = M.blockEnv) (h : request.Assumes M w) : request.Assumes M' w' := by
  obtain ⟨base, slots, transient⟩ := w
  obtain ⟨base', slots', transient'⟩ := w'
  obtain rfl : slots' = slots := storage
  obtain ⟨call, label⟩ := request
  cases call with
  | «initialize» _ => exact ⟨code h.1, h.2⟩
  | approvePositionManager _ _ =>
    show (World.managerByte _ M'.caller _).toNat ≤ 1
    rw [caller]
    exact h
  | view function => cases function with
    | getReserveNormalizedIncome _ | getReserveNormalizedVariableDebt _ =>
      show M'.blockEnv.timestamp.toNat < 2 ^ 40 ∧ _ ≤ M'.blockEnv.timestamp.toNat
      rw [block]
      exact h
    | getEModeCategoryData _ | getEModeCategoryLabel _ => exact ⟨⟨h.1.head, h.1.body⟩, h.2⟩
    | _ => exact h
  | configureEModeCategory _ _ _ _ _ _ => exact ⟨⟨h.1.head, h.1.body⟩, h.2⟩
  | _ => exact h

/-- The implementation gets the same request. -/
theorem wellFormed_handed (sends : c.Sends M .delegatecall dest M.calldata)
    (is : (World.of entry M.currentTarget).Is M.currentTarget c.caller.state)
    (wf : WellFormed request M (.of entry M.currentTarget)) :
    WellFormed request c.message (.of c.caller.state c.message.currentTarget) := by
  have account : c.message.currentTarget = M.currentTarget := sends.currentTarget
  have storage : (World.of c.caller.state c.message.currentTarget).storage = (World.of entry M.currentTarget).storage := by
    rw [account]
    exact funext is.storage
  have transient : (World.of c.caller.state c.message.currentTarget).transient =
      (World.of entry M.currentTarget).transient := by
    rw [account]
    exact funext is.transient
  exact {
    decodes := by rw [sends.calldata]; exact wf.decodes
    value := sends.value.trans wf.value
    flag := fun h => by
      rw [transient]
      exact wf.flag (by rw [sends.calldata] at h; exact h)
    assumes := assumes_same storage (fun h => by rw [account]; exact Sym.hasCode_of_is is h) sends.sender sends.blockEnv
      wf.assumes }

/-- A message that is larger than a real one comes from such a message. -/
theorem realSize_handed (sends : c.Sends M .delegatecall dest M.calldata) (gas : c.message.gas < M.gas)
    (real : RealSize M) : RealSize c.message :=
  ⟨Nat.lt_trans gas real.gas, by rw [sends.calldata]; exact real.calldata⟩

/-- Reading the same is symmetric. -/
theorem readsAs_symm {s s' : TransactionState} (h : s'.ReadsAs s) : s.ReadsAs s' :=
  ⟨fun a ha => ⟨(h.1 a ha).1.symm, fun k => ((h.1 a ha).2.1 k).symm, fun k => ((h.1 a ha).2.2 k).symm⟩,
    fun hash => (h.2 hash).symm⟩

/-- A call that fails changes nothing. -/
theorem failed_keeps (completed : Completed M state substate ended) (failed : ended.error ≠ none) :
    ended.state.ReadsAs state := by
  obtain ⟨within, h⟩ := completed
  exact processMessage_reads_of_error h (Option.isSome_iff_ne_none.mpr failed)

/-! ## The answer of the proxy -/

/-- The implementation runs on the message that the proxy sends. -/
theorem callee_of (call : CallOf Code.AavePoolEth.CODE M) (live : Live entry) (gas : c.message.gas < M.gas)
    (sends : c.Sends M .delegatecall POOL_IMPLEMENTATION M.calldata)
    (is : (World.of entry M.currentTarget).Is M.currentTarget c.caller.state) :
    CallOf Code.AavePoolEthImpl.CODE c.message :=
  callOf_of_sends sends (holds_of_is is live.deployed.2) (by rw [Code.AavePoolEthImpl.size_CODE]; decide)
    (by decide) call.account call.precompiles (Nat.lt_trans gas call.gas) call.calldata

/-- After its call the proxy passes on the answer, or it stops early. -/
theorem handed_of {entrySubstate : Substate} {rest : List OutCall} (call : CallOf Code.AavePoolEth.CODE M)
    (at_ : M.currentTarget = POOL) (value : M.value = 0) (entered : Entered F M state substate entry entrySubstate)
    (live : Live entry) (sends : c.Sends M .delegatecall POOL_IMPLEMENTATION M.calldata)
    (is : (World.of entry M.currentTarget).Is M.currentTarget c.caller.state) (gas : c.message.gas < M.gas)
    (ran : Completed c.message c.caller.state c.caller.substate.child c.ended)
    (tail : Follows M state substate ended (if (c.reply M.currentTarget).ok then
      .finish (c.reply M.currentTarget).world (c.reply M.currentTarget).logs (c.reply M.currentTarget).output else
      .revert (some (c.reply M.currentTarget).output)) rest) :
    StoppedEarly M state ended ∨
      rest = [] ∧ Handed M entry substate ended c ∧ (c.ended.error ≠ none → Reverted state ended) := by
  have account : c.message.currentTarget = POOL := sends.currentTarget.trans at_
  have started : entry = state := by
    rcases entered with ⟨-, h, -⟩ | ⟨⟨-, h⟩, -⟩
    · exact h
    · exact absurd value h
  have before : c.caller.state.ReadsAs entry := Proxy.readsAs_of_is is
  have inside : c.ended.error ≠ none → c.ended.state.ReadsAs state := fun failed => by
    have back := failed_keeps ran failed
    rw [started] at before
    exact back.trans before
  have handed : (ended.error = none ↔ c.ended.error = none) → ended.output = c.ended.output →
      ended.state.ReadsAs c.ended.state → (ended.error = none → ended.substate.logs = substate.logs ++
        c.ended.substate.logs) → Handed M entry substate ended c := fun success output effect logs =>
    ⟨sends, callee_of call live gas sends is, sends.sender, account, before, success, output, effect, logs⟩
  by_cases ok : c.ended.error = none
  · have answered : (c.reply M.currentTarget).ok = true := by
      show c.ended.error.isNone = true
      rw [ok]
      rfl
    have logged : (c.reply M.currentTarget).logs = c.ended.substate.logs := by
      show (if c.ended.error.isNone then _ else _) = _
      rw [ok]
      rfl
    rw [ite_eq_left answered] at tail
    cases tail with
    | early stopped => exact .inl stopped
    | finish succeeded returned left logs =>
      exact .inr ⟨rfl, handed ⟨fun _ => ok, fun _ => succeeded⟩ returned (Proxy.readsAs_of_is left)
        (fun _ => by rw [logs, logged]), fun h => absurd ok h⟩
  · have failed : ¬(c.reply M.currentTarget).ok = true := fun h => ok (Option.isNone_iff_eq_none.mp h)
    rw [ite_eq_right failed] at tail
    cases tail with
    | early stopped => exact .inl stopped
    | revert reverted reason =>
      have bad : ended.error ≠ none := by rw [reverted.error]; nofun
      exact .inr ⟨rfl, handed ⟨fun h => absurd h bad, fun h => absurd h ok⟩ (reason _ rfl)
        (reverted.undone.trans (readsAs_symm (inside ok))) fun h => absurd h bad, fun _ => reverted⟩

/-! ## The whole -/

theorem pool_call : System.pool_call := by
  intro request M state entry substate entrySubstate ended call at_ other deep entered live wf completed
  obtain ⟨calls, runs, behaves⟩ := Proxy.f2_delegation () M state entry substate entrySubstate ended call entered
    ⟨other, .inl (no_proxy_function wf.decodes)⟩ completed
  rcases behaves with follows | big
  swap
  · exact .inr (.inl big)
  have follows : Follows M state substate ended (.call .delegatecall (World.of entry M.currentTarget).implementation
    M.calldata .ignored (.of entry M.currentTarget) fun r => if r.ok then .finish r.world r.logs r.output else
      .revert (some r.output)) calls := follows
  cases follows with
  | refused limit _ => exact absurd deep (Nat.not_lt.mpr limit)
  | noCode checks _ _ => exact absurd rfl checks
  | noCodeReply checks _ _ _ _ => exact absurd rfl checks
  | early stopped => exact .inl stopped
  | @call _ _ _ _ _ _ c rest sends is _ tail =>
    obtain ⟨_, _, _, path, _, _⟩ := id runs
    obtain ⟨gas, ran⟩ := completed_of_path path c List.mem_cons_self (by rw [sends.target]; nofun)
    have wf' := wellFormed_handed sends is (by rw [at_]; exact wf)
    have to_implementation : c.Sends M .delegatecall POOL_IMPLEMENTATION M.calldata := by
      rw [at_, live_implementation live] at sends
      exact sends
    obtain ⟨inner, innerRuns, innerBehaves⟩ := implements_call request.call request c.message c.caller.state c.caller.state
      c.caller.substate.child c.caller.substate.child c.ended (callee_of call live gas to_implementation is)
      (entered_of_sends sends) ⟨rfl, wf'⟩ ran
    rw [show c.message.currentTarget = POOL from sends.currentTarget.trans at_] at innerBehaves
    rcases handed_of call at_ wf.value entered live to_implementation is gas ran tail with early | ⟨rfl, handed, fails⟩
    · exact .inl early
    · rcases innerBehaves with follows | ⟨big, reverted⟩
      · exact .inr (.inr ⟨c, c.caller.state, inner, runs, handed, innerRuns, follows⟩)
      · exact .inr (.inl ⟨fun real => big (realSize_handed sends gas real), fails (by rw [reverted.error]; nofun)⟩)

/-! ## With enough gas -/

/-- Each function of the Pool gets to its end with 14,500,000 gas. -/
theorem enough_call (call : PoolCall) : Pool.EnoughFor ModestInAll call.requirement := by
  have usual : ∀ {n : Nat}, Pool.Serves n → Pool.EnoughFor ModestInAll n := fun h => (Pool.enough_of_serves h).inAll
  cases call with
  | view function => cases function with
    | getReserveNormalizedIncome _ => exact usual Pool.serves_24
    | getReserveNormalizedVariableDebt _ => exact usual Pool.serves_25
    | getUserAccountData _ => exact usual Pool.serves_26
    | getReserveData _ => exact usual Pool.serves_27
    | _ => exact Pool.getters_enough.inAll
  | «initialize» _ => exact usual Pool.serves_4
  | multicall _ => exact Pool.multicall_enough
  | approvePositionManager _ _ | renouncePositionManagerRole _ => exact usual Pool.serves_6
  | supply _ _ _ _ | deposit _ _ _ _ | supplyWithPermit _ _ _ _ _ _ _ _ => exact usual Pool.serves_7
  | withdraw _ _ _ => exact usual Pool.serves_8
  | finalizeTransfer _ _ _ _ _ => exact usual Pool.serves_9
  | borrow _ _ _ _ _ => exact usual Pool.serves_10
  | repay _ _ _ _ | repayWithPermit _ _ _ _ _ _ _ _ | repayWithATokens _ _ _ => exact usual Pool.serves_11
  | liquidationCall _ _ _ _ _ => exact usual Pool.serves_12
  | setUserUseReserveAsCollateral _ _ | setUserUseReserveAsCollateralOnBehalfOf _ _ _ => exact usual Pool.serves_13
  | setUserEMode _ | setUserEModeOnBehalfOf _ _ => exact usual Pool.serves_14
  | flashLoan _ _ _ _ _ _ _ => exact Pool.loans_enough
  | flashLoanSimple _ _ _ _ _ => exact usual Pool.serves_16
  | mintToTreasury _ => exact Pool.mint_enough.inAll
  | eliminateReserveDeficit _ _ => exact usual Pool.serves_18
  | rescueTokens _ _ _ => exact usual Pool.serves_19
  | initReserve _ _ _ => exact usual Pool.serves_21
  | setConfiguration _ _ | updateFlashloanPremium _ | configureEModeCategory _ _ _ _ _ _
  | configureEModeCategoryCollateralBitmap _ _ | configureEModeCategoryBorrowableBitmap _ _
  | configureEModeCategoryLtvzeroBitmap _ _ | configureEModeCategoryIsolated _ _ => exact Pool.configuration_enough
  | syncIndexesState _ | syncRatesState _ | setLiquidationGracePeriod _ _ => exact usual Pool.serves_23

/-- Calldata with a request has a selector. -/
theorem selector_of_decodes {call : PoolCall} (h : call.Decodes M.calldata) : 4 ≤ M.calldata.size := by
  have key : ∀ {sel : Nat} {heads : List U256}, Args M.calldata sel heads → 4 ≤ M.calldata.size := fun A => by
    have := A.size
    omega
  cases call with
  | multicall _ => obtain ⟨_, A, -⟩ := h; exact key A
  | flashLoan _ _ _ _ _ _ _ => obtain ⟨_, ⟨_, _, _, _, A, -⟩, -⟩ := h; exact key A
  | flashLoanSimple _ _ _ _ _ => obtain ⟨_, A, -⟩ := h; exact key A
  | mintToTreasury _ => obtain ⟨_, A, -⟩ := h; exact key A
  | configureEModeCategory _ _ _ _ _ _ => obtain ⟨_, _, A, -⟩ := h; exact key A
  | _ => exact key h

/-- The sizes of a request are the same for the implementation. -/
theorem affordable_handed (sends : c.Sends M .delegatecall dest M.calldata)
    (is : (World.of entry M.currentTarget).Is M.currentTarget c.caller.state)
    (afford : request.Affordable M (.of entry M.currentTarget)) :
    request.Affordable c.message (.of c.caller.state c.message.currentTarget) := by
  have fixed : c.message.isStatic = M.isStatic := sends.isStatic
  have storage : (World.of c.caller.state c.message.currentTarget).storage = (World.of entry M.currentTarget).storage := by
    rw [show c.message.currentTarget = M.currentTarget from sends.currentTarget]
    exact funext is.storage
  have count : (World.of c.caller.state c.message.currentTarget).reservesCount =
      (World.of entry M.currentTarget).reservesCount := by
    unfold World.reservesCount
    rw [storage]
  obtain ⟨asked, label⟩ := request
  cases asked with
  | view function => cases function with
    | getReservesList =>
      show (World.of c.caller.state c.message.currentTarget).reservesCount.toNat ≤ _
      rw [count]
      exact afford
    | _ => exact afford
  | multicall _ => exact ⟨fixed.trans afford.1, afford.2⟩
  | configureEModeCategory _ _ _ _ _ _ => exact ⟨fixed.trans afford.1, afford.2⟩
  | _ => exact fixed.trans afford

/-- The Pool has code. -/
theorem pool_has_code (live : Live entry) : HasCode entry POOL := by
  have code := code_of_holds live.deployed.1
  have code : entry.getAccountCode POOL = .ok Code.AavePoolEth.CODE := code
  unfold HasCode
  rw [code]
  show BitVec.ofNat 256 Code.AavePoolEth.CODE.size ≠ 0
  rw [Code.AavePoolEth.size_CODE]
  decide

/-- With 15,000,000 gas a call of the Pool gets to the end of what the script says, through both contracts. -/
theorem pool_call_complete : System.pool_call_complete := by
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
  obtain ⟨inner, innerRuns, innerEnds⟩ := enough_call request.call request c.message c.caller.state c.caller.state
    c.caller.substate.child c.caller.substate.child c.ended callee share (by rw [sends.calldata]; exact ready.calldata)
    (entered_of_sends sends) ⟨rfl, wf', afford'⟩ ran
  refine ⟨c, c.caller.state, inner, ended, completed, runs, innerRuns, fun modest => ?_⟩
  obtain ⟨innerWhy, innerFollows⟩ := innerEnds modest
  have brief := Pool.answer_of_request callee (by rw [account]; rw [at_] at is; exact Sym.hasCode_of_is is (pool_has_code live))
    wf' afford' innerRuns innerFollows innerWhy modest.replies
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

end AaveV3EthereumVerify.Proofs.Both
