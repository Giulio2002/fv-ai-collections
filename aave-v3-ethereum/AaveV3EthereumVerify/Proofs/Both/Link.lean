import AaveV3EthereumVerify.Proofs.Proxy.Safety
import AaveV3EthereumVerify.Proofs.Pool.Malformed
import AaveV3EthereumVerify.Spec.System

/-!
# From a call that is sent to the run of its callee (`AaveV3EthereumVerify.Proofs.Both.Link`)
-/

namespace AaveV3EthereumVerify.Proofs.Both

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.System

variable {M : Msg} {state : TransactionState} {code : ByteArray} {address : Address}

/-- The run of a message that a frame sent, when the message is a call. -/
theorem completed_of_runner {bound : Nat} {caller : Frame} {message : Msg} {lt : message.gas < bound}
    {child : { child : Frame // GasMeter.gasHeld child.gas ≤ message.gas }}
    (ran : processRunner Spec.F bound caller message lt = .ok child) (target : message.target ≠ none) :
    Completed message caller.state caller.substate.child child.1 := by
  unfold processRunner at ran
  split at ran
  · exact ⟨child.2, ran⟩
  · rename_i h
    exact absurd h target

/-- Each call of a run is the run of its message, and its message has less gas. -/
theorem completed_of_path {bound : Nat} {evm last : Frame} {calls : List OutCall}
    (path : Path (processRunner Spec.F bound) evm calls last) : ∀ c ∈ calls, c.message.target ≠ none →
      c.message.gas < bound ∧ Completed c.message c.caller.state c.caller.substate.child c.ended := by
  induction path with
  | here => intro _ h; cases h
  | own _ _ ih => exact ih
  | call _ _ lt ran _ _ ih =>
    intro c hc target
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨lt, completed_of_runner ran target⟩
    · exact ih c hc target
  | callHalt _ _ lt ran _ _ =>
    intro c hc target
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨lt, completed_of_runner ran target⟩

/-- The account has the code that it holds. -/
theorem code_of_holds (h : HoldsCode address code state) : state.getAccountCode address = .ok code := by
  unfold TransactionState.getAccountCode
  rw [h.1]
  exact h.2

/-- A code of more than 23 bytes names no delegate. -/
theorem no_delegate {txEnv : TransactionEnvironment Spec.F} (long : 23 < code.size) :
    delegateOf txEnv address code = none := by
  have not23 : code.size ≠ DELEGATION_SIZE := Nat.ne_of_gt long
  have other : isValidDelegation code = false := by simp [isValidDelegation, not23]
  unfold delegateOf
  split
  · simp [delegatedAddress, other]
  · rfl

/-- A call or a DELEGATECALL to an account that holds `code` runs `code`. -/
theorem callOf_of_sends {c : OutCall} {kind : CallKind} {input : ByteArray}
    (sends : c.Sends M kind address input) (holds : HoldsCode address code c.caller.state) (long : 23 < code.size)
    (plain : Precompiles.isPrecompile Spec.F address.toU256.toNat = false)
    (account : Precompiles.isPrecompile Spec.F M.currentTarget.toU256.toNat = false)
    (env : M.txEnv.precompiles = some) (gas : c.message.gas < 2 ^ 256) (small : input.size < 2 ^ 255) :
    CallOf code c.message := by
  obtain ⟨own, hown, callee⟩ := sends.callee
  rw [code_of_holds holds] at hown
  cases hown
  rw [no_delegate long] at callee
  refine ⟨callee.2.1, sends.target, ?_, ?_, by rw [sends.txEnv]; exact env, gas, by rw [sends.calldata]; exact small⟩
  · unfold precompileAddress
    rw [callee.1, sends.txEnv, env]
    show (if Precompiles.isPrecompile Spec.F address.toU256.toNat then _ else _) = _
    rw [plain]
    rfl
  · rw [sends.currentTarget]
    split
    · exact account
    · exact plain

/-- A state that is the world `w` holds the codes of `w`. -/
theorem holds_of_is {w : World} {account : Address} (is : w.Is account state) (h : HoldsCode address code w.base) :
    HoldsCode address code state := by
  have same : state.getAccount address = w.base.getAccount address := by
    unfold TransactionState.getAccount
    rw [is.accounts]
  exact ⟨by rw [same]; exact h.1, (is.codes _).trans h.2⟩

/-- A DELEGATECALL moves no ether, so the callee starts in the state of its caller. -/
theorem entered_of_sends {c : OutCall} {input : ByteArray} (sends : c.Sends M .delegatecall address input)
    {state : TransactionState} {substate : Substate} : Entered Spec.F c.message state substate state substate :=
  .inl ⟨fun h => by rw [sends.shouldTransferValue] at h; exact absurd h.1 (by decide), rfl, rfl⟩

/-- The implementation fails on a message with ether, and on one that is badly encoded. -/
theorem implementation_refuses {ended : Frame} {substate : Substate} (call : CallOf Code.AavePoolEthImpl.CODE M)
    (entered : Entered Spec.F M state substate state substate) (bad : M.value ≠ 0 ∨ ¬Framed M.calldata)
    (completed : Completed M state substate ended) : ended.error ≠ none := by
  have key : StoppedEarly M state ended ∨ Reverted state ended := by
    rcases bad with h | h
    · exact (Pool.nonpayable M state state substate substate ended call entered h completed).2
    · exact (Pool.malformed_rejected M state state substate substate ended call entered h completed).2
  rcases key with ⟨h | ⟨h, -⟩, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nofun

/-! ## The Pool refuses -/

/-- On the live system the proxy has the pinned implementation. -/
theorem live_implementation (live : Live state) : (World.of state POOL).implementation = POOL_IMPLEMENTATION := by
  unfold World.implementation
  rw [live.implementation]
  exact EthLib.Base.toAddressMasked_toU256 _

theorem live_has (live : Live state) : AavePoolEth.HasImplementation (.of state POOL) := by
  unfold AavePoolEth.HasImplementation
  rw [live.implementation]
  decide

theorem pool_refuses : System.pool_refuses := by
  intro M state entry substate entrySubstate ended call at_ other entered live bad completed
  obtain ⟨calls, stopped, runs, path, halted, rolled⟩ :=
    Sym.stopped_of_completed call.noPrecompile entered completed
  have ends := Sym.ends_of_completed completed rolled
  have has : AavePoolEth.HasImplementation (.of entry M.currentTarget) := by
    rw [at_]
    exact live_has live
  by_cases ok : ended.error = none
  · obtain ⟨c, rfl, success, -⟩ := Proxy.i2_others_never_administer M state entry substate calls ended call other has runs ok
    rcases Proxy.i2_others_only_delegate M state entry substate entrySubstate _ stopped call other entered has
      ⟨entry, entrySubstate, entered, path⟩ with none | ⟨c', same, sends, is⟩
    · cases none
    · cases same
      obtain ⟨gas, ran⟩ := completed_of_path path c List.mem_cons_self (by rw [sends.target]; nofun)
      rw [at_, live_implementation live] at sends
      rw [at_] at is
      have callee : CallOf Code.AavePoolEthImpl.CODE c.message :=
        callOf_of_sends sends (holds_of_is is live.deployed.2) (by rw [Code.AavePoolEthImpl.size_CODE]; decide) (by decide)
          call.account call.precompiles (Nat.lt_trans gas call.gas) call.calldata
      refine absurd success (implementation_refuses callee (entered_of_sends sends) ?_ ran)
      rw [sends.value, sends.calldata]
      exact bad
  · refine ⟨ok, ?_⟩
    rcases ends with ⟨h, same⟩ | ⟨-, -, -, -, reads⟩
    · rw [same] at ok; exact absurd h ok
    · exact reads

end AaveV3EthereumVerify.Proofs.Both
