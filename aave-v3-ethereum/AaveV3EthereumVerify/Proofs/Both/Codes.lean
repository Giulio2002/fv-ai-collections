import AaveV3EthereumVerify.Proofs.Both.CodeKept
import AaveV3EthereumVerify.Proofs.Both.Flight
import AaveV3EthereumVerify.Proofs.Both.Link
import AaveV3EthereumVerify.Proofs.Pool.Calls
import AaveV3EthereumVerify.Proofs.Proxy.Target

/-!
# Which code runs on the storage of the Pool (`AaveV3EthereumVerify.Proofs.Both.Codes`)

The locked statement `pool_code` of `Spec/System.lean`. A message that runs on the Pool comes from another account by
CALL or STATICCALL, and then it runs the code of the Pool. Or it comes from a frame on the Pool itself, and the
executor says what the two pinned codes send.
-/

namespace AaveV3EthereumVerify.Proofs.Both

open EthLib.Base (Fork U256 Address Bytes32)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.State.TransactionState
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.System
open AaveV3EthereumVerify.Spec.AavePoolEthImpl (AllowedCall)

variable {evm caller : Frame} {message M : Msg} {resume : Frame → Except EvmError Frame} {address : Address}
  {code : ByteArray} {c : OutCall} {kind : CallKind} {input : ByteArray}

/-- A call or a DELEGATECALL to an account that holds `code` runs `code`. -/
theorem code_of_sends (sends : c.Sends M kind address input) (holds : HoldsCode address code c.caller.state)
    (long : 23 < code.size) : c.message.code = code := by
  obtain ⟨own, hown, callee⟩ := sends.callee
  rw [code_of_holds holds] at hown
  cases hown
  rw [no_delegate long] at callee
  exact callee.2.1

/-- A frame that sends a call keeps all storage. -/
theorem storage_sent (sent : step Spec.F evm = .ok (.child caller message resume)) (call : message.target ≠ none)
    (account : Address) (key : Bytes32) : caller.state.getStorage account key = evm.state.getStorage account key := by
  rcases step_eq_ok_iff.mp sent with ⟨-, h⟩ | ⟨-, op, -, ⟨_, _, -, -, h⟩ | ⟨run, -, hm, hrun⟩⟩
  · cases h
  · cases h
  · rcases messageInstruction_eq_some hm with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · have hc := hrun
      rw [callStep_eq] at hc
      obtain ⟨⟨operands, popped⟩, pop, -⟩ := EthLib.Base.bind_ok_iff.mp hc
      have st := state_callStep pop hrun
      dsimp only at st
      rw [st]
      cases ((evm.state.getAccountCode operands.address).mapError EvmError.state).toOption.bind
        (delegateOf evm.message.txEnv operands.address) <;> rfl
    · exact absurd (target_of_create hrun) call

theorem pool_code : System.pool_code := by
  intro start evm caller message resume sent live apartProxy apartImplementation reached running stepped here
  have deployed := code_never_changes start evm sent live.deployed apartProxy apartImplementation reached
  obtain ⟨proxyHyp, implementationHyp⟩ := codeHyps sent apartProxy apartImplementation reached
  have proxyKept : HoldsCode POOL Code.AavePoolEth.CODE caller.state :=
    ((stepRules_keepsCode proxyHyp).step stepped).1 deployed.1
  have implementationKept : HoldsCode POOL_IMPLEMENTATION Code.AavePoolEthImpl.CODE caller.state :=
    ((stepRules_keepsCode implementationHyp).step stepped).1 deployed.2
  have proxyLong : 23 < Code.AavePoolEth.CODE.size := by rw [Code.AavePoolEth.size_CODE]; decide
  have implementationLong : 23 < Code.AavePoolEthImpl.CODE.size := by rw [Code.AavePoolEthImpl.size_CODE]; decide
  -- No creation takes the address of the Pool, since the Pool has code.
  have call : message.target ≠ none := fun create => by
    have free := step_eq_child_deployable stepped create
    have taken : HoldsCode POOL Code.AavePoolEth.CODE evm.state := deployed.1
    rw [here, taken.not_deployable proxyHyp] at free
    cases free
  by_cases own : evm.message.currentTarget = POOL
  case neg =>
    refine .inl ⟨call, .inl ?_⟩
    refine step_eq_child_callsCode stepped call (by rw [here]; exact fun h => own h.symm) _ ?_ (no_delegate proxyLong)
    have taken : HoldsCode POOL Code.AavePoolEth.CODE evm.state := deployed.1
    rw [here, taken.1]
    exact taken.2
  obtain ⟨entry, calls, trail⟩ := seen_of_reaches reached (fit_of_sent sent)
  obtain ⟨_, _, entrySubstate, -, path⟩ := trail.path
  have less := trail.less running stepped
  by_cases proxy : OnPool Code.AavePoolEth.CODE evm
  · have from_ := trail.callOf proxy
    obtain ⟨child, last, path, real⟩ := flight (p := Proxy.openSize) (by decide) from_.gas path running stepped less
    obtain ⟨input, sends⟩ := Proxy.sent_to_stored from_ path real _ (List.mem_append_right _ (List.mem_singleton_self _))
    rw [own] at sends
    have same : (World.of caller.state POOL).implementation = (World.of evm.state POOL).implementation :=
      congrArg EthLib.Base.toAddressMasked (storage_sent stepped call _ _)
    have sends : OutCall.Sends ⟨caller, message, child⟩ evm.message .delegatecall
        (World.of evm.state POOL).implementation input := same ▸ sends
    by_cases known : (World.of evm.state POOL).implementation = POOL_IMPLEMENTATION
    · rw [known] at sends
      exact .inl ⟨call, .inr (code_of_sends sends implementationKept implementationLong)⟩
    · exact .inr (.inr (.inr (.inr ⟨proxy, known⟩)))
  by_cases implementation : OnPool Code.AavePoolEthImpl.CODE evm
  · have from_ := trail.callOf implementation
    obtain ⟨child, last, path, real⟩ := flight (p := Pool.anySize) (by decide) from_.gas path running stepped less
    -- A call that runs on the Pool, but for that of a library, is a call of the Pool itself.
    have self : ∀ {kind dest input}, OutCall.Sends ⟨caller, message, child⟩ evm.message kind dest input →
        (kind = .delegatecall → dest = POOL) → message.code = Code.AavePoolEth.CODE := by
      intro kind dest input sends delegated
      have at_ : dest = POOL := by
        by_cases h : kind = .delegatecall
        · exact delegated h
        · have := sends.currentTarget
          rw [ite_eq_right h] at this
          exact this.symm.trans here
      exact code_of_sends (at_ ▸ sends) proxyKept proxyLong
    cases Pool.allowed_of_path from_ path real with
    | library dest known input sends =>
      exact .inr (.inr (.inl ⟨implementation, dest, known, input, sends_of_flight sends⟩))
    | element _ input sends => exact .inl ⟨call, .inl (self sends fun _ => own)⟩
    | provider input _ sends => exact .inl ⟨call, .inl (self sends nofun)⟩
    | aclManager _ _ _ _ sends => exact .inl ⟨call, .inl (self sends nofun)⟩
    | permit _ _ _ _ _ _ _ _ sends => exact .inl ⟨call, .inl (self sends nofun)⟩
  · exact .inr (.inl ⟨own, proxy, implementation⟩)

end AaveV3EthereumVerify.Proofs.Both
