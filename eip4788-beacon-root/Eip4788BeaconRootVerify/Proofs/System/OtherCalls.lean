import Eip4788BeaconRootVerify.Proofs.OneFrame
import Eip4788BeaconRootVerify.Proofs.System.Calls
import EthLib.Execution.Proofs.Blocks.Codes
import EthLib.Execution.Proofs.Blocks.SystemCall.HistoryStorage
import EthLib.Execution.Proofs.Blocks.SystemCall.WithdrawalRequests
import EthLib.Execution.Proofs.Blocks.SystemCall.ConsolidationRequests

/-!
# The other system calls of a block

At Fusaka a block makes four system calls. The first goes to this contract. The other three go to
the contracts of EIP-2935, EIP-7002 and EIP-7251.

* `p_history_call_is_other`: the call to EIP-2935 meets `OtherSystemCall`, the assumption of
  `other_system_call_cannot_write`. It does so on every block state that holds the 83 bytes of
  EIP-2935 at its address.
* `p_block_start`: the start of a block, which is the call to this contract and the call to EIP-2935.
* `p_block_end`: the end of a block, which is the calls to EIP-7002 and EIP-7251. They keep the code
  and the storage of this contract.
-/

namespace Eip4788BeaconRootVerify.Proofs.System.OtherCalls

open EthLib.Base (Fork U256 Address Hash32)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Blocks
open EthLib.Execution.Transactions
open Eip4788BeaconRootVerify.Evm
open Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.System
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Rules
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Message
open Eip4788BeaconRootVerify.Proofs.OneFrame
open Eip4788BeaconRootVerify.Proofs.System.Calls

/-- No byte of the code of EIP-2935 starts a frame. -/
theorem history_sends_nothing : SendsNothing HistoryStorage.CODE := by decide +kernel

/-- The hash of the code of EIP-2935 is not that of the empty code. -/
theorem history_codeHyp : CodeHyp HistoryStorage.CODE where
  hash_ne h := by
    have := congrArg (fun v : Vector UInt8 32 => v[0]) h
    revert this
    decide +kernel
  noDelegate := HistoryStorage.delegatedAddress_CODE

/-- The contract of EIP-2935 holds its code. -/
def HistoryDeployed (state : TransactionState) : Prop :=
  HoldsCode HISTORY_STORAGE_CONTRACT.address HistoryStorage.CODE state

/-- An address that holds code with a proper hash has an account. -/
theorem account_isSome {address : Address} {code : ByteArray} {state : TransactionState}
    (hyp : CodeHyp code) (h : HoldsCode address code state) :
    (state.getAccountOptional address).isSome = true := by
  rcases e : state.getAccountOptional address with _ | a
  · refine absurd ?_ hyp.hash_ne
    rw [← h.1, TransactionState.getAccount, e]
    rfl
  · rfl

/-- The system call to EIP-2935 reaches only frames of that contract, and none has an output. -/
theorem history_frames (env : BlockEnvironment TARGET_FORK) (block : BlockState)
    (calldata : ByteArray) (hcode : HistoryDeployed (.ofBlock block))
    (hnumber : env.number < 2 ^ 256) :
    CallAll (Meter := Nat)
      (fun r => r.message.currentTarget = HISTORY_STORAGE_CONTRACT.address ∧ r.output = .empty)
      env.chainId.toNat (systemMessage env HISTORY_STORAGE_CONTRACT.address calldata)
      (.ofBlock block) (systemSubstate env HISTORY_STORAGE_CONTRACT.address) [] ∅ := by
  intro first hfirst reached run
  have hacc : (TransactionState.ofBlock block).getCode ((TransactionState.ofBlock block).getAccount
      HISTORY_STORAGE_CONTRACT.address).codeHash = .ok HistoryStorage.CODE := by
    rw [hcode.1]; exact hcode.2
  rw [prepareFirstFrame_of_value_eq_zero (Meter := Nat) (chainId := env.chainId.toNat)
    (message := systemMessage env HISTORY_STORAGE_CONTRACT.address calldata)
    (state := .ofBlock block)
    (substate := systemSubstate env HISTORY_STORAGE_CONTRACT.address) (paid := ∅)
    rfl rfl hacc (fun _ => HistoryStorage.delegatedAddress_CODE)] at hfirst
  cases hfirst
  obtain ⟨entry, entrySub, entered, hm, -, r, o⟩ := reached_message history_sends_nothing run
  refine ⟨congrArg Message.currentTarget hm, ?_⟩
  cases hr : reached.running with
  | true => exact o hr
  | false =>
    obtain ⟨rfl, rfl⟩ := entered.of_not_transfers (by simp [FirstFrame.ofMeter, systemMessage])
    refine (stopped_meets (HistoryStorage.specG_set (by decide) rfl rfl ?_ hnumber ?_).toSpec
      (at_startFrame rfl _ _) r hr).2.1
    · exact account_isSome history_codeHyp hcode
    · show 30000 * storageGasScale TARGET_FORK ≤ SYSTEM_TRANSACTION_GAS
      decide

/-- **The call to EIP-2935 is an `OtherSystemCall`**, whatever its calldata.

The two hypotheses are that the contract of EIP-2935 holds its code, and that the block number fits
a word. Without the second one, NUMBER fails in EthLib. -/
theorem p_history_call_is_other (env : BlockEnvironment TARGET_FORK) (block : BlockState)
    (calldata : ByteArray) (hcode : HistoryDeployed (.ofBlock block))
    (hnumber : env.number < 2 ^ 256) :
    OtherSystemCall env block HISTORY_STORAGE_CONTRACT.address calldata := by
  have frames := history_frames env block calldata hcode hnumber
  refine ⟨fun first hf r run hat => ?_, by simp, fun first hf r run => ?_⟩
  · rw [(frames first hf r run).1] at hat
    exact absurd hat (by decide +kernel)
  · show ¬Collides CODE r.output
    rw [(frames first hf r run).2]
    exact codeHyp.not_collides_empty

/-! ## The start of a block -/

/-- Writes to the storage of one account stay as they are when they join the block. -/
theorem writes_incorporate {target : Address} {store : U256 → U256} {before tx : TransactionState}
    (h : WritesStorage target store before tx) :
    WritesStorage target store before (.ofBlock tx.incorporateTxIntoBlock.blockState) :=
  ⟨fun slot => (TransactionState.getStorage_incorporateTxIntoBlock tx _ _).trans (h.1 slot),
    fun other key ne =>
      (TransactionState.getStorage_incorporateTxIntoBlock tx _ _).trans (h.2.1 other key ne),
    fun other => (TransactionState.getAccountOptional_ofBlock_incorporateTxIntoBlock tx _).trans
      (h.2.2.1 other),
    fun codeHash => (TransactionState.getCode_incorporateTxIntoBlock tx _).trans (h.2.2.2 codeHash)⟩

/-- Writes to storage keep the code of every address. -/
theorem holds_of_writes {target address : Address} {store : U256 → U256} {code : ByteArray}
    {before after : TransactionState} (writes : WritesStorage target store before after)
    (h : HoldsCode address code before) : HoldsCode address code after :=
  holds_of_same (writes.2.2.1 _) writes.2.2.2 h

/-- A system call whose writes are known joins its body. -/
theorem join_writes {env : BlockEnvironment TARGET_FORK} {body : BodyState} {target : Address}
    {data : ByteArray} {store : U256 → U256} {out : SystemCallOutput}
    (codes : HasCodes (.ofBlock body.blockState))
    (call : systemCall env body.blockState target data = .ok out)
    (writes : WritesStorage target store (.ofBlock body.blockState) out.postState) :
    ∃ after, body.joinCall out.postState = .ok after ∧ after.blockState = out.block ∧
      HasCodes (.ofBlock after.blockState) ∧
      WritesStorage target store (.ofBlock body.blockState) (.ofBlock after.blockState) := by
  have codes' := systemCall_hasCodes codes call
  obtain ⟨after, join⟩ := body.joinCall_ok_of_hasCodes codes'
  have same : after.blockState = out.block := by
    obtain ⟨_, -, rfl⟩ := BodyState.joinCall_eq_ok join
    rfl
  exact ⟨after, join, same, BodyState.hasCodes_joinCall join codes', same ▸ writes_incorporate writes⟩

/-- What the start of a block does to the body `body`, as this contract sees it. -/
structure Started (env : BlockEnvironment TARGET_FORK) (body after : BodyState) : Prop where
  /-- The storage of this contract has the new pair, and is otherwise as before. -/
  stored : ∀ slot, storageOf (.ofBlock after.blockState) DEPLOYED_ADDRESS slot =
    setPair env.timestamp (rootWord (parentRoot env))
      (storageOf (.ofBlock body.blockState) DEPLOYED_ADDRESS) slot
  /-- Only one other account has new storage, the contract of EIP-2935. -/
  others : ∀ address, address ≠ DEPLOYED_ADDRESS → address ≠ HISTORY_STORAGE_CONTRACT.address →
    storageOf (.ofBlock after.blockState) address = storageOf (.ofBlock body.blockState) address
  /-- Every account, with its balance and its nonce, is as before. -/
  accounts : ∀ address, (TransactionState.ofBlock after.blockState).getAccountOptional address =
    (TransactionState.ofBlock body.blockState).getAccountOptional address
  /-- Every address still holds its code. -/
  holds : ∀ address code, HoldsCode address code (.ofBlock body.blockState) →
    HoldsCode address code (.ofBlock after.blockState)
  /-- The block state still holds the code of every account. -/
  codes : HasCodes (.ofBlock after.blockState)
  /-- For the chain theorems, this is the start of one block. -/
  chain : ∀ blocks, ChainRun blocks body.blockState → ChainRun (env :: blocks) after.blockState

/-- **The start of a block, with both of its system calls.** (F-1, I-1)

Take any body whose block state holds the code of each of its accounts, among them the contracts of
EIP-4788 and EIP-2935. EthLib's `startSystemCalls` runs both calls to their end. The storage of the
contract then has the new pair and is otherwise as before. -/
theorem p_block_start (env : BlockEnvironment TARGET_FORK) (parentHash : Hash32) (body : BodyState)
    (codes : HasCodes (.ofBlock body.blockState)) (hcode : SystemDeployed (.ofBlock body.blockState))
    (history : HistoryDeployed (.ofBlock body.blockState))
    (hpos : 1 ≤ env.number) (hnumber : env.number < 2 ^ 256) :
    ∃ after, startSystemCalls env parentHash body = .ok after ∧ Started env body after := by
  -- The call to this contract.
  obtain ⟨out, call, -, -, writes⟩ := beaconCall_stores env body.blockState hcode
  obtain ⟨body1, join1, same1, codes1, writes1⟩ := join_writes codes call writes
  have history1 : HistoryDeployed (.ofBlock body1.blockState) := holds_of_writes writes1 history
  -- The call to the contract of EIP-2935.
  have loaded : (TransactionState.ofBlock body1.blockState).getAccountCode
      HISTORY_STORAGE_CONTRACT.address = .ok HistoryStorage.CODE := by
    rw [TransactionState.getAccountCode, history1.1]
    exact history1.2
  obtain ⟨out2, call2, -, -, writes2⟩ := HistoryStorage.systemCall_set (env := env)
    (data := ⟨parentHash.toArray⟩) (by decide) loaded hpos hnumber
  have call2' : systemCall env body1.blockState HISTORY_STORAGE_CONTRACT.address
      ⟨parentHash.toArray⟩ = .ok out2 := call2
  obtain ⟨body2, join2, same2, codes2, writes2⟩ := join_writes codes1 call2 writes2
  have other := p_history_call_is_other env body1.blockState ⟨parentHash.toArray⟩ history1 hnumber
  refine ⟨body2, ?_, fun slot => ?_, fun address h1 h2 => funext fun slot => ?_, fun address => ?_,
    fun address code h => holds_of_writes writes2 (holds_of_writes writes1 h), codes2,
    fun blocks run => ?_⟩
  · rw [startSystemCalls_eq, call]
    simp only [bind, Except.bind, join1, Except.mapError, call2', join2]
  · exact (writes2.2.1 _ _ (by decide +kernel)).trans (writes1.1 slot)
  · exact (writes2.2.1 _ _ h2).trans (writes1.2.1 _ _ h1)
  · exact (writes2.2.2.1 _).trans (writes1.2.2.1 _)
  · rw [same2]
    exact .systemCall (same1 ▸ .blockStart run call) call2' other

/-! ## The end of a block -/

/-- A request contract holds its code, and its queue meets the bounds under which EthLib proves what
the code does: the head is not past the tail, and the excess plus the count fits a word. -/
structure QueueReady (address : Address) (code : ByteArray) (state : TransactionState) : Prop where
  holds : HoldsCode address code state
  bounded : RequestQueue.Bounded (storageOf state address)

/-- A queue that was just deployed, with empty storage, is `Bounded`. -/
theorem bounded_empty : RequestQueue.Bounded (fun _ => 0) := ⟨by decide, by decide⟩

/-- One step of the end of a block: the call to one request contract runs and joins the body. -/
theorem request_step {env : BlockEnvironment TARGET_FORK} {body : BodyState}
    {lists : List ByteArray} {contract : RequestContract} {code : ByteArray} {store : U256 → U256}
    {out : SystemCallOutput} (codes : HasCodes (.ofBlock body.blockState))
    (holds : HoldsCode contract.address code (.ofBlock body.blockState)) (size : code.size ≠ 0)
    (call : systemCall env body.blockState contract.address .empty = .ok out)
    (he : out.error = none)
    (writes : WritesStorage contract.address store (.ofBlock body.blockState) out.postState) :
    ∃ after, readRequest env { body, requestLists := lists } contract = .ok after ∧
      HasCodes (.ofBlock after.body.blockState) ∧
      WritesStorage contract.address store (.ofBlock body.blockState)
        (.ofBlock after.body.blockState) := by
  obtain ⟨body', join, -, codes', writes'⟩ := join_writes codes call writes
  have checked := checkedSystemCall_eq_ok_iff.mpr ⟨⟨code, by
    rw [TransactionState.getAccountCode, holds.1]; exact holds.2, size⟩, call, he⟩
  refine ⟨{ body := body', requestLists := lists ++ requestList contract.requestType out.returnData },
    ?_, codes', writes'⟩
  rw [readRequest_unfold, checked]
  simp only [bind, Except.bind, join, Except.mapError, pure, Except.pure]

/-- **The end of a block, with both of its system calls.** (I-1)

EthLib's `readRequests` calls the contracts of EIP-7002 and EIP-7251, and no other. Both calls run to
their end, and the code and the storage of this contract stay as they were. No assumption about
callers or about hashes is needed, because EthLib proves which slots the two calls write. -/
theorem p_block_end (env : BlockEnvironment TARGET_FORK) (body : BodyState)
    (codes : HasCodes (.ofBlock body.blockState)) (hcode : SystemDeployed (.ofBlock body.blockState))
    (withdrawals : QueueReady WITHDRAWAL_REQUEST_CONTRACT.address WithdrawalRequests.CODE
      (.ofBlock body.blockState))
    (consolidations : QueueReady CONSOLIDATION_REQUEST_CONTRACT.address ConsolidationRequests.CODE
      (.ofBlock body.blockState)) :
    ∃ after, readRequests env body = .ok after ∧
      SystemDeployed (.ofBlock after.body.blockState) ∧
      SameStorage (.ofBlock body.blockState) (.ofBlock after.body.blockState) ∧
      ∀ blocks, ChainRun blocks body.blockState → ChainRun blocks after.body.blockState := by
  have load {address : Address} {code : ByteArray} {state : TransactionState}
      (h : HoldsCode address code state) : state.getAccountCode address = .ok code := by
    rw [TransactionState.getAccountCode, h.1]; exact h.2
  -- The call to the contract of EIP-7002.
  obtain ⟨out1, call1, he1, -, writes1⟩ := WithdrawalRequests.systemCall_dequeue (env := env)
    (data := .empty) (by decide) (load withdrawals.holds) withdrawals.bounded
  obtain ⟨⟨body1, lists1⟩, read1, codes1, writes1⟩ := request_step (lists := [])
    (contract := { requestType := .withdrawal, address := WITHDRAWAL_REQUEST_CONTRACT.address })
    codes withdrawals.holds WithdrawalRequests.WITHDRAWAL_REQUEST.size_ne_zero call1 he1 writes1
  -- The call to the contract of EIP-7251, whose queue the first call left alone.
  have kept : storageOf (.ofBlock body1.blockState) CONSOLIDATION_REQUEST_CONTRACT.address =
      storageOf (.ofBlock body.blockState) CONSOLIDATION_REQUEST_CONTRACT.address :=
    funext fun _ => writes1.2.1 _ _ (by decide +kernel)
  have holds1 := holds_of_writes writes1 consolidations.holds
  have bounded1 := consolidations.bounded
  rw [← kept] at bounded1
  obtain ⟨out2, call2, he2, -, writes2⟩ := ConsolidationRequests.systemCall_dequeue (env := env)
    (data := .empty) (by decide) (load holds1) bounded1
  obtain ⟨after, read2, -, writes2⟩ := request_step (lists := lists1)
    (contract := { requestType := .consolidation, address := CONSOLIDATION_REQUEST_CONTRACT.address })
    codes1 holds1 ConsolidationRequests.CONSOLIDATION_REQUEST.size_ne_zero call2 he2 writes2
  have deployed : SystemDeployed (.ofBlock after.body.blockState) :=
    holds_of_writes writes2 (holds_of_writes writes1 hcode)
  have same : SameStorage (.ofBlock body.blockState) (.ofBlock after.body.blockState) := fun slot =>
    (writes2.2.1 _ _ (by decide +kernel)).trans (writes1.2.1 _ _ (by decide +kernel))
  refine ⟨after, ?_, deployed, same, fun _ run => .other run deployed same⟩
  rw [readRequests_unfold, show requestContracts TARGET_FORK =
    [{ requestType := .withdrawal, address := WITHDRAWAL_REQUEST_CONTRACT.address },
      { requestType := .consolidation, address := CONSOLIDATION_REQUEST_CONTRACT.address }] from by
    decide +kernel]
  simp only [List.foldlM_cons, List.foldlM_nil, read1, read2, bind, Except.bind, pure, Except.pure]

end Eip4788BeaconRootVerify.Proofs.System.OtherCalls
