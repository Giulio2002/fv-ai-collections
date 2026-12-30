import Eip2935BlockHashVerify.Proofs.Findings
import Eip2935BlockHashVerify.Proofs.Transactions
import EthLib.Execution.Proofs.Blocks.SystemCall.HistoryTransition

/-!
# The contract on a real chain

`Spec/System.lean` describes the chain by `History`, a sequence of steps in which the start-of-block
call is one step and everything else either leaves the contract alone or is a user transaction. This
file uses EthLib's own state transition instead. It proves that every call to the contract in an
accepted block returns the hash of the block that it asks for.

EthLib's `HistoryBlock` states what is assumed of each block. Its fork has the start-of-block call and
one gas counter, and its number fits a word. Nothing else writes to the contract as `SYSTEM_ADDRESS`.
No frame outputs, and no authorization sets, other bytes with the hash of the pinned code. EthLib's
`opening_of_reaches` gives the storage after the start-of-block call. The missing part is that the
account keeps the pinned code under its hash, which EthLib proves but does not export.
-/

set_option autoImplicit false

namespace Eip2935BlockHashVerify.Proofs.Chain
open EthLib.Base (Fork U256 Address Hash32 FoldVisits)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (BlockState State TransactionState)
open EthLib.Execution.Transactions
open EthLib.Execution.Blocks
open EthLib.Execution.Blocks.HistoryStorage (HistoryBlock Installed NoSystemWrite NoSystemWriteCall
  NoOtherSystemWrite ParentHashOn blockStart opening_of_reaches framesKeepCode_of_noSystemWrite
  systemCall_set codeHyp_CODE)

/-! ## The contract stays installed -/

section
variable {fork : Fork} {chain : BlockChain} {block : Block fork Transaction}

/-- The account holds the code. Its storage is free. -/
abbrev Holds (state : TransactionState) : Prop :=
  GoodAt HISTORY_STORAGE_ADDRESS HistoryStorage.CODE (fun _ => True) state

theorem frames (active : .pectra ≤ fork) :
    FramesKeepCodeOn HISTORY_STORAGE_ADDRESS HistoryStorage.CODE fork Nat (fun _ => True)
      (fun e => ¬Collides HistoryStorage.CODE e.output ∧ NoSystemWrite e) :=
  framesKeepCode_of_noSystemWrite (Nat.le_trans (by decide) active) (fun _ he => he.2)

/-- A system call to another contract keeps the code. -/
theorem holds_systemCall (active : .pectra ≤ fork) (counter : fork < .glamsterdam)
    {env : BlockEnvironment fork} {b : BlockState} {target : Address} {data : ByteArray}
    {out : SystemCallOutput} (call : systemCall env b target data = .ok out)
    (apart : SystemCallApart HistoryStorage.CODE env b target data)
    (only : NoSystemWriteCall env b target data) (good : Holds (.ofBlock b)) : Holds out.postState :=
  goodAt_systemCall_of_all counter codeHyp_CODE (frames active) call apart only good

/-- A transaction keeps the code. -/
theorem holds_transaction (active : .pectra ≤ fork) (counter : fork < .glamsterdam)
    {env : BlockEnvironment fork} {b : BlockState} {included : Included} {tx : Transaction}
    {out : TransactionOutput} (run : processTransaction env b included tx = .ok out)
    (apart : TransactionApart HistoryStorage.CODE env b included tx out)
    (only : TransactionAll Nat NoSystemWrite env b included tx out) (good : Holds (.ofBlock b)) :
    Holds out.state :=
  goodAt_processTransaction_of_all (Nat.le_trans (by decide) active) counter codeHyp_CODE
    (frames active) run apart only good

/-- The two system calls at the start of a block keep the code. -/
theorem holds_started (adm : HistoryBlock chain fork block) (positive : 1 ≤ block.header.number)
    (code : Installed chain.state) {hashes : List Hash32}
    (recent : recentHashes chain.recent = .ok hashes) {body : BodyState}
    (started : startSystemCalls (blockEnvironment chain.config hashes block.header)
      block.header.parentHash (.init (blockStart chain.state)) = .ok body) :
    Holds (.ofBlock body.blockState) := by
  have dencun : .dencun ≤ fork := Nat.le_trans (by decide) adm.active
  have dao : daoTransfer chain.config fork block.header.number (blockStart chain.state) =
      .ok (blockStart chain.state) := daoTransfer_of_paris_le (Nat.le_trans (by decide) dencun)
  obtain ⟨mid, beacon, -, history, -⟩ := startSystemCalls_eq_ok started
  obtain ⟨out, call, join⟩ := beacon dencun
  have before : Holds (.ofBlock mid.blockState) :=
    goodAt_joinCall (holds_systemCall adm.active adm.counter call
      ((adm.apart hashes recent _ dao).1 dencun) ((adm.only hashes recent _ dao).1 dencun)
      ⟨code, trivial⟩) join
  obtain ⟨result, ran, joined⟩ := history adm.active
  obtain ⟨actual, success, -, -, writes⟩ := systemCall_set
    (env := blockEnvironment chain.config hashes block.header)
    (data := ⟨block.header.parentHash.toArray⟩) adm.active
    (by rw [TransactionState.getAccountCode, before.1.1]; exact before.1.2) positive adm.fits
  obtain rfl : actual = result := Except.ok.inj (success.symm.trans ran)
  refine goodAt_joinCall ⟨⟨?_, (writes.2.2.2 _).trans before.1.2⟩, trivial⟩ joined
  simp only [TransactionState.getAccount, writes.2.2.1]
  exact before.1.1

variable {checkSeal : Bool} {post : State}

/-- An accepted block keeps the contract installed, at its end and before each of its transactions. -/
theorem holds_transition (adm : HistoryBlock chain fork block) (code : Installed chain.state)
    (tr : stateTransition chain block checkSeal = .ok post) :
    Installed post ∧ ∀ hashes, recentHashes chain.recent = .ok hashes → ∀ body,
      startSystemCalls (blockEnvironment chain.config hashes block.header)
        block.header.parentHash (.init (blockStart chain.state)) = .ok body →
      ∀ before item, FoldVisits (fun before (tx, index) => applyTransaction
          (blockEnvironment chain.config hashes block.header) index before tx)
        { body := body, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := [],
          transactionResults := [] } block.transactions.zipIdx before item →
        Holds (.ofBlock before.body.blockState) := by
  obtain ⟨-, checks, hashes, output, _, recent, ran, -, -, rfl⟩ := stateTransition_eq_ok tr
  obtain ⟨_, -, number, -⟩ := checkBlock_link checks
  obtain ⟨run, rfl⟩ := applyBody_steps ran
  have opening := run.startedOk
  have same : run.transferred = blockStart chain.state := Except.ok.inj
    (run.transferredOk.symm.trans (daoTransfer_of_paris_le (Nat.le_trans (by decide) adm.active)))
  rw [same] at opening
  have good := holds_started adm (by omega) code recent opening
  constructor
  · exact (goodAt_applyChanges (run.goodAt_of_started codeHyp_CODE (adm.apart hashes recent)
      (adm.only hashes recent)
      (fun h call apart only => holds_systemCall adm.active adm.counter call apart only h)
      (holds_transaction adm.active adm.counter) good)).1
  · intro hashes' recent' body started before item visits
    obtain rfl := Except.ok.inj (recent.symm.trans recent')
    obtain rfl := Except.ok.inj (opening.symm.trans started)
    exact run.goodAt_before_transaction (adm.apart hashes recent) (adm.only hashes recent)
      (holds_transaction adm.active adm.counter) good visits

/-- Accepted blocks keep the contract installed. -/
theorem installed_of_reaches {start : BlockChain} (run : start.Reaches HistoryBlock chain)
    (code : Installed start.state) : Installed chain.state :=
  run.invariant (P := Installed) (fun adm tr pre => (holds_transition adm pre tr).1) code

/-! ## The hash of a block of the chain -/

/-- The parent hash that block `n + 1` names is the hash of block `n`, the last block of the chain
when block `n + 1` was added. -/
theorem hash_of_parentHashOn {start : BlockChain} {n : Nat} {hash : Hash32}
    {allowed : BlockChain → (f : Fork) → Block f Transaction → Prop}
    (run : start.Reaches allowed chain) (tr : stateTransition chain block checkSeal = .ok post)
    (named : ParentHashOn allowed start chain block n hash) :
    ∃ c last, start.Reaches allowed c ∧ c.Reaches allowed chain ∧ c.recent.getLast? = some last ∧
      last.header.number = n ∧ last.header.hash = .ok hash := by
  rcases named with ⟨number, rfl⟩ | ⟨c, f, b, check, s, before, adm, step, after, number, rfl⟩
  · obtain ⟨steps, -⟩ := stateTransition_steps tr
    obtain ⟨last, hlast, hnumber, hhash⟩ := checkBlock_link steps.checksOk
    exact ⟨chain, last, run, .refl _, hlast, by omega, hhash⟩
  · obtain ⟨steps, -⟩ := stateTransition_steps step
    obtain ⟨last, hlast, hnumber, hhash⟩ := checkBlock_link steps.checksOk
    exact ⟨c, last, before, .step adm check step after, hlast, by omega, hhash⟩

/-- An accepted transaction has less than `2 ^ 256` bytes of data, because it pays for each byte. -/
theorem size_of_included {chainId : UInt64} {env : BlockEnvironment fork} {used : BlockGas}
    {state : TransactionState} {tx : Transaction} {included : Included} (h : .istanbul ≤ fork)
    (inc : checkInclusion chainId env used state tx = .ok included) : tx.data.size < 2 ^ 256 := by
  obtain ⟨-, covers, -⟩ := validateTransaction_eq_ok_iff.mp (checkInclusion_validateTransaction inc)
  have h1 := intrinsicGas_le_minimumGas fork included.sender tx
  have h2 := size_le_calldataTokens tx.data
  have h3 := dataCost_eq_calldataTokens h tx.data
  have h4 := tx.gas.isLt
  rw [intrinsicGas_eq] at h1
  simp only [GasCosts.TX_DATA_TOKEN_STANDARD] at h3
  omega

end

/-! ## I-2 on the chain -/

section
open Eip2935BlockHashVerify.Evm
open Eip2935BlockHashVerify.Code.Eip2935BlockHash
open Eip2935BlockHashVerify.Spec.Eip2935BlockHash hiding Ends
open Eip2935BlockHashVerify.Spec.System
open Eip2935BlockHashVerify.Proofs.Eip2935BlockHash Eip2935BlockHashVerify.Proofs.System

variable {start chain : BlockChain} {parent : RecentBlock} {block : Block TARGET_FORK Transaction}
  {checkSeal : Bool} {post : State}

/-- **I-2 for every call in an accepted block.** -/
theorem correct_answers_on_chain (ok : HistoryOk start)
    (first : start.recent.getLast? = some parent)
    (deployed : SystemDeployed (.ofBlock (blockStart start.state)))
    (run : start.Reaches HistoryBlock chain) (adm : HistoryBlock chain TARGET_FORK block)
    (tr : stateTransition chain block checkSeal = .ok post) :
    ∀ hashes, recentHashes chain.recent = .ok hashes →
      let env := blockEnvironment chain.config hashes block.header
      BodyChecks chain.config env block (blockStart chain.state) (fun _ _ _ => True)
        (fun _ _ _ => True) (TransactionAll Nat (fun frame => ∀ msg state sub gas,
          frame = startFrame msg state sub gas → msg.currentTarget = DEPLOYED_ADDRESS →
          parent.header.number ≤ queried msg.calldata →
          Eip2935BlockHashVerify.Spec.Eip2935BlockHash.Ends msg state sub gas fun evm =>
            evm.error = none → ∃ c last hash, start.Reaches HistoryBlock c ∧
              c.Reaches HistoryBlock chain ∧ c.recent.getLast? = some last ∧
              last.header.number = queried msg.calldata ∧ last.header.hash = .ok hash ∧
              evm.output = hashBytes hash) env) := by
  intro hashes recent env state dao
  obtain rfl : blockStart chain.state = state :=
    Except.ok.inj ((daoTransfer_of_paris_le (by decide)).symm.trans dao)
  refine ⟨fun _ => trivial, fun _ _ _ _ => trivial, fun body started =>
    ⟨?_, fun _ _ _ _ _ _ _ _ _ => trivial⟩⟩
  intro before item visits included out inc ran
  have code : Installed start.state := by
    unfold Installed; rw [← code_bridge]; exact deployed
  obtain ⟨hashes', body', opening⟩ := opening_of_reaches ok first code run adm tr
  obtain rfl := Except.ok.inj (recent.symm.trans opening.recent)
  obtain rfl := Except.ok.inj (started.symm.trans opening.started)
  -- The transaction starts from a block state with the pinned code.
  have holds := (holds_transition adm (installed_of_reaches run code) tr).2 hashes recent body started
    before item visits
  have here : SystemDeployed (.ofBlock before.block) := by
    have := holds.1; rwa [← code_bridge] at this
  obtain ⟨apart, -⟩ := (adm.apart hashes recent _ dao).2.2 body started
  obtain ⟨only, -⟩ := (adm.only hashes recent _ dao).2.2 body started
  have hapart := apart before item visits included out inc ran
  rw [← code_bridge] at hapart
  intro _ _ _ _ _ txRun firstFrame hfirst frame hreached msg state sub gas hframe hat hm
  obtain ⟨hcontract, shows, hblock⟩ := Transactions.calls_see_contract (env := env) adm.fits
    (size_of_included (by decide) inc) here (only before item visits included out inc ran) hapart
    txRun firstFrame hfirst frame hreached msg state sub gas hframe hat
  have number : msg.blockEnv.number = block.header.number := by rw [hblock]; rfl
  by_cases hc : msg.caller = SYSTEM_ADDRESS
  · -- A call by `SYSTEM_ADDRESS` is static here, so it fails.
    have write := only before item visits included out inc ran txRun firstFrame hfirst frame hreached
    rw [hframe] at write
    have hstatic : msg.isStatic = true := Bool.eq_true_of_not_eq_false (write hat hc)
    exact Spec.consequence (Findings.static_submit_fails hcontract hc hstatic) (fun _ h => h)
      fun _ h herr => absurd herr h.1
  refine Spec.consequence (f2_read_sound msg state sub gas hcontract
    (by rw [number]; exact opening.positive) hc) (fun _ h => h) ?_
  intro evm h herr
  obtain ⟨⟨-, low, high⟩, output⟩ := h.1 herr
  rw [number] at low high
  have positive := opening.positive
  obtain ⟨hash, word, -, named⟩ := opening.written (queried msg.calldata) hm (by omega)
    (by simp only [N] at low; simp only [HistoryStorage.HISTORY_SERVE_WINDOW]; omega)
  obtain ⟨c, last, h1, h2, h3, h4, h5⟩ := hash_of_parentHashOn run tr named
  refine ⟨c, last, hash, h1, h2, h3, h4, h5, output.trans ?_⟩
  have same := congrFun (opening.transactions before item visits).storage
    (slotOf (queried msg.calldata))
  rw [answer, shows.2, ← (hashBytes_spec hash).2]
  exact congrArg wordBytes (same.trans word)

end

end Eip2935BlockHashVerify.Proofs.Chain
