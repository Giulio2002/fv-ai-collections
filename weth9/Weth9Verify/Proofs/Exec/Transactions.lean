import EthLib.Execution.Proofs.Transactions.StorageInvariant
import Weth9Verify.Proofs.Exec.Invariants
import Weth9Verify.Proofs.Exec.World

/-!
# Any transaction, and every reachable state (`Weth9Verify.Proofs.Exec.Transactions`)

What a whole transaction does to WETH9, with its authorizations, its fees and refunds, and its
deletions. From this follows I-1 in every reachable state.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (Address U256 bind_ok_iff)
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.Transactions
open Weth9Verify.Evm
open Weth9Verify.Code.Weth9
open Weth9Verify.Spec.Weth9
open Weth9Verify.Spec.System

/-! ## Before the message -/

/-- WETH9 sends no transaction, because its account has code. -/
theorem sender_ne_WETH {chainId : UInt64} {env : BlockEnvironment TARGET_FORK} {used : BlockGas}
    {state : TransactionState} {tx : Transaction} {included : Included} (deployed : Deployed state)
    (h : checkInclusion chainId env used state tx = .ok included) : included.sender ≠ WETH := by
  intro same
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, code, read, eoa⟩ := checkInclusion_eq_ok_iff.mp h
  have hyp := codeHyp deployed
  rw [same] at read eoa
  rcases eoa with empty | ⟨-, valid⟩
  · exact hyp.hash_ne (deployed.1.symm.trans empty)
  · rw [deployed.1, deployed.2] at read
    cases read
    rw [hyp.not_valid] at valid
    cases valid

theorem recordAccountRead_sameWeth (state : TransactionState) (address : Address) :
    SameWeth state (state.recordAccountRead address) := ⟨rfl, fun _ => rfl⟩

/-- An authorization leaves WETH9 as it is, because an account with code accepts none. -/
theorem authorization_sameWeth {chainId : Nat} {done after : Delegations Nat}
    {auth : Authorization} (deployed : Deployed done.state)
    (h : applyAuthorization TARGET_FORK chainId done auth = .ok after) :
    SameWeth done.state after.state := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, -, -, ⟨-, rfl⟩ |
    ⟨accepts, paid, state, refund, pays, delegates, rfl⟩⟩
  · exact .refl _
  · exact recordAccountRead_sameWeth _ _
  · have hyp := codeHyp deployed
    have other : WETH ≠ authority := by
      rintro rfl
      rw [authorityAccepts_of_code (by rw [deployed.1]; exact deployed.2) hyp.size_ne
        hyp.not_valid] at accepts
      cases accepts
    rw [(state_payAuthorization pays).1] at delegates
    obtain ⟨coded, code, delegates⟩ := bind_ok_iff.mp delegates
    obtain ⟨bumped, nonce, delegates⟩ := bind_ok_iff.mp delegates
    cases delegates
    exact (recordAccountRead_sameWeth _ _).trans
      ((SameWeth.of_outside (TransactionState.sameOutside_setCode code) (by simpa using other)).trans
        (.of_outside (TransactionState.sameOutside_incrementNonce nonce) (by simpa using other)))

theorem authorizations_sameWeth {chainId : Nat} : ∀ {auths : List Authorization}
    {start done : Delegations Nat}, Deployed start.state →
      (∀ auth ∈ auths, ¬Collides CODE (delegationCode auth)) →
      auths.foldlM (applyAuthorization TARGET_FORK chainId) start = .ok done →
      SameWeth start.state done.state
  | [], _, _, _, _, h => by
    cases h
    exact .refl _
  | _ :: _, _, _, deployed, codes, h => by
    obtain ⟨next, first, h⟩ := bind_ok_iff.mp h
    have kept := (keepsAt_applyAuthorization (codeHyp deployed) first
      (codes _ List.mem_cons_self) deployed).1
    exact (authorization_sameWeth deployed first).trans
      (authorizations_sameWeth kept (fun auth mem => codes auth (.tail _ mem)) h)

section

variable {chainId : Nat} {message : Msg} {state : TransactionState} {substate : Substate}
  {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame TARGET_FORK Nat}

/-- The preparation of the first frame leaves WETH9 as it is. -/
theorem firstFrame_sameWeth (deployed : Deployed state)
    (codes : ∀ auth ∈ auths, ¬Collides CODE (delegationCode auth))
    (h : prepareFirstFrame (Meter := Nat) chainId message state substate auths paid = .ok first) :
    SameWeth state first.state :=
  prepareFirstFrame_state_of (P := SameWeth state) (.refl _)
    (fun _ applied => authorizations_sameWeth deployed codes applied)
    (fun _ _ same => same.trans (recordAccountRead_sameWeth _ _)) h

/-- The first frame of a transaction to WETH9 is an ordinary call. -/
theorem firstFrame_callsWeth (deployed : Deployed state)
    (codes : ∀ auth ∈ auths, ¬Collides CODE (delegationCode auth)) (target : TargetsWeth message)
    (h : prepareFirstFrame (Meter := Nat) chainId message state substate auths paid = .ok first) :
    CallsWeth first.message := by
  have hyp := codeHyp deployed
  obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps target.target h
  have applied : KeepsAt WETH CODE state run.done.state :=
    keepsAt_foldlM_applyAuthorization hyp codes run.doneOk
  have read : KeepsAt WETH CODE state run.read :=
    run.read_of (applied.trans (keepsAt_recordAccountRead _ _)) applied
  -- The frame runs the code that the account of WETH9 holds.
  have code : run.code = CODE := by
    have holds := ((read.trans (keepsAt_recordAccountRead _ WETH)) deployed).1
    have found := run.codeOk
    rw [holds.1, holds.2] at found
    exact (Except.ok.inj found).symm
  refine run.result_of (fun _ => ?_) fun delegate _ named => ?_
  · exact ⟨code, target.target, target.currentTarget, target.codeAddress, target.movesValue,
      target.precompiles, target.calldata⟩
  · rw [code, hyp.noDelegateAt] at named
    cases named

end

/-! ## The message -/

/-- What is known of the message of a transaction. -/
structure FromTransaction (message : Msg) : Prop where
  sender : message.caller ≠ WETH
  precompiles : message.txEnv.precompiles = some
  /-- A call runs at its recipient. -/
  recipient : ∀ target, message.target = some target → target = message.currentTarget
  /-- A creation names no account whose code runs. -/
  creates : message.target = none → message.codeAddress = none
  /-- A call to WETH9 is an ordinary one. -/
  ordinary : message.target = some WETH → TargetsWeth message

variable {users : List Address}

/-- Any call to WETH9 may be part of the run, and ether may be forced in. -/
abbrev AnyFlow (users : List Address) (s t : TransactionState) : Prop :=
  Flow users (fun _ => True) True 0 s t

/-- What the message of a transaction does to WETH9. -/
theorem message_flow (apart : SlotsApart users) {chainId : Nat} {message : Msg}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {output : CallOutput} (origin : FromTransaction message)
    (deployed : Deployed state) (solvent : Solvent users state)
    (fresh : WETH ∉ state.createdAccounts)
    (codes : ∀ auth ∈ auths, ¬Collides CODE (delegationCode auth))
    (all : CallAll (Meter := Nat) (Fine users (fun _ => True) True) chainId message state substate
      auths paid)
    (h : processMessageCall (Meter := Nat) chainId message state substate auths paid = .ok output) :
    Deployed output.state ∧ AnyFlow users state output.state ∧
      WETH ∉ output.state.createdAccounts := by
  rcases processMessageCall_ok_cases h with ⟨_, _, _, _, rfl⟩ | ⟨first, prepared, ended⟩
  · -- A halt before the first frame keeps the state, up to its reads.
    exact ⟨((KeepsAt.of_eq rfl (fun _ => rfl) rfl : KeepsAt WETH CODE state _) deployed).1,
      .of_same rfl rfl, fresh⟩
  have hyp := codeHyp deployed
  obtain ⟨keeps, runs, names⟩ := prepareFirstFrame_keepsAt hyp origin.recipient codes prepared
  obtain ⟨-, -, target, current⟩ := substate_prepareFirstFrame prepared
  have same := firstFrame_sameWeth deployed codes prepared
  have deployed₁ : Deployed first.state := (keeps deployed).1
  have fresh₁ : WETH ∉ first.state.createdAccounts := by
    rw [createdAccounts_prepareFirstFrame prepared]
    exact fresh
  -- The account of WETH9 has code, so the transaction does not create it.
  have coded : (first.state.getAccount WETH).codeHash ≠ EMPTY_CODE_HASH := by
    rw [deployed₁.1]
    exact hyp.hash_ne
  obtain ⟨⟨_, _, _, fields⟩, -, -⟩ := prepareFirstFrame_fields prepared
  have ready : Ready users first.message first.state 0 :=
    { deployed := deployed₁
      precompiles := by rw [fields]; exact origin.precompiles
      ordinary := fun here => by
        have called : message.target = some WETH := by
          cases goal : message.target with
          | none => exact absurd (target.trans goal) (runs deployed here).2
          | some address => rw [origin.recipient address goal, ← current, here]
        exact ⟨firstFrame_callsWeth deployed codes (origin.ordinary called) prepared,
          by rw [fields]; exact origin.sender⟩
      sender := .inl ⟨rfl, fun _ => by rw [fields]; exact origin.sender⟩
      solvent := by
        unfold Solvent at solvent
        rw [totalBalance_eq] at solvent ⊢
        rw [same.store, same.ether]
        exact solvent }
  have fine := all first prepared
  unfold FirstFrame.start at fine
  rw [target] at fine
  obtain ⟨calls, creations⟩ := every_message (E := fun _ => True) (X := True) apart first.message
  have before : AnyFlow users state first.state := .of_same same.store same.ether
  rcases ended with ⟨create, evm, _, run, rfl⟩ | ⟨_, call, evm, _, run, rfl⟩ <;>
    rw [state_ofFrame]
  · have away : first.message.currentTarget ≠ WETH := fun here =>
      absurd (target.trans create) (runs deployed here).2
    have guard : (first.state.getAccount first.message.currentTarget).nonce ≠ MAX_NONCE := by
      rw [prepareFirstFrame_create_nonce create prepared]
      decide
    rw [create] at fine
    obtain ⟨deployed₂, flows⟩ := creations _ _ _ _ (target.trans create)
      ((names create).trans (origin.creates create))
      ((processMessage_runBurns first.message.gas).2 _ _ _ _ _ rfl _ run) ready fine
    refine ⟨deployed₂, before.trans flows, fun mem => ?_⟩
    rcases (createsFresh_processCreateMessage guard run).fresh WETH mem fresh₁ with empty | here
    · exact coded empty.2
    · exact away here.symm
  · rw [call] at fine
    obtain ⟨deployed₂, flows⟩ := calls _ _ _ _ 0
      ((processMessage_runBurns first.message.gas).1 _ _ _ _ _ rfl _ run) ready fine
    refine ⟨deployed₂, before.trans (flows (.inl rfl)), fun mem => ?_⟩
    rcases (createsFresh_processMessage run).fresh WETH mem fresh₁ with empty | none
    · exact coded empty.2
    · exact none.elim

/-! ## The transaction -/

/-- The message of a transaction to or from any other account. -/
theorem fromTransaction {env : BlockEnvironment TARGET_FORK} {txEnv : TransactionEnvironment TARGET_FORK}
    {sender target : Address} {nonce gas reservoir : Nat} {tx : Transaction} {message : Msg}
    (plain : txEnv.precompiles = some) (other : sender ≠ WETH) (size : tx.data.size < 2 ^ 256)
    (named : messageTarget sender nonce tx = .ok target)
    (h : transactionMessage env txEnv sender target gas tx = .ok message) :
    FromTransaction { message with reservoir := reservoir } where
  sender := by
    show message.caller ≠ WETH
    rw [caller_transactionMessage h]
    exact other
  precompiles := by
    show message.txEnv.precompiles = some
    rw [txEnv_transactionMessage h]
    exact plain
  recipient := recipient_of_transactionMessage (message := message) named h
  creates := codeAddress_transactionMessage (message := message) h
  ordinary := fun called => by
    have current := recipient_of_transactionMessage (message := message) named h WETH called
    have call : tx.to = some WETH := (target_transactionMessage h).1.symm.trans called
    unfold transactionMessage at h
    rw [call] at h
    cases h
    exact ⟨rfl, current.symm, rfl, rfl, plain, size⟩

/-- What a transaction does to WETH9: the same as a call, and fees may raise its balance. -/
theorem transaction_flow (apart : SlotsApart users) {env : BlockEnvironment TARGET_FORK}
    {block : BlockState} {used : BlockGas} {tx : Transaction} {included : Included}
    {out : TransactionOutput} (deployed : Deployed (.ofBlock block))
    (solvent : Solvent users (.ofBlock block))
    (inclusion : checkInclusion env.chainId env used (.ofBlock block) tx = .ok included)
    (size : tx.data.size < 2 ^ 256) (h : processTransaction env block included tx = .ok out)
    (codes : TransactionApart CODE env block included tx out)
    (within : TransactionAll Nat (KnownUsers users) env block included tx out) :
    Deployed out.state ∧ AnyFlow users (.ofBlock block) out.state := by
  have hyp := codeHyp deployed
  have other := sender_ne_WETH deployed inclusion
  have early : TARGET_FORK < .glamsterdam := by decide
  obtain ⟨delegations, outputs⟩ := codes.1 early
  rw [processTransaction_of_lt_glamsterdam early] at h
  obtain ⟨target, bought, message, output, settled, run⟩ := runTransaction_eq_ok h
  obtain ⟨target', bought', message', output', settled', named, buys, sends, calls, settles, deletes,
    outside⟩ := runTransaction_deletes_created (by decide) h
  obtain rfl : target' = target := Except.ok.inj (named.symm.trans run.1)
  obtain rfl : bought' = bought := Except.ok.inj (buys.symm.trans run.2.1)
  obtain rfl : message' = message := Except.ok.inj (sends.symm.trans run.2.2.1)
  -- The purchase of gas changes only the sender.
  have same₁ : SameWeth (.ofBlock block) bought' :=
    .of_outside (sameOutside_buyGas buys) (by simpa using Ne.symm other)
  have deployed₁ : Deployed bought' := (keepsAt_buyGas hyp buys deployed).1
  have fresh : WETH ∉ bought'.createdAccounts := by
    obtain ⟨mid, nonce, fee⟩ := bind_ok_iff.mp buys
    rw [TransactionState.createdAccounts_modifyState fee,
      TransactionState.createdAccounts_modifyState nonce]
    simp [TransactionState.ofBlock]
  obtain ⟨deployed₂, flows, fresh₂⟩ := message_flow apart
    (fromTransaction rfl other size named sends) deployed₁
    (by
      unfold Solvent at solvent ⊢
      rw [totalBalance_eq] at solvent ⊢
      rw [same₁.store, same₁.ether]
      exact solvent)
    fresh delegations
    (fun first prepared evm hits =>
      { users := within run first prepared evm hits
        code := outputs run first prepared evm hits
        calls := fun _ => trivial
        forces := fun _ => trivial }) calls
  -- The settlement of gas only adds to balances.
  have deployed₃ : KeepsAt WETH CODE output'.state settled' := keepsAt_settleGas hyp settles
  obtain ⟨-, -, -, paid, -⟩ := settleGas_accounts settles WETH
  have settlement : AnyFlow users output'.state settled' :=
    .of_store (funext fun slot => congrFun (deployed₃ deployed₂).2 _)
      (by
        show (output'.state.getAccount WETH).balance.toNat ≤ (settled'.getAccount WETH).balance.toNat
        omega)
      fun calm => absurd trivial calm
  -- The deletions change only accounts that the transaction created.
  have same₃ : SameWeth settled' out.state := .of_outside outside (by
    rw [Std.ExtTreeSet.mem_toList, createdAccounts_settleGas settles]
    exact fresh₂)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [same₃.account]
    exact (deployed₃ deployed₂).1.1
  · exact (getCode_deleteAccounts deletes _).trans (deployed₃ deployed₂).1.2
  · exact (((Flow.of_same same₁.store same₁.ether).trans flows).trans settlement).trans
      (.of_same same₃.store same₃.ether)

/-! ## Every reachable state -/

/-- What I-1 says of a state in full. -/
def Sound (users : List Address) (state : TransactionState) : Prop :=
  SystemDeployed state ∧ Solvent users state ∧ CoversLedger users state ∧ MetadataIntact state

theorem Sound.after {E : Frame → Prop} {X : Prop} {s t : TransactionState} (h : Sound users s)
    (apart : SlotsApart users) (deployed : Deployed t) (flows : Flow users E X 0 s t) :
    Sound users t := by
  obtain ⟨-, solvent, covers, metadata⟩ := h
  -- No entry of the ledger is in a slot of the metadata.
  have kept : ∀ slot ∈ METADATA_SLOTS, storeOf t slot = storeOf s slot := fun slot mem =>
    flows.ledger.confined slot fun entry known same => apart.metadata entry known (same ▸ mem)
  refine ⟨deployed, flows.solvent ?_, fun slot other free => ?_,
    ⟨?_, ?_, ?_⟩⟩
  · unfold Solvent at solvent
    omega
  · exact (flows.ledger.confined slot free).trans (covers slot other free)
  · exact (kept _ (by simp [METADATA_SLOTS])).trans metadata.name
  · exact (kept _ (by simp [METADATA_SLOTS])).trans metadata.symbol
  · exact (kept _ (by simp [METADATA_SLOTS])).trans metadata.decimals

/-- **I-1**, in full: `S ≤ B` in every reachable state, and nothing is stored outside the metadata and
the entries of `users`. -/
theorem i1_solvency_reachable_holds : i1_solvency_reachable := by
  intro users state apart h
  show Sound users state
  induction h with
  | deployment fresh =>
    exact ⟨fresh.1, (i1_base_case_holds.2 _ _ apart fresh).2, fun slot other _ => fresh.2.2 slot other,
      fresh.2.1⟩
  | message _ outside within ends sound =>
    have h := run_flows ⟨sound.1, sound.2.1, outside, apart, within⟩ ends
    exact sound.after apart h.deployed h.flows
  | transaction _ inclusion size h codes within sound =>
    obtain ⟨deployed, flows⟩ := transaction_flow apart sound.1 sound.2.1 inclusion size h codes within
    exact sound.after apart deployed flows
  | protocol _ step sound =>
    exact sound.after apart step.code
      (Flow.of_store (E := fun _ => True) (X := True) step.storage step.ether
        fun calm => absurd trivial calm)

end Weth9Verify.Proofs.Exec
