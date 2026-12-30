import Eip2935BlockHashVerify.Spec.System
import Eip2935BlockHashVerify.Proofs.Dispatch
import Eip2935BlockHashVerify.Proofs.Eip2935BlockHash
import EthLib.Execution.Proofs.Blocks.StorageInvariant
import EthLib.Execution.Proofs.Blocks.SystemCall.HistoryRing

set_option autoImplicit false

namespace Eip2935BlockHashVerify.Proofs.System
open EthLib.Base (Fork U256 Address Bytes32 Hash32)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.State.TransactionState (getStorage_incorporateTxIntoBlock
  getAccount_ofBlock_incorporateTxIntoBlock getAccountOptional_ofBlock_incorporateTxIntoBlock
  getCode_incorporateTxIntoBlock readsAs_restoreTxState)
open EthLib.Execution.Blocks (systemCall SYSTEM_TRANSACTION_GAS)
open EthLib.Execution.Blocks.SystemContract (systemCall_of_spec)
open EthLib.Execution.Transactions (Included Transaction TransactionAll TransactionApart
  TransactionOutput processTransaction)
open GasCosts
open Eip2935BlockHashVerify.Evm
open Eip2935BlockHashVerify.Code.Eip2935BlockHash
open Eip2935BlockHashVerify.Spec.Eip2935BlockHash hiding Ends
open Eip2935BlockHashVerify.Spec.System

open Eip2935BlockHashVerify.Proofs.Eip2935BlockHash

/-- The pinned code is the code about which EthLib proves its own theorems. -/
theorem code_bridge : CODE = EthLib.Execution.Blocks.HistoryStorage.CODE := by
  rw [CODE_eq, EthLib.Execution.Blocks.HistoryStorage.CODE]
  congr 1

theorem codeHyp : CodeHyp CODE := code_bridge ▸ EthLib.Execution.Blocks.HistoryStorage.codeHyp_CODE

theorem noPrecompile : Precompiles.addedAt DEPLOYED_ADDRESS.toU256.toNat = none :=
  EthLib.Execution.Blocks.HistoryStorage.addedAt_HISTORY_STORAGE_ADDRESS

theorem getAccountCode_of_deployed {s : TransactionState} (h : SystemDeployed s) :
    s.getAccountCode DEPLOYED_ADDRESS = .ok CODE := by
  unfold TransactionState.getAccountCode; rw [h.1]; exact h.2

/-! ### The block state after a transaction or a system call shows its final state -/

theorem deployed_incorporate {s : TransactionState} (h : SystemDeployed s) :
    SystemDeployed (.ofBlock s.incorporateTxIntoBlock.blockState) := by
  refine ⟨?_, ?_⟩
  · rw [getAccount_ofBlock_incorporateTxIntoBlock]; exact h.1
  · exact (getCode_incorporateTxIntoBlock s _).trans h.2

theorem storage_incorporate (s : TransactionState) (a : Address) (k : Bytes32) :
    (TransactionState.ofBlock s.incorporateTxIntoBlock.blockState).getStorage a k = s.getStorage a k :=
  getStorage_incorporateTxIntoBlock s a k

/-! ### F-1, as the protocol runs it -/

theorem f1_protocol_call : Eip2935BlockHashVerify.Spec.System.f1_protocol_call := by
  intro env block parentHash hdep h1 h2
  obtain ⟨out, hrun, herr, hret, hw⟩ := systemCall_of_spec (fork := TARGET_FORK) (env := env)
    (data := hashBytes parentHash) (code := CODE)
    (Q := fun S post ret => ret = .empty ∧ WritesStorage DEPLOYED_ADDRESS
      (afterSubmit env.number (calldataHead (hashBytes parentHash)) (contractStorage S)) S post)
    (by decide) (fun h => absurd h (by decide)) (getAccountCode_of_deployed hdep) codeHyp.size_ne
    noPrecompile codeHyp.noDelegate (by
      intro message state substate hcaller htarget hstatic henv hdata hgas hacc _
      subst henv
      rw [← hdata]
      have hcost := sstorePrice_le message state substate
      refine submit_ends hcaller h2 (fun _ => htarget ▸ hacc) ?_ ?_ ?_
      · intro evm _ h; rw [hgas, SYSTEM_TRANSACTION_GAS] at h; omega
      · rintro evm - (h | h)
        · rw [hstatic] at h; cases h
        · rw [hgas, SYSTEM_TRANSACTION_GAS] at h; omega
      · intro evm state' refund hset _ _ h
        have := submitted_of_write (sub := substate) h1 h2 htarget hset h
        exact ⟨this.1.1, this.1.2, this.2.1⟩)
  refine ⟨out, hrun, herr, hret, ?_⟩
  rw [(hashBytes_spec parentHash).1] at hw
  exact ⟨fun slot => (storage_incorporate _ _ _).trans (hw.1 slot),
    fun other key hne => (storage_incorporate _ _ _).trans (hw.2.1 other key hne),
    fun other => (getAccountOptional_ofBlock_incorporateTxIntoBlock _ _).trans (hw.2.2.1 other),
    fun c => (getCode_incorporateTxIntoBlock _ _).trans (hw.2.2.2 c)⟩

/-! ### F-2, as another contract observes it -/

theorem f2_external_read : Eip2935BlockHashVerify.Spec.System.f2_external_read := by
  intro msg state sub ⟨hframe, hc, hvalue, haddr, hpre⟩ h1 _
  obtain ⟨hcode, htarget, _, hnum, hsize⟩ := hframe
  have hcost := readCost_bounds msg sub
  -- The three ends of a read, before the rollback.
  let Q : Evm TARGET_FORK Nat → Prop := fun evm =>
    ReadOnly state sub evm ∧
      ((Accepted msg.blockEnv.number msg.calldata ∧ ReturnsWord (answer state msg.calldata) evm) ∨
        (Rejected msg.blockEnv.number msg.calldata ∧ evm.error = some .revert ∧ evm.output = .empty) ∨
        (msg.gas < READ_GAS ∧ evm.error ≠ none ∧ evm.output = .empty)) ∧
      (evm.error ≠ none → evm.state.blockState = state.blockState)
  have hspec : Spec TARGET_FORK (At CODE msg 0 [] .empty msg.gas state sub .empty) Q := by
    refine read_ends hc hnum ?_ ?_ ?_ ?_ ?_ ?_
    · rintro evm ⟨e, -, -, he, ho, -, hs, hsub⟩ hg
      refine ⟨⟨hs ▸ .refl _, by rw [hsub], by rw [hsub], by rw [hsub], by rw [hsub], by rw [hsub]⟩,
        .inr (.inr ⟨by change _ < 21000; omega, by simp [he], ho⟩), fun _ => by rw [hs]⟩
    · rintro evm ⟨e, -, -, he, ho, -, hs, hsub⟩ hg
      refine ⟨⟨hs ▸ (TransactionState.ReadsAs.refl _).recordStorageRead _ _, by rw [hsub]; rfl,
        by rw [hsub]; rfl, by rw [hsub]; rfl, by rw [hsub]; rfl, by rw [hsub]; rfl⟩,
        .inr (.inr ⟨by change _ < 21000; omega, by simp [he], ho⟩), fun _ => by rw [hs]; rfl⟩
    · rintro hne evm ⟨-, he, ho, -, hs, hsub⟩
      refine ⟨⟨hs ▸ .refl _, by rw [hsub], by rw [hsub], by rw [hsub], by rw [hsub], by rw [hsub]⟩,
        .inr (.inl ⟨.inl fun e => hne ((size_word hsize).2 e), he, ho⟩), fun _ => by rw [hs]⟩
    · rintro - hne evm ⟨-, he, ho, -, hs, hsub⟩
      refine ⟨⟨hs ▸ .refl _, by rw [hsub], by rw [hsub], by rw [hsub], by rw [hsub], by rw [hsub]⟩,
        .inr (.inl ⟨.inr (.inl ?_), he, ho⟩), fun _ => by rw [hs]⟩
      have := (high_word (loadWord msg.calldata 0 32) h1 hnum).not.1 hne
      simp only [queried, calldataHead]; omega
    · rintro - hg hne evm ⟨-, he, ho, -, hs, hsub⟩
      refine ⟨⟨hs ▸ .refl _, by rw [hsub], by rw [hsub], by rw [hsub], by rw [hsub], by rw [hsub]⟩,
        .inr (.inl ⟨.inr (.inr ?_), he, ho⟩), fun _ => by rw [hs]⟩
      have hle := (high_word (loadWord msg.calldata 0 32) h1 hnum).1 hg
      have := (old_word (by omega) hnum).not.1 hne
      simp only [queried, calldataHead, N]; omega
    · rintro hs32 hg ho evm s hr - ⟨-, he, hout, -, hs, hsub⟩
      refine ⟨⟨hs ▸ hr, by rw [hsub]; rfl, by rw [hsub]; rfl, by rw [hsub]; rfl, by rw [hsub]; rfl,
        by rw [hsub]; rfl⟩, .inl ⟨⟨(size_word hsize).1 hs32, ?_, ?_⟩, he, ?_⟩, fun h => by simp [he] at h⟩
      · have hle := (high_word (loadWord msg.calldata 0 32) h1 hnum).1 hg
        have := (old_word (by omega) hnum).1 ho
        simp only [queried, calldataHead, N]; omega
      · exact (high_word (loadWord msg.calldata 0 32) h1 hnum).1 hg
      · rw [hout, slot_word, htarget]; rfl
  -- The message runs that frame, and rolls the state back when it failed.
  obtain ⟨stopped, ⟨hro, hends, hblock⟩, hrun⟩ := processMessage_of_spec (message := msg)
    (state := state) (substate := sub) hspec (by simp [hvalue])
    (by simp [precompileAddress, haddr, hpre, Precompiles.isPrecompile, noPrecompile])
    (by
      rw [show startState TARGET_FORK msg state = state from
        ite_eq_right (show ¬TARGET_FORK < .paris by decide)]
      exact at_start hcode)
  obtain ⟨ended, hended, he⟩ := EthLib.Base.map_ok_iff.mp hrun
  refine ⟨ended, hended, ?_⟩
  rw [he]
  cases herr : stopped.error with
  | none => rw [rollbackOnError_of_error_eq_none herr]; exact ⟨hro, hends⟩
  | some e =>
    have hback : rollbackOnError state stopped = { stopped with
        state := stopped.state.restoreTxState state
        gas := if stopped.error = some .revert then GasMeter.rollback stopped.gas else stopped.gas } := by
      simp [rollbackOnError, herr]
    rw [hback]
    exact ⟨⟨readsAs_restoreTxState (hblock (by simp [herr])), hro.2⟩, hends⟩

/-! ### I-1, for whole transactions -/

theorem i1_transactions_cannot_write : Eip2935BlockHashVerify.Spec.System.i1_transactions_cannot_write := by
  intro env block included tx out hdep ⟨hrun, hall, hapart⟩
  have frames : FramesKeepCodeOn DEPLOYED_ADDRESS CODE TARGET_FORK Nat
      (fun read => ∀ slot : U256, read (U256.toBeBytes slot) = contractStorage (.ofBlock block) slot)
      (fun e => ¬Collides CODE e.output ∧ (e.message.currentTarget = DEPLOYED_ADDRESS →
        e.message.caller ≠ SYSTEM_ADDRESS)) := by
    rw [code_bridge]
    exact EthLib.Execution.Blocks.HistoryStorage.framesKeepCode_of_noSystemWrite (by decide)
      (fun e he hat hcaller => absurd hcaller (he.2 hat))
  have good := EthLib.Execution.Blocks.goodAt_processTransaction_of_all (by decide) (by decide)
    codeHyp frames hrun hapart hall ⟨hdep, fun _ => rfl⟩
  exact ⟨deployed_incorporate good.1, fun slot => (storage_incorporate _ _ _).trans (good.2 slot)⟩



section
/-! ### Histories -/

variable {hashOf : Nat → Hash32} {m b : Nat} {start : U256 → U256} {block : BlockState}

theorem history_le (h : History hashOf m start b block) : m ≤ b := by
  induction h with
  | start => exact Nat.le_refl _
  | submit _ _ _ _ ih => omega
  | transaction _ _ _ ih => exact ih
  | elsewhere _ _ ih => exact ih

theorem ring_start (hashOf : Nat → Hash32) (m : Nat) (start : U256 → U256) :
    ring hashOf m start m = start := by
  cases m with
  | zero => rfl
  | succ m => rw [ring, ite_eq_right (by omega)]

theorem deployed_of_writes {f : U256 → U256} {s s' : TransactionState} (h : SystemDeployed s)
    (hw : WritesStorage DEPLOYED_ADDRESS f s s') : SystemDeployed s' :=
  ⟨by unfold TransactionState.getAccount; rw [hw.2.2.1]; exact h.1, (hw.2.2.2 _).trans h.2⟩

theorem i2_ring_buffer : Eip2935BlockHashVerify.Spec.System.i2_ring_buffer := by
  intro hashOf m start b block h
  induction h with
  | start deployed storage => exact ⟨deployed, fun slot => by rw [ring_start]; exact storage slot⟩
  | @submit b block env out before number bound call ih =>
    obtain ⟨out', hrun, -, -, hw⟩ := f1_protocol_call env block (hashOf b) ih.1
      (by omega) (by omega)
    obtain rfl : out' = out := Except.ok.inj (hrun.symm.trans call)
    refine ⟨deployed_of_writes ih.1 hw, fun slot => (hw.1 slot).trans ?_⟩
    rw [ring, ite_eq_left (history_le before), number]
    simp only [afterSubmit]
    rw [ih.2 slot]
  | @transaction b block env included tx out before number user ih =>
    obtain ⟨hdep, hsame⟩ := i1_transactions_cannot_write env block included tx out ih.1 user
    exact ⟨hdep, fun slot => (hsame slot).trans (ih.2 slot)⟩
  | elsewhere before alone ih => exact ⟨alone.1, fun slot => (alone.2 slot).trans (ih.2 slot)⟩

/-- The word of an accepted read is the hash of its block. -/
theorem answer_of_history {msg : Message TARGET_FORK} {state : TransactionState}
    (hist : History hashOf m start b block) (hshow : ShowsContractOf block state) (h1 : 1 ≤ b)
    (hm : m ≤ queried msg.calldata) (hacc : Accepted b msg.calldata) :
    wordBytes (answer state msg.calldata) = hashBytes (hashOf (queried msg.calldata)) := by
  rw [answer, hshow.2, (i2_ring_buffer hashOf m start b block hist).2,
    ring_of_window hashOf start h1 hacc hm, (hashBytes_spec _).2]

theorem i2_correct_answer : Eip2935BlockHashVerify.Spec.System.i2_correct_answer := by
  intro hashOf m start b block msg state sub gas hist ⟨hframe, hshow, hc, hnum, h1⟩ hm
  subst hnum
  refine Spec.consequence (f2_read_sound msg state sub gas hframe h1 hc) (fun _ h => h) ?_
  intro evm h herr
  obtain ⟨hacc, hout⟩ := h.1 herr
  exact hout.trans (answer_of_history hist hshow h1 hm hacc)

theorem i2_window_available : Eip2935BlockHashVerify.Spec.System.i2_window_available := by
  intro hashOf m start b block msg state sub gas hist ⟨hframe, hshow, hc, hnum, h1⟩ hm hacc hg hg'
  subst hnum
  refine Spec.consequence (f2_accepted_returns msg state sub gas hframe h1 hc hacc hg hg')
    (fun _ h => h) ?_
  intro evm h
  exact ⟨h.1, h.2.trans (answer_of_history hist hshow h1 hm hacc)⟩

theorem i3_no_stale_answer : Eip2935BlockHashVerify.Spec.System.i3_no_stale_answer := by
  intro hashOf m start b block msg state sub gas stale hist hread hm _ hne
  refine Spec.consequence (i2_correct_answer hashOf m start b block msg state sub gas hist
    hread hm) (fun _ h => h) ?_
  intro evm h herr hstale
  exact hne (hashBytes_injective (hstale.symm.trans (h herr)))


end

open EthLib.Execution.State (Account EMPTY_CODE_HASH)
open EthLib.Cryptography.Hash.Keccak (keccak256)

/-- The hash of the pinned code, at the type of the keys of the state. -/
def pinnedHash : Hash32 := keccak256 CODE

theorem pinnedHash_ne : pinnedHash ≠ EMPTY_CODE_HASH := codeHyp.hash_ne

/-- A block state that holds the contract and nothing else. -/
def deployedBlock : BlockState where
  preState :=
    { accounts := (∅ : Std.ExtTreeMap Address Account).insert DEPLOYED_ADDRESS
        { nonce := 1, balance := 0, codeHash := pinnedHash }
      storage := ∅
      code := (∅ : Std.ExtTreeMap Hash32 ByteArray).insert pinnedHash CODE }
  accountWrites := ∅
  storageWrites := ∅
  codeWrites := ∅
  storageClears := ∅

theorem deployedBlock_deployed : SystemDeployed (.ofBlock deployedBlock) := by
  show (TransactionState.getAccount _ _).codeHash = pinnedHash ∧
    TransactionState.getCode _ pinnedHash = .ok CODE
  constructor
  · simp [TransactionState.getAccount, TransactionState.getAccountOptional, TransactionState.ofBlock,
      deployedBlock, EthLib.Execution.State.State.getAccountOptional]
  · simp [TransactionState.getCode, TransactionState.ofBlock, deployedBlock, pinnedHash_ne,
      EthLib.Execution.State.State.getCode]

theorem exists_of_deployed {s : TransactionState} (h : SystemDeployed s) :
    s.accountExists DEPLOYED_ADDRESS = true :=
  EthLib.Execution.Blocks.SystemContract.isSome_of_getCode codeHyp.size_ne (by rw [h.1]; exact h.2)

theorem i2_not_vacuous : Eip2935BlockHashVerify.Spec.System.i2_not_vacuous := by
  refine ⟨⟨deployedBlock, deployedBlock_deployed⟩, ?_, ?_⟩
  · intro hashOf m b block hdep hmb hb
    induction b with
    | zero =>
      obtain rfl : m = 0 := by omega
      exact ⟨block, .start hdep fun _ => rfl⟩
    | succ b ih =>
      rcases Nat.lt_or_ge b m with hlt | hge
      · obtain rfl : m = b + 1 := by omega
        exact ⟨block, .start hdep fun _ => rfl⟩
      obtain ⟨block', hist⟩ := ih hge (by omega)
      obtain ⟨msg, -, -, hnum, -⟩ := contractFrame_exists hb SYSTEM_ADDRESS
        (calldata := .empty) (by decide) 0 false
      obtain ⟨out, hrun, -⟩ := f1_protocol_call msg.blockEnv block' (hashOf b)
        (i2_ring_buffer hashOf m _ b block' hist).1 (by omega) (by omega)
      exact ⟨out.block, .submit hist hnum hb hrun⟩
  · intro b block calldata hdep h1 hb hsize
    obtain ⟨msg, s, ⟨hcode, htarget, -, hn, hs⟩, hnum, hcaller, hdata, -⟩ :=
      contractFrame_exists hb 0 hsize 0 true
    exact ⟨msg, .ofBlock block, ⟨⟨hcode, htarget, exists_of_deployed hdep, hn, hs⟩,
      ⟨hdep, fun _ => rfl⟩, by rw [hcaller]; decide, hnum, h1⟩, hdata⟩


theorem all_pinned_code_sizes : CODE.size = CODE_SIZE := pinned_code_size

end Eip2935BlockHashVerify.Proofs.System
