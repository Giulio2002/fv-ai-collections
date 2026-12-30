import Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Set
import EthLib.Execution.Proofs.Evm.Call.BlockState
import EthLib.Execution.Proofs.State.Supply

/-!
# Messages and traces

A message moves its value, runs the frame, and rolls a failure back. `message_runs` carries the
statements about the frame to the message, and `read_message` says what a caller sees.
-/

namespace Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Message

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State (TransactionState)
open Eip4788BeaconRootVerify.Evm
open Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Rules
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Get
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Set

variable {msg : Message TARGET_FORK} {state : TransactionState} {sub : Substate}

/-! ## From the frame to the message -/

/-- The address of the contract is no precompile. -/
theorem no_precompile (hcode : msg.codeAddress = some DEPLOYED_ADDRESS)
    (hp : msg.txEnv.precompiles = some) : precompileAddress TARGET_FORK msg = none := by
  simp only [precompileAddress, hcode, hp, Option.bind_some]
  decide +kernel

/-- What a rollback keeps of the frame: everything that the caller of a message sees. -/
theorem rollback_sees (evm : Evm TARGET_FORK Nat) :
    (rollbackOnError state evm).error = evm.error ∧
      (rollbackOnError state evm).output = evm.output ∧
      (rollbackOnError state evm).gas = evm.gas := by
  rw [rollbackOnError]
  split
  · refine ⟨rfl, rfl, ?_⟩
    dsimp only
    split <;> rfl
  · exact ⟨rfl, rfl, rfl⟩

/-- A run of the frame gives a run of the message. -/
theorem ended_of_map {stopped : Evm TARGET_FORK Nat}
    (hmap : (processMessage (Meter := Nat) TARGET_FORK msg state sub).map Subtype.val =
      .ok (rollbackOnError state stopped)) :
    ∃ ended, processMessage (Meter := Nat) TARGET_FORK msg state sub = .ok ended ∧
      ended.val = rollbackOnError state stopped := by
  rcases h : processMessage (Meter := Nat) TARGET_FORK msg state sub with e | ended
  · rw [h] at hmap; cases hmap
  · rw [h] at hmap; exact ⟨ended, rfl, Except.ok.inj hmap⟩

/-- A message that runs the code and moves no value runs to its end.

It ends as its frame ends, rolled back on a failure. The account that runs the code is arbitrary, so
this covers DELEGATECALL too. -/
theorem message_runs_free (hcode : msg.code = CODE)
    (hp : precompileAddress TARGET_FORK msg = none)
    (hv : ¬(msg.shouldTransferValue = true ∧ msg.value ≠ 0)) {Q : Evm TARGET_FORK Nat → Prop}
    (spec : Spec TARGET_FORK (Start msg msg.gas state sub) Q) :
    ∃ ended stopped, processMessage (Meter := Nat) TARGET_FORK msg state sub = .ok ended ∧
      Q stopped ∧ ended.val = rollbackOnError state stopped := by
  obtain ⟨stopped, ran, hq⟩ := spec.runFrame (bound := msg.gas)
    (runChild := processRunner TARGET_FORK msg.gas) (at_startFrame hcode state sub) (Nat.le_refl _)
  obtain ⟨ended, h, he⟩ := ended_of_map (processMessage_map_val (state := state) hv hp ran)
  exact ⟨ended, stopped, h, hq, he⟩

/-- The state `moved` that the frame of a message starts in: `state`, after the move of its value. -/
def Moved (msg : Message TARGET_FORK) (state moved : TransactionState) : Prop :=
  if msg.shouldTransferValue = true ∧ msg.value ≠ 0 then
    state.moveEther TARGET_FORK msg.caller msg.currentTarget msg.value = .ok moved
  else moved = state

/-- The move of the value keeps the code and the storage of the contract. -/
theorem Moved.keeps {moved : TransactionState} (h : Moved msg state moved) :
    KeepsAt DEPLOYED_ADDRESS CODE state moved := by
  unfold Moved at h
  split at h
  · exact keepsAt_moveEther codeHyp h
  · exact h ▸ .refl _

/-- A message that runs the code runs to its end, once its value can be paid.

It ends as its frame ends, rolled back on a failure. The frame starts in the state `moved`, after
the move of the value, and in a substate `s` that may hold a log of that move. -/
theorem message_runs (hcode : msg.code = CODE) (hp : precompileAddress TARGET_FORK msg = none)
    (paid : ValuePaid msg state) {Q : TransactionState → Substate → Evm TARGET_FORK Nat → Prop}
    (spec : ∀ moved s, Moved msg state moved →
      s.accessedStorageKeys = sub.accessedStorageKeys →
      Spec TARGET_FORK (Start msg msg.gas moved s) (Q moved s)) :
    ∃ ended moved s stopped,
      processMessage (Meter := Nat) TARGET_FORK msg state sub = .ok ended ∧
      Moved msg state moved ∧
      s.accessedStorageKeys = sub.accessedStorageKeys ∧
      Q moved s stopped ∧ ended.val = rollbackOnError state stopped := by
  by_cases transfers : msg.shouldTransferValue = true ∧ msg.value ≠ 0
  · obtain ⟨moved, hm⟩ := paid transfers.1 transfers.2
    have start : Moved msg state moved := (ite_eq_left transfers).mpr hm
    obtain ⟨s, hsub⟩ : ∃ s : Substate, s = { sub with
        logs := pushTransferLog TARGET_FORK sub.logs msg.caller msg.currentTarget msg.value
        simulatedLogs := pushSimulatedTransferLog TARGET_FORK sub.simulatedLogs msg.caller msg.currentTarget msg.value msg.isCallCode } := ⟨_, rfl⟩
    have same : s.accessedStorageKeys = sub.accessedStorageKeys := by rw [hsub]
    obtain ⟨stopped, ran, hq⟩ := (spec moved s start same).runFrame (bound := msg.gas)
      (runChild := processRunner TARGET_FORK msg.gas) (at_startFrame hcode moved s) (Nat.le_refl _)
    rw [hsub] at ran
    obtain ⟨ended, h, he⟩ := ended_of_map
      (processMessage_map_val_value (substate := sub) transfers hm hp ran)
    exact ⟨ended, moved, s, stopped, h, start, same, hq, he⟩
  · have start : Moved msg state state := (ite_eq_right transfers).mpr rfl
    obtain ⟨ended, stopped, h, hq, he⟩ :=
      message_runs_free hcode hp transfers (spec state sub start rfl)
    exact ⟨ended, state, sub, stopped, h, start, rfl, hq, he⟩

/-- A message to the contract that ended did so as its frame ended. Its value could be paid. -/
theorem message_ends {ended} (run : RunsContract msg)
    (h : processMessage (Meter := Nat) TARGET_FORK msg state sub = .ok ended)
    {Q : TransactionState → Substate → Evm TARGET_FORK Nat → Prop}
    (spec : ∀ moved s, Moved msg state moved →
      Spec TARGET_FORK (Start msg msg.gas moved s) (Q moved s)) :
    ∃ moved s stopped, Moved msg state moved ∧ Q moved s stopped ∧
      ended.val = rollbackOnError state stopped := by
  have paid : ValuePaid msg state := fun h1 h2 => moveEther_of_processMessage_eq_ok ⟨h1, h2⟩ h
  obtain ⟨ended', moved, s, stopped, h', start, -, hq, he⟩ :=
    message_runs run.code (no_precompile run.codeAddress run.precompiles) paid
      (fun moved s k _ => spec moved s k)
  rw [h] at h'
  cases h'
  exact ⟨moved, s, stopped, start, hq, he⟩

/-! ## What the caller of a read sees -/

/-- The price of a read sees only the storage of the account and the accessed keys. -/
theorem readCost_congr {own : Address} {state' : TransactionState} {sub' : Substate}
    {calldata : ByteArray} (hst : storageOf state' own = storageOf state own)
    (hk : sub'.accessedStorageKeys = sub.accessedStorageKeys) :
    readCost own state' sub' calldata = readCost own state sub calldata := by
  simp only [readCost, loadPrice, hst, hk]

theorem answer_congr {own : Address} {state' : TransactionState} {calldata : ByteArray}
    (hst : storageOf state' own = storageOf state own) :
    answer own state' calldata = answer own state calldata := by
  simp only [answer, hst]

/-- **What a caller sees of a read**, at every gas and with any value that it can pay.

Below the price of the read, the call fails with no data and gives no gas back. From the price on,
it gives the answer, and the gas above the price comes back. -/
theorem read_message (run : RunsContract msg) (hc : msg.caller ≠ SYSTEM_ADDRESS)
    (hcode : HoldsCode DEPLOYED_ADDRESS CODE state) (paid : ValuePaid msg state) :
    ∃ ended, processMessage (Meter := Nat) TARGET_FORK msg state sub = .ok ended ∧
      Outcome msg.gas (readCost DEPLOYED_ADDRESS state sub msg.calldata)
        (answer DEPLOYED_ADDRESS state msg.calldata) ended.val := by
  obtain ⟨ended, moved, s, stopped, h, start, keys, ⟨-, -, hq⟩, he⟩ :=
    message_runs (sub := sub) run.code (no_precompile run.codeAddress run.precompiles) paid
      (fun moved s _ _ => get_exact (gas := msg.gas) (state := moved) (sub := s)
        run.currentTarget hc)
  have same : storageOf moved DEPLOYED_ADDRESS = storageOf state DEPLOYED_ADDRESS :=
    funext fun slot => congrFun (start.keeps hcode).2 _
  obtain ⟨e1, e2, e3⟩ := rollback_sees (state := state) stopped
  rw [readCost_congr same keys, answer_congr same] at hq
  refine ⟨ended, h, ?_⟩
  simp only [Outcome, he, RunsOutOfGas, ReturnsWord, RevertsEmpty, e1, e2, e3]
  exact hq

/-- With enough gas and a value that can be paid, a valid read runs to its end and answers. -/
theorem read_runs (run : RunsContract msg) (hc : msg.caller ≠ SYSTEM_ADDRESS)
    (hcode : HoldsCode DEPLOYED_ADDRESS CODE state) (paid : ValuePaid msg state)
    (hg : 4320 ≤ msg.gas) {root : U256}
    (ha : answer DEPLOYED_ADDRESS state msg.calldata = some root) :
    ∃ ended, processMessage (Meter := Nat) TARGET_FORK msg state sub = .ok ended ∧
      ReturnsWord root ended.val := by
  obtain ⟨ended, h, hq⟩ := read_message (sub := sub) run hc hcode paid
  have := readCost_le DEPLOYED_ADDRESS state sub msg.calldata
  rw [ha] at hq
  exact ⟨ended, h, (hq.returns (by omega)).1⟩

/-- With enough gas and a value that can be paid, an invalid read runs to its end and reverts. -/
theorem read_reverts (run : RunsContract msg) (hc : msg.caller ≠ SYSTEM_ADDRESS)
    (hcode : HoldsCode DEPLOYED_ADDRESS CODE state) (paid : ValuePaid msg state)
    (hg : 4320 ≤ msg.gas) (ha : answer DEPLOYED_ADDRESS state msg.calldata = none) :
    ∃ ended, processMessage (Meter := Nat) TARGET_FORK msg state sub = .ok ended ∧
      RevertsEmpty ended.val := by
  obtain ⟨ended, h, hq⟩ := read_message (sub := sub) run hc hcode paid
  have := readCost_le DEPLOYED_ADDRESS state sub msg.calldata
  rw [ha] at hq
  exact ⟨ended, h, (hq.reverts (by omega)).1⟩

/-! ## The obligations about one message -/

theorem set_ends {ended} (run : RunsContract msg) (hc : msg.caller = SYSTEM_ADDRESS)
    (hcode : HoldsCode DEPLOYED_ADDRESS CODE state)
    (h : processMessage (Meter := Nat) TARGET_FORK msg state sub = .ok ended) :
    ended.val.output = .empty ∧
      ((ended.val.error = none ∧
          ∀ slot, storageOf ended.val.state DEPLOYED_ADDRESS slot =
            setPair msg.blockEnv.timestamp (calldataHead msg.calldata)
              (storageOf state DEPLOYED_ADDRESS) slot) ∨
        ((ended.val.error = some .outOfGas ∨
            (msg.isStatic = true ∧ ended.val.error = some .writeInStaticContext)) ∧
          SameStorage state ended.val.state)) := by
  obtain ⟨moved, s, stopped, start, ⟨ho, -, hq⟩, he⟩ := message_ends run h
    (Q := fun moved s => SetPost msg msg.gas moved s) fun moved s k =>
      set_frame run.currentTarget hc (account_isSome (k.keeps hcode).1)
  have same : ∀ slot, storageOf moved DEPLOYED_ADDRESS slot = storageOf state DEPLOYED_ADDRESS slot :=
    fun slot => congrFun (start.keeps hcode).2 _
  obtain ⟨e1, e2, -⟩ := rollback_sees (state := state) stopped
  rw [← he] at e1 e2
  refine ⟨e2.trans ho, ?_⟩
  rcases hq with ⟨e, -, hp, -⟩ | ⟨e, -⟩ | ⟨e, st⟩
  · refine .inl ⟨e1.trans e, fun slot => ?_⟩
    rw [he, rollbackOnError_of_error_eq_none e, hp.1.1 slot]
    simp only [setPair, same]
  · exact .inr ⟨.inl (e1.trans e), fun slot =>
      getStorage_processMessage_of_error h (by rw [e1, e]; rfl) _ _⟩
  · exact .inr ⟨.inr ⟨st, e1.trans e⟩, fun slot =>
      getStorage_processMessage_of_error h (by rw [e1, e]; rfl) _ _⟩

theorem p_f1_set_atomic : f1_set_atomic :=
  fun _ _ _ _ run hc _ hcode h => set_ends run hc hcode h

theorem read_keeps {ended} (run : RunsContract msg) (hc : msg.caller ≠ SYSTEM_ADDRESS)
    (hcode : HoldsCode DEPLOYED_ADDRESS CODE state)
    (h : processMessage (Meter := Nat) TARGET_FORK msg state sub = .ok ended) :
    SameStorage state ended.val.state ∧
      ((∃ root, answer DEPLOYED_ADDRESS state msg.calldata = some root ∧
          ReturnsWord root ended.val) ∨
        ended.val.error ≠ none) := by
  obtain ⟨moved, s, stopped, start, ⟨ro, -, hq⟩, he⟩ := message_ends run h
    (Q := fun moved s => GetPost msg msg.gas moved s) fun moved s _ =>
      get_frame run.currentTarget hc
  have same : storageOf moved DEPLOYED_ADDRESS = storageOf state DEPLOYED_ADDRESS :=
    funext fun slot => congrFun (start.keeps hcode).2 _
  obtain ⟨err, -, -⟩ := rollback_sees (state := state) stopped
  rw [← he] at err
  by_cases e : stopped.error = none
  · have hst : ended.val = stopped := by rw [he, rollbackOnError_of_error_eq_none e]
    refine ⟨fun slot => ?_, .inl ?_⟩
    · rw [hst]
      exact ((ro.1.1 DEPLOYED_ADDRESS (by simp)).2.1 _).trans (congrFun same slot)
    · rcases hq with ⟨r, h1, h2⟩ | ⟨-, h2, -⟩ | ⟨⟨h2, -⟩, -⟩
      · exact ⟨r, (answer_congr same).symm.trans h1, by rw [hst]; exact h2⟩
      · rw [e] at h2; cases h2
      · rw [e] at h2; cases h2
  · refine ⟨fun slot => getStorage_processMessage_of_error h ?_ _ _, .inr (by rw [err]; exact e)⟩
    rw [err]; exact Option.isSome_iff_ne_none.mpr e

theorem p_i1_write_authority : i1_write_authority := by
  intro msg state sub ended run hcode h slot hne
  by_cases hc : msg.caller = SYSTEM_ADDRESS
  · refine ⟨hc, ?_⟩
    rcases (set_ends run hc hcode h).2 with ⟨-, hp⟩ | ⟨-, hp⟩
    · rw [hp slot] at hne
      simp only [setPair] at hne
      by_cases h1 : slot = tsSlot (ringIndex msg.blockEnv.timestamp)
      · exact .inl h1
      · by_cases h2 : slot = rootSlot (ringIndex msg.blockEnv.timestamp)
        · exact .inr h2
        · simp [h1, h2] at hne
    · exact absurd (hp slot) hne
  · exact absurd ((read_keeps run hc hcode h).1 slot) hne

/-! ## The obligations about every history of messages -/

theorem holds_of_same {address : Address} {code : ByteArray} {tx S : TransactionState}
    (hacc : tx.getAccountOptional address = S.getAccountOptional address)
    (hcode : ∀ c, tx.getCode c = S.getCode c) (h : HoldsCode address code S) :
    HoldsCode address code tx := by
  refine ⟨?_, (hcode _).trans h.2⟩
  have := h.1
  simp only [TransactionState.getAccount] at this ⊢
  rw [hacc]; exact this

/-- A message to the contract that succeeds changes no account, apart from the move of its value. -/
theorem accounts_kept {ended} (run : RunsContract msg)
    (hcode : HoldsCode DEPLOYED_ADDRESS CODE state)
    (h : processMessage (Meter := Nat) TARGET_FORK msg state sub = .ok ended)
    (e : ended.val.error = none) :
    ∃ moved, Moved msg state moved ∧
      (∀ address, ended.val.state.getAccountOptional address = moved.getAccountOptional address) ∧
      ∀ codeHash, ended.val.state.getCode codeHash = moved.getCode codeHash := by
  have fine {stopped : Evm TARGET_FORK Nat} (he : ended.val = rollbackOnError state stopped) :
      stopped.error = none ∧ ended.val.state = stopped.state := by
    have := (rollback_sees (state := state) stopped).1
    rw [← he, e] at this
    exact ⟨this.symm, by rw [he, rollbackOnError_of_error_eq_none this.symm]⟩
  by_cases hc : msg.caller = SYSTEM_ADDRESS
  · obtain ⟨moved, s, stopped, start, ⟨-, -, hq⟩, he⟩ := message_ends run h
      (Q := fun moved s => SetPost msg msg.gas moved s) fun moved s k =>
        set_frame run.currentTarget hc (account_isSome (k.keeps hcode).1)
    obtain ⟨e', hst⟩ := fine he
    rcases hq with ⟨-, -, hp, -⟩ | ⟨bad, -⟩ | ⟨bad, -⟩
    · rw [hst]
      exact ⟨moved, start, hp.1.2.2.1, hp.1.2.2.2⟩
    · rw [e'] at bad; cases bad
    · rw [e'] at bad; cases bad
  · obtain ⟨moved, s, stopped, start, ⟨ro, -, -⟩, he⟩ := message_ends run h
      (Q := fun moved s => GetPost msg msg.gas moved s) fun moved s _ =>
        get_frame run.currentTarget hc
    rw [(fine he).2]
    exact ⟨moved, start, fun _ => (ro.1.1 _ (by simp)).1, ro.1.2⟩

/-- A message to the contract keeps the contract's code. -/
theorem code_kept {ended} (run : RunsContract msg) (hcode : HoldsCode DEPLOYED_ADDRESS CODE state)
    (h : processMessage (Meter := Nat) TARGET_FORK msg state sub = .ok ended) :
    HoldsCode DEPLOYED_ADDRESS CODE ended.val.state := by
  by_cases e : ended.val.error = none
  · obtain ⟨moved, start, accounts, codes⟩ := accounts_kept run hcode h e
    exact holds_of_same (accounts _) codes (start.keeps hcode).1
  · have r := processMessage_reads_of_error h (Option.isSome_iff_ne_none.mpr e)
    exact holds_of_same (r.1 _ (by simp)).1 r.2 hcode

/-- **The value of a call stays in the contract, or goes back to the caller.** (Q-4)

If the call succeeds, its value moves from the caller to the contract. If it fails, nothing moves.
No other balance changes, whatever the calldata, the gas and the caller. -/
theorem p_value_stays {ended} (run : RunsContract msg) (hcode : HoldsCode DEPLOYED_ADDRESS CODE state)
    (hmoves : msg.shouldTransferValue = true)
    (h : processMessage (Meter := Nat) TARGET_FORK msg state sub = .ok ended) (address : Address) :
    if ended.val.error = none then
      ended.val.state.balanceOf address + (if msg.caller = address then msg.value.toNat else 0) =
        state.balanceOf address + if DEPLOYED_ADDRESS = address then msg.value.toNat else 0
    else ended.val.state.balanceOf address = state.balanceOf address := by
  split
  · rename_i e
    obtain ⟨moved, start, accounts, -⟩ := accounts_kept run hcode h e
    rw [TransactionState.balanceOf_eq_of_getAccountOptional (accounts address)]
    unfold Moved at start
    split at start
    · rw [run.currentTarget] at start
      exact TransactionState.balanceOf_moveEther start address
    · rename_i none
      have zero : msg.value = 0 := by
        by_cases hv : msg.value = 0
        · exact hv
        · exact absurd ⟨hmoves, hv⟩ none
      rw [start, zero]
      simp
  · rename_i e
    exact TransactionState.balanceOf_eq_of_getAccountOptional
      ((processMessage_reads_of_error h (Option.isSome_iff_ne_none.mpr e)).1 _ (by simp)).1

theorem p_i2_pairing : i2_pairing := by
  have main : ∀ (history : List SetCall) (state : TransactionState), Trace history state →
      HoldsCode DEPLOYED_ADDRESS CODE state ∧
        ∀ slot, storageOf state DEPLOYED_ADDRESS slot = replay history slot := by
    intro history state tr
    induction tr with
    | deployed hcode empty => exact ⟨hcode, empty⟩
    | @call history state msg sub ended _ run hs h ih =>
      refine ⟨code_kept run ih.1 h, fun slot => ?_⟩
      by_cases hc : msg.caller = SYSTEM_ADDRESS
      · rcases (set_ends run hc ih.1 h).2 with ⟨e, hp⟩ | ⟨e, hp⟩
        · simp only [recordCall, hc, e, and_self, ite_true, replay]
          rw [hp slot]
          simp only [setPair, ih.2]
        · have : ended.val.error ≠ none := by
            rcases e with e | ⟨-, e⟩ <;> simp [e]
          simp only [recordCall, this, and_false, ite_false]
          exact (hp slot).trans (ih.2 slot)
      · simp only [recordCall, hc, false_and, ite_false]
        exact ((read_keeps run hc ih.1 h).1 slot).trans (ih.2 slot)
    | other _ hcode same ih => exact ⟨hcode, fun slot => (same slot).trans (ih.2 slot)⟩
  intro history state tr
  obtain ⟨hcode, hst⟩ := main history state tr
  refine ⟨hcode, hst, ?_⟩
  rw [show storageOf state DEPLOYED_ADDRESS = replay history from funext hst]
  exact replay_paired history

theorem p_i3_correct_answer : i3_correct_answer := by
  intro history state tr msg sub ended run hc hs h e
  obtain ⟨hcode, -, paired⟩ := p_i2_pairing history state tr
  rcases (read_keeps run hc hcode h).2 with ⟨root, h1, h2⟩ | h1
  · rw [answer_eq_lookup hs] at h1
    obtain ⟨hs32, hne, -, -⟩ := lookup_eq_some_iff.mp h1
    exact ⟨hs32, hne, root, latestRoot_of_lookup paired h1, h2.2⟩
  · exact absurd e h1

theorem p_i3_available : i3_available := by
  refine ⟨4320, by decide, ?_⟩
  intro history state tr t root ht hu msg sub run hc hd paid hmin _
  obtain ⟨hcode, hst, -⟩ := p_i2_pairing history state tr
  refine read_runs run hc hcode paid hmin ?_
  rw [answer_eq_lookup (by rw [hd, size_wordBytes]; decide), hd,
    show storageOf state DEPLOYED_ADDRESS = replay history from funext hst]
  exact lookup_replay_of_unexpired ht hu

end Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Message
