import Weth9Verify.Proofs.Exec.Direct
import Weth9Verify.Proofs.Exec.Output
import Weth9Verify.Proofs.Exec.World

/-!
# The witnesses (`Weth9Verify.Proofs.Exec.Witness`)

Two concrete runs that meet `Admissible`, the common premise of the theorems about runs, and all else
that `WithdrawalRun` lists. In both, an account with a balance of 1 wei withdraws it. The code of the
first accepts the payment, and that of the second reverts.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (Address Bytes32 Hash32 U256)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts (TX_BASE TX_MAX_GAS_LIMIT)
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State
open EthLib.Execution.Transactions (HasCodes)
open Weth9Verify.Evm
open Weth9Verify.Code.Weth9
open Weth9Verify.Spec.Weth9
open Weth9Verify.Spec.System

/-! ## The recipients -/

/-- With the gas of a payment, the code of the recipient stops with `error` and without an output, and
it sends no message. -/
structure Recipient (code : ByteArray) (error : Option EvmError) : Prop where
  runs : ∀ (msg : Msg) (entry : TransactionState) (sub : Substate), msg.code = code →
    ∃ last, Reaches (Step TARGET_FORK) (startFrame msg entry sub (PAYMENT_GAS : Nat)) last ∧
      last.running = false ∧ last.error = error ∧ last.output = .empty
  /-- Its hash is not that of WETH9. -/
  other : keccak256 code ≠ CODE_HASH
  /-- It is not the hash of the empty code. -/
  nonempty : keccak256 code ≠ EMPTY_CODE_HASH
  /-- It names no delegate. -/
  plain : delegatedAddress code = none

theorem ne_of_words {a b : Hash32} (h : U256.fromBeBytes a ≠ U256.fromBeBytes b) : a ≠ b :=
  fun same => h (by rw [same])

theorem word_CODE_HASH : U256.fromBeBytes CODE_HASH = RUNTIME_HASH := i1_documented_runtime_holds.2

theorem accepting : Recipient ACCEPTING_RECIPIENT none where
  runs msg entry sub code := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := msg
    subst code
    exact ⟨_, .single (.next rfl rfl), rfl, rfl, rfl⟩
  other := ne_of_words (by rw [word_CODE_HASH]; decide +kernel)
  nonempty := ne_of_words (by decide +kernel)
  plain := by decide +kernel

/-- The code pushes 0 twice and reverts. It costs 4 gas. -/
theorem rejecting_runs (msg : Msg) (entry : TransactionState) (sub : Substate)
    (code : msg.code = REJECTING_RECIPIENT) :
    ∃ last, Reaches (Step TARGET_FORK) (startFrame msg entry sub (2300 : Nat)) last ∧
      last.running = false ∧ last.error = some .revert ∧ last.output = .empty := by
  have start : EthLib.Execution.Evm.Logic.At REJECTING_RECIPIENT msg 0 [] .empty 2300 entry sub
      .empty (startFrame msg entry sub (2300 : Nat)) :=
    ⟨code, congrArg validJumpDestinations code, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨one, path₁, at₁⟩ := push0 (fork := TARGET_FORK) (code := REJECTING_RECIPIENT)
    (message := msg) (pc := 0) (stack := []) (memory := .empty) (gas := 2300) (state := entry)
    (substate := sub) (returnData := .empty) (by decide) (by decide) rfl (by decide) (by decide) _
    start
  obtain ⟨two, path₂, at₂⟩ := push0 (fork := TARGET_FORK) (code := REJECTING_RECIPIENT)
    (message := msg) (pc := 1) (stack := [0]) (memory := .empty) (gas := 2298) (state := entry)
    (substate := sub) (returnData := .empty) (by decide) (by decide) rfl (by decide) (by decide) _
    at₁
  obtain ⟨last, path₃, stopped, -, error, output, -⟩ := revert (fork := TARGET_FORK)
    (code := REJECTING_RECIPIENT) (message := msg) (pc := 2) (start := 0) (size := 0) (rest := [])
    (memory := .empty) (gas := 2296) (state := entry) (substate := sub) (returnData := .empty)
    (by decide) (by decide) rfl (by decide) _ at₂
  exact ⟨last, (path₁.trans path₂).trans path₃, stopped, error, output⟩

theorem rejecting : Recipient REJECTING_RECIPIENT (some .revert) where
  runs := rejecting_runs
  other := ne_of_words (by rw [word_CODE_HASH]; decide +kernel)
  nonempty := ne_of_words (by decide +kernel)
  plain := by decide +kernel

/-! ## The run -/

/-- The account that withdraws. -/
def HOLDER : Address := Address.ofNat 0x1000

/-- `withdraw(1)`, sent by `HOLDER`. -/
def withdrawal : Msg where
  blockEnv := someBlock
  txEnv := someTransaction
  caller := HOLDER
  target := some WETH
  currentTarget := WETH
  gas := 10000000
  value := 0
  calldata := ⟨#[0x2e, 0x1a, 0x7d, 0x4d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩
  codeAddress := some WETH
  code := CODE
  depth := 0
  shouldTransferValue := true
  isStatic := false
  disablePrecompiles := false

/-- WETH9 holds 1 wei, which `HOLDER` has wrapped. `HOLDER` runs `code`. -/
def holding (code : ByteArray) : TransactionState :=
  world (((∅ : Std.ExtTreeMap Address Account).insert HOLDER
      { nonce := 0, balance := 0, codeHash := keccak256 code }).insert WETH (wethAccount 1))
    (METADATA.insert (U256.toBeBytes (balanceSlot HOLDER)) 1)
    (((∅ : Std.ExtTreeMap Hash32 ByteArray).insert (keccak256 code) code).insert CODE_HASH CODE)

theorem calls_withdrawal : CallsWeth withdrawal :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩

theorem decode_withdrawal : decode withdrawal.calldata = .withdraw 1 := by
  rfl

theorem holder_ne : HOLDER ≠ WETH := by decide +kernel

/-! ## The slots of `HOLDER` -/

theorem slot_balance : balanceSlot HOLDER =
    0x2578a6dfeb018ee0986ba43229f452cd62be244dd45831d9328ba6b1ea6bb548#256 := by decide +kernel

theorem slot_allowance : allowanceSlot HOLDER HOLDER =
    0xbba3f659bb80d7014e485634dc6794ac953a64609e03c69e5c68f6b471ca2ad#256 := by decide +kernel

theorem slotsApart_holder : SlotsApart [HOLDER] where
  nodup := by simp
  distinct a b ha hb same := by
    have differ : balanceSlot HOLDER ≠ allowanceSlot HOLDER HOLDER := by
      rw [slot_balance, slot_allowance]; decide +kernel
    cases a <;> cases b <;> simp only [Entry.Within, List.mem_singleton] at ha hb
    · rw [ha, hb]
    · obtain ⟨rfl, rfl⟩ := hb
      subst ha
      exact absurd same differ
    · obtain ⟨rfl, rfl⟩ := ha
      subst hb
      exact absurd same.symm differ
    · rw [ha.1, ha.2, hb.1, hb.2]
  metadata a ha := by
    cases a <;> simp only [Entry.Within, List.mem_singleton] at ha
    · subst ha
      show balanceSlot HOLDER ∉ METADATA_SLOTS
      rw [slot_balance]
      decide +kernel
    · obtain ⟨rfl, rfl⟩ := ha
      show allowanceSlot HOLDER HOLDER ∉ METADATA_SLOTS
      rw [slot_allowance]
      decide +kernel

/-! ## The state -/

section

variable {code : ByteArray} {error : Option EvmError}

theorem account_weth : (holding code).getAccount WETH = wethAccount 1 := by
  unfold TransactionState.getAccount
  rw [holding, account_world, Std.ExtTreeMap.getElem?_insert_self]
  rfl

theorem account_holder : (holding code).getAccount HOLDER =
    { nonce := 0, balance := 0, codeHash := keccak256 code } := by
  unfold TransactionState.getAccount
  rw [holding, account_world, Std.ExtTreeMap.getElem?_insert,
    ite_eq_right (by decide +kernel), Std.ExtTreeMap.getElem?_insert_self]
  rfl

theorem account_else {account : Address} (weth : account ≠ WETH) (holder : account ≠ HOLDER) :
    (holding code).getAccount account = EMPTY_ACCOUNT := by
  unfold TransactionState.getAccount
  rw [holding, account_world, Std.ExtTreeMap.getElem?_insert,
    ite_eq_right (fun h => weth (Std.LawfulEqCmp.eq_of_compare h).symm),
    Std.ExtTreeMap.getElem?_insert,
    ite_eq_right (fun h => holder (Std.LawfulEqCmp.eq_of_compare h).symm)]
  rfl

theorem code_weth : (holding code).getCode CODE_HASH = .ok CODE :=
  code_world CODE_HASH hash_CODE_ne Std.ExtTreeMap.getElem?_insert_self

theorem code_of_two {a b : Hash32} {x y : ByteArray} (ne : a ≠ b) :
    (((∅ : Std.ExtTreeMap Hash32 ByteArray).insert a x).insert b y)[a]? = some x := by
  rw [Std.ExtTreeMap.getElem?_insert,
    ite_eq_right (fun h => ne (Std.LawfulEqCmp.eq_of_compare h).symm)]
  exact Std.ExtTreeMap.getElem?_insert_self

theorem code_holder (recipient : Recipient code error) :
    (holding code).getCode (keccak256 code) = .ok code :=
  code_world _ recipient.nonempty (code_of_two recipient.other)

theorem deployed_holding : SystemDeployed (holding code) :=
  ⟨by rw [account_weth]; rfl, code_weth⟩

theorem store_holding (slot : U256) : storeOf (holding code) slot =
    if slot = balanceSlot HOLDER then 1 else (METADATA[U256.toBeBytes slot]?).getD 0 := by
  rw [holding, storeOf_world, Std.ExtTreeMap.getElem?_insert]
  by_cases h : slot = balanceSlot HOLDER
  · subst h
    rw [ite_eq_left (Std.ReflCmp.compare_self), ite_eq_left rfl]
    rfl
  · rw [ite_eq_right h, ite_eq_right fun same =>
      h (EthLib.Base.U256.toBeBytes_inj (Std.LawfulEqCmp.eq_of_compare same)).symm]

theorem balance_holding : balanceOf (holding code) HOLDER = 1 := by
  unfold balanceOf
  rw [store_holding, ite_eq_left rfl]

theorem ether_holding : etherHeld (holding code) = 1 := by
  unfold etherHeld TransactionState.balanceOf
  rw [account_weth]
  rfl

theorem solvent_holding : Solvent [HOLDER] (holding code) := by
  unfold Solvent totalBalance
  rw [ether_holding]
  simp [balance_holding]

theorem metadata_holding : MetadataIntact (holding code) :=
  metadata_of_slots fun slot mem => by
    rw [store_holding, ite_eq_right]
    rintro rfl
    exact slotsApart_holder.metadata (.balance HOLDER) (by simp [Entry.Within]) mem

theorem covers_holding : CoversLedger [HOLDER] (holding code) := by
  intro slot other free
  rw [store_holding, ite_eq_right fun same => free (.balance HOLDER) (by simp [Entry.Within])
    same.symm]
  exact metadata_other other

theorem codes_holding (recipient : Recipient code error) : HasCodes (holding code) := by
  intro account
  by_cases weth : account = WETH
  · subst weth
    rw [account_weth]
    exact ⟨_, code_weth⟩
  by_cases holder : account = HOLDER
  · subst holder
    rw [account_holder]
    exact ⟨_, code_holder recipient⟩
  · rw [account_else weth holder]
    exact ⟨.empty, by simp [TransactionState.getCode, EMPTY_ACCOUNT]⟩

theorem supply_holding : (holding code).supply < 2 ^ 256 := by
  rw [TransactionState.supply_eq_sum (addresses := [WETH]) (by simp) ?_]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    show etherHeld (holding code) + 0 < _
    rw [ether_holding]
    decide
  · intro account some
    by_cases weth : account = WETH
    · simp [weth]
    refine absurd ?_ some
    unfold TransactionState.balanceOf
    by_cases holder : account = HOLDER
    · rw [holder, account_holder]; rfl
    · rw [account_else weth holder]; rfl

theorem runnable_holding {gas : Nat} (enough : gas ≤ 10000000) :
    Runnable gas withdrawal (holding code) where
  enough := enough
  gas := by decide
  funded := Nat.zero_le _
  supply := supply_holding

/-- The payment runs the code of `HOLDER`. -/
theorem receives_holding (recipient : Recipient code error) {receiver : Receiver} :
    Receives withdrawal.txEnv (holding code) withdrawal.caller receiver ↔
      receiver = ⟨HOLDER, code, false⟩ := by
  have own : (holding code).getAccountCode withdrawal.caller = .ok code := by
    unfold TransactionState.getAccountCode
    show (holding code).getCode ((holding code).getAccount HOLDER).codeHash = _
    rw [account_holder]
    exact code_holder recipient
  have none : delegateOf withdrawal.txEnv withdrawal.caller code = none :=
    delegateOf_eq_none recipient.plain
  unfold Receives
  rw [own]
  constructor
  · rintro ⟨_, eq, h⟩
    obtain rfl := Except.ok.inj eq
    rw [none] at h
    exact h
  · rintro rfl
    refine ⟨code, rfl, ?_⟩
    rw [none]
    rfl

/-! ## The payment -/

/-- The payment of the withdrawal. -/
def paymentOf (code : ByteArray) : Msg :=
  payment withdrawal 1 PAYMENT_GAS ⟨HOLDER, code, false⟩

theorem plain_payment : precompileAddress TARGET_FORK (paymentOf code) = none := by
  have named : (paymentOf code).codeAddress.bind (paymentOf code).txEnv.precompiles =
      some HOLDER := rfl
  unfold precompileAddress
  rw [named]
  decide +kernel

/-- The payment ends as the code of the recipient does. -/
theorem pays (recipient : Recipient code error) {before : TransactionState} (sub : Substate)
    (funded : 1 ≤ etherHeld before) (supply : before.supply < 2 ^ 256) :
    ∃ paid, Ends (paymentOf code) before sub paid ∧ paid.error = error := by
  obtain ⟨entry, entrySub, entered⟩ := entered_of_funded (msg := paymentOf code) sub funded supply
  obtain ⟨last, path, stopped, ends, -⟩ := recipient.runs (paymentOf code) entry entrySub rfl
  refine ⟨_, ends_of_run plain_payment entered (runFrame_of_reaches path stopped _), ?_⟩
  rcases rollbackOnError_cases before last with ⟨-, eq⟩ | ⟨-, eq⟩ <;> rw [eq] <;> exact ends

theorem Ends.unique {msg : Msg} {before : TransactionState} {sub : Substate} {a b : Frame}
    (ha : Ends msg before sub a) (hb : Ends msg before sub b) : a = b := by
  obtain ⟨_, ha⟩ := ha
  obtain ⟨_, hb⟩ := hb
  exact congrArg Subtype.val (Except.ok.inj (ha.symm.trans hb))

/-- A run of steps without a message visits only frames between its start and its end. -/
theorem between {start last reached : Frame} (path : Reaches (Step TARGET_FORK) start last)
    (stopped : last.running = false) (hits : Hits (.frame start) reached) :
    Reaches (Step TARGET_FORK) start reached ∧ Reaches (Step TARGET_FORK) reached last := by
  induction path with
  | refl evm =>
    have never : ∀ {p : Prop}, evm.running = true → p := fun running => by
      rw [running] at stopped; cases stopped
    cases hits with
    | here => exact ⟨.refl _, .refl _⟩
    | next running | childRun running | childTail running => exact never running
  | step first rest ih =>
    cases hits with
    | here => exact ⟨.refl _, .step first rest⟩
    | next running h tail =>
      cases first with
      | next running' h' =>
        cases Except.ok.inj (h.symm.trans h')
        obtain ⟨before, after⟩ := ih stopped tail
        exact ⟨.step (.next running' h') before, after⟩
      | halt running' h' => cases h.symm.trans h'
    | childRun running h => cases first with
      | next running' h' => cases h.symm.trans h'
      | halt running' h' => cases h.symm.trans h'
    | childTail running h => cases first with
      | next running' h' => cases h.symm.trans h'
      | halt running' h' => cases h.symm.trans h'

/-- The frames of the payment are frames of `HOLDER`, and have no output. -/
theorem payment_hits (recipient : Recipient code error) {sender reached : Frame}
    (hits : Hits (BurnStart.child sender (paymentOf code)) reached) :
    reached.message = paymentOf code ∧ reached.output = .empty := by
  rw [BurnStart.child_eq_call (by simp [paymentOf, payment])] at hits
  cases hits with
  | @call _ _ entry _ entrySub _ _ entered hits =>
    cases hits with
    | body selected hits =>
      obtain ⟨last, path, stopped, -, empty⟩ := recipient.runs (paymentOf code) entry entrySub rfl
      obtain ⟨before, after⟩ := between path stopped hits
      have loop : Reaches (StepBy TARGET_FORK 0 (certRunner 0)) _ reached :=
        before.mono fun step => .step step
      refine ⟨message_of_reaches loop, ?_⟩
      rcases output_of_reaches loop with same | ended
      · exact same
      · rw [← after.eq_of_stopped (fun s => s.running) ended]
        exact empty

/-! ## The withdrawal -/

/-- The run. -/
def witness (code : ByteArray) : Launch := ⟨withdrawal, holding code, .empty⟩

/-- The withdrawal ends as the payment does, and returns no data. -/
theorem witness_ends (recipient : Recipient code error) : ∃ ended,
    (witness code).EndsIn ended ∧ ended.output = .empty ∧
      (error = none → ended.error = none) ∧ (error ≠ none → Reverts (holding code) ended) ∧
      (AcceptsPayment 1 (holding code) withdrawal ↔ error = none) := by
  have accepts : error = none → AcceptsPayment 1 (holding code) withdrawal := by
    intro ok debited paymentSub receiver state receives _
    obtain rfl := (receives_holding recipient).mp receives
    obtain ⟨paid, ends, same⟩ := pays recipient paymentSub
      (by rw [etherHeld_same state, ether_holding]) (by
        rw [TransactionState.supply_eq_of_getAccountOptional state.1.2.2.1]
        exact supply_holding)
    exact ⟨paid, ends, same.trans ok⟩
  obtain ⟨-, h⟩ := withdraw_follows (wad := 1) .empty calls_withdrawal
    (account_of_deployed (deployed_holding (code := code)))
    ⟨_, (receives_holding recipient).mpr rfl⟩ decode_withdrawal rfl rfl
    (by show (1 : U256) ≤ balanceOf (holding code) HOLDER
        rw [balance_holding]
        exact BitVec.le_refl _) (runnable_holding (by decide))
  obtain ⟨debited, paymentSub, receiver, state, receives, logs, h⟩ := h
    (Nat.le_of_eq ether_holding.symm) (by decide)
  obtain rfl := (receives_holding recipient).mp receives
  obtain ⟨paid, ends, same⟩ := pays recipient paymentSub
    (by rw [etherHeld_same state, ether_holding]) (by
      rw [TransactionState.supply_eq_of_getAccountOptional state.1.2.2.1]
      exact supply_holding)
  obtain ⟨ended, ends', succeeds, reverts, empty⟩ := h paid ends
  refine ⟨ended, ends', empty, fun ok => succeeds (same.trans ok),
    fun failed => reverts (by rw [same]; exact failed), fun accepted => ?_, accepts⟩
  obtain ⟨paid', ends'', ok⟩ := accepted debited paymentSub _ state receives logs
  rw [Ends.unique ends'' ends, same] at ok
  exact ok

/-- Only `HOLDER` takes part in the run, and none of its frames has an output. -/
theorem witness_within (recipient : Recipient code error) {ended : Frame}
    (ends : (witness code).EndsIn ended) (empty : ended.output = .empty) :
    RunWithin [HOLDER] (witness code) := by
  have all : ∀ evm, (witness code).Visits evm →
      (evm.message = withdrawal ∨ evm.message = paymentOf code) ∧ evm.output = .empty := by
    intro evm visits
    change Hits (.call withdrawal (holding code) .empty (GasMeter.start withdrawal.gas withdrawal.reservoir)) evm at visits
    have ran : Ran (.call withdrawal (holding code) .empty (GasMeter.start withdrawal.gas withdrawal.reservoir)) ended :=
      ran_of_endsIn ends
    obtain ⟨_, cert⟩ := ran
    cases cert with
    | @call _ _ entry _ entrySub _ last _ entered cert _ =>
      obtain ⟨rfl, rfl⟩ := entered_of_noValue rfl entered
      have output : last.output = .empty := by
        rcases rollbackOnError_cases (holding code) last with ⟨-, eq⟩ | ⟨-, eq⟩ <;>
          rw [eq] at empty <;> exact empty
      cases visits with
      | call entered' visits =>
        obtain ⟨rfl, rfl⟩ := entered_of_noValue rfl entered'
        cases visits with
        | body selected visits =>
          have cert : Ran (.frame (startFrame withdrawal (holding code) .empty
              (GasMeter.start withdrawal.gas withdrawal.reservoir))) last := by
            cases cert with
            | bodyFrame _ cert => exact ⟨_, cert⟩
            | skipPrecompile _ _ other => cases selected.symm.trans other
            | precompile other => cases selected.symm.trans other
          rcases split_hits visits _ rfl (Nat.le_refl _) with
            path | ⟨mid, sender, sent, resume, path, running, h, below⟩
          · exact ⟨.inl (message_of_reaches path), blank_of_reaches cert rfl output path⟩
          · obtain ⟨wad, gas, receiver, action, -, -, isGas, receives, rfl, -⟩ :=
              i5_debits_before_paying_holds _ _ _ _ _ _ _ _ _ _ calls_withdrawal path running h
            cases decode_withdrawal.symm.trans action
            obtain rfl := isGas.2 (by decide)
            obtain rfl := (receives_holding recipient).mp receives
            obtain ⟨message, output⟩ := payment_hits recipient below
            exact ⟨.inr message, output⟩
  refine ⟨fun evm visits here => ?_, fun evm visits collides => ?_⟩
  · rcases (all evm visits).1 with same | same
    · rw [same]
      refine ⟨by simp [withdrawal], fun account mem => ?_⟩
      rw [decode_withdrawal] at mem
      simp [affected] at mem
    · rw [same] at here
      exact absurd here holder_ne
  · rw [(all evm visits).2] at collides
    exact hash_CODE_ne collides.2.symm

/-- The message comes from outside. -/
theorem withdrawal_fromOutside : FromOutside withdrawal where
  sender := holder_ne
  precompiles := rfl
  ordinary _ := calls_withdrawal
  creation none := by cases none

/-- The run is admissible, and meets the other premises of `WithdrawalRun` at once. -/
theorem withdrawalRun (recipient : Recipient code error) {outcome : U256 → Launch → Frame → Prop}
    (h : ∀ ended, (error = none → ended.error = none) →
      (error ≠ none → Reverts (holding code) ended) →
      (AcceptsPayment 1 (holding code) withdrawal ↔ error = none) →
      outcome 1 (witness code) ended) : WithdrawalRun code outcome := by
  obtain ⟨ended, ends, empty, succeeds, reverts, accepts⟩ := witness_ends recipient
  refine ⟨[HOLDER], witness code, 1, ended,
    ⟨deployed_holding, solvent_holding, withdrawal_fromOutside,
      slotsApart_holder, witness_within recipient ends empty⟩,
    covers_holding, metadata_holding, codes_holding recipient, runnable_holding (by decide),
    (by decide : 10000000 ≤ TX_MAX_GAS_LIMIT - TX_BASE),
    ⟨calls_withdrawal, rfl, decode_withdrawal, rfl, rfl, (by decide : 0 < STACK_DEPTH_LIMIT)⟩,
    ⟨congrArg Account.codeHash account_holder, code_holder recipient⟩, by decide, ?_, ends,
    h ended succeeds reverts accepts⟩
  show (1 : U256) ≤ balanceOf (holding code) HOLDER
  rw [balance_holding]
  exact BitVec.le_refl _

/-- **A-1**, the witnesses. -/
theorem NonVacuousWitnesses_holds : NonVacuousWitnesses :=
  ⟨withdrawalRun accepting fun _ succeeds _ accepts => ⟨accepts.mpr rfl, succeeds rfl⟩,
    withdrawalRun rejecting fun _ _ reverts accepts =>
      ⟨fun accepted => (by cases accepts.mp accepted), reverts nofun⟩⟩

end

end Weth9Verify.Proofs.Exec
