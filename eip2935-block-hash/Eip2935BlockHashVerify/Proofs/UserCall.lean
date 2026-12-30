import Eip2935BlockHashVerify.Proofs.SystemCaller
import EthLib.Execution.Proofs.Transactions.Funded
import EthLib.Execution.Proofs.Transactions.Overflow

/-!
# A user calls the contract in a transaction

The locked obligations give F-2 for one run of the contract and for one message to it. This file
gives F-2 for a whole transaction that calls the contract directly.

Before a block runs a transaction, EthLib checks its signature, nonce, fees, balance and gas with
`checkInclusion`. The main theorem, `direct_call_answers`, covers the transactions of users that pass,
send no ether, carry no EIP-7702 authorization and leave 21,000 gas for the read.

The file also proves that such a transaction meets `UserTransaction`, which the locked obligation
`i1_transactions_cannot_write` assumes. That definition speaks of every frame that the transaction
reaches, so the file starts with those frames.
-/

set_option autoImplicit false

namespace Eip2935BlockHashVerify.Proofs.UserCall
open EthLib.Base (Fork U256 Address Hash32 bind_ok_iff)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Transactions

/-! ## A frame has no output until it stops -/

section
variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The second frame has stopped, or it has the output of the first. -/
def OutputKept (a b : Evm fork Meter) : Prop := b.running = false ∨ b.output = a.output

omit [GasMeter Meter] in
theorem output_popTopics {evm : Evm fork Meter} {n : Nat} {r : List Hash32 × Evm fork Meter}
    (h : popTopics evm n = .ok r) : r.2.output = evm.output := by
  induction n generalizing evm r with
  | zero => cases h; rfl
  | succ k ih =>
    simp only [popTopics, popWord, bind_assoc, pure_bind] at h
    obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, h1, h⟩ := bind_ok_iff.mp h
    cases h
    have kept := ih h1
    exact kept

set_option hygiene false in
/-- Unfold an instruction into its parts, and compare the output of each frame that it gives. -/
local macro "output_tac" : tactic => `(tactic| (
  simp only [binaryOp, unaryOp, ternaryOp, expStep, keccak256Step, popStep, pushN, dupN, swapN,
    dupnStep, swapnStep, exchangeStep, popWord, pushWord, chargeGas, chargeStateGas,
    refillStateGas, chargeGasAndMemory, readNumber, readFrame, advance, recordAccountRead,
    recordStorageRead, stopStep, jumpStep, jumpiStep, jumpdestStep, mloadStep, mstoreStep,
    mstore8Step, mcopyStep, calldataloadStep, copyToMemory, returndatacopyStep, haltWithOutput,
    returnStep, revertStep, blockhashStep, blobhashStep, balanceStep, extcodesizeStep,
    extcodecopyStep, extcodehashStep, accessAddress, accessStorageKey,
    TransactionState.getAccountCode, sloadStep, sstoreStep, tloadStep, tstoreStep, logStep,
    selfdestructStep, finishSelfdestruct, checkGas, bind_assoc, pure_bind] at h
  repeat' (first
    | (obtain ⟨_, _, h⟩ := bind_ok_iff.mp h)
    | (rcases keepReads_eq_ok h with h | ⟨_, rfl⟩)
    | split at h)
  all_goals first
    | (cases h; done)
    | (cases h; exact .inr rfl)
    | (cases h; exact .inl rfl)
    | exact .inl rfl))

set_option hygiene false in
/-- Pick the instruction of an opcode from a table, for each opcode. -/
local macro "pick_tac " table:ident : tactic => `(tactic| (
  cases op <;> simp only [$table:ident, reduceCtorEq] at hf
  all_goals (try split at hf) <;> cases hf))

variable {op : Op} {f : Evm fork Meter → Except EvmError (Evm fork Meter)}
  {evm after : Evm fork Meter}

theorem output_stackOnly (hf : stackOnlyStep fork op = some f) (h : f evm = .ok after) :
    OutputKept evm after := by
  pick_tac stackOnlyStep
  all_goals output_tac

theorem output_controlFlow (hf : controlFlowStep op = some f) (h : f evm = .ok after) :
    OutputKept evm after := by
  pick_tac controlFlowStep
  all_goals output_tac

theorem output_memoryData (hf : memoryDataStep op = some f) (h : f evm = .ok after) :
    OutputKept evm after := by
  pick_tac memoryDataStep
  all_goals output_tac

theorem output_returnOp (hf : returnOpStep fork op = some f) (h : f evm = .ok after) :
    OutputKept evm after := by
  pick_tac returnOpStep
  all_goals output_tac

theorem output_environment (hf : environmentStep fork op = some f) (h : f evm = .ok after) :
    OutputKept evm after := by
  pick_tac environmentStep
  all_goals output_tac

theorem output_account (hf : accountStep fork op = some f) (h : f evm = .ok after) :
    OutputKept evm after := by
  pick_tac accountStep
  all_goals output_tac

theorem output_storage (hf : storageStep op = some f) (h : f evm = .ok after) :
    OutputKept evm after := by
  pick_tac storageStep
  all_goals output_tac

theorem output_transient (hf : transientStorageStep fork op = some f) (h : f evm = .ok after) :
    OutputKept evm after := by
  pick_tac transientStorageStep
  all_goals output_tac

theorem output_log (hf : logOpStep op = some f) (h : f evm = .ok after) :
    OutputKept evm after := by
  pick_tac logOpStep
  simp only [logStep, popWord, chargeGasAndMemory, chargeGas, advance, bind_assoc, pure_bind] at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, hp, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  split at h
  · cases h
  · cases h
    have kept := output_popTopics hp
    exact .inr kept

theorem output_selfdestruct (hf : selfdestructOpStep fork op = some f) (h : f evm = .ok after) :
    OutputKept evm after := by
  pick_tac selfdestructOpStep
  output_tac

/-- Each instruction that sends no message stops the frame or keeps its output. -/
theorem output_instruction (hf : instruction fork op = some f) (h : f evm = .ok after) :
    OutputKept evm after := by
  apply instruction_cases hf <;> intro hf
  · exact output_stackOnly hf h
  · exact output_controlFlow hf h
  · exact output_memoryData hf h
  · exact output_returnOp hf h
  · exact output_environment hf h
  · exact output_account hf h
  · exact output_storage hf h
  · exact output_transient hf h
  · exact output_log hf h
  · exact output_selfdestruct hf h

/-- The opcode calls or creates. -/
def SendsMessage : Op → Bool
  | .call | .callcode | .delegatecall | .staticcall | .create | .create2 => true
  | _ => false

theorem sendsMessage_of_messageInstruction
    {run : Evm fork Meter → Except EvmError (StepResult fork Meter)}
    (h : messageInstruction fork op = some run) : SendsMessage op = true := by
  cases op <;> first
    | rfl
    | simp [messageInstruction, callInstruction, callInstructionFor, createInstruction] at h

/-- If a frame runs to its stop without a message, it reaches only the frames on the way there. -/
theorem on_the_way {start : BurnStart fork Meter} {reached : Evm fork Meter}
    (h : RunReaches fork Meter start reached) :
    ∀ {frame stopped : Evm fork Meter}, start = .frame frame →
      Reaches (Step fork) frame stopped → stopped.running = false →
      Reaches (Step fork) frame reached ∧ Reaches (Step fork) reached stopped := by
  induction h with
  | here evm =>
    rintro frame stopped ⟨⟩ run -
    exact ⟨.refl _, run⟩
  | next running hstep _ ih =>
    rintro frame stopped ⟨⟩ run halted
    cases run with
    | refl => rw [running] at halted; cases halted
    | step first rest =>
      obtain rfl := Step.deterministic (Step.next running hstep) first
      obtain ⟨before, after⟩ := ih rfl rest halted
      exact ⟨.step (.next running hstep) before, after⟩
  | childRun running hstep _ _ | childTail running hstep _ _ _ _ =>
    rintro frame stopped ⟨⟩ run halted
    cases run with
    | refl => rw [running] at halted; cases halted
    | step first _ =>
      cases first with
      | next _ h => rw [hstep] at h; cases h
      | halt _ h _ => rw [hstep] at h; cases h
  | body | call | create => rintro _ _ ⟨⟩

end

/-! ## The frames of a read -/

section
open Eip2935BlockHashVerify.Evm
open Eip2935BlockHashVerify.Code.Eip2935BlockHash
open Eip2935BlockHashVerify.Spec.Eip2935BlockHash hiding Ends
open Eip2935BlockHashVerify.Spec.System
open Eip2935BlockHashVerify.Proofs.Eip2935BlockHash Eip2935BlockHashVerify.Proofs.System
open Eip2935BlockHashVerify.Proofs.Transactions Eip2935BlockHashVerify.Proofs.SystemCaller

/-- No byte of the pinned code is an opcode that sends a message, push data included. -/
theorem no_message_byte : ∀ i : Fin 83,
    ((Op.ofByte TARGET_FORK (CODE[i.val]'(by rw [size_CODE]; exact i.isLt))).map SendsMessage).getD
      false = false := by
  decide +kernel

/-- A step of the pinned code stops the frame or keeps its output. -/
theorem output_step {evm after : Evm TARGET_FORK Nat} (code : evm.code = CODE)
    (h : step TARGET_FORK evm = .ok (.next after)) : OutputKept evm after := by
  rcases step_eq_ok_iff.mp h with
    ⟨-, he⟩ | ⟨within, op, decoded, ⟨run, b, hrun, hr, he⟩ | ⟨run, -, hrun, -⟩⟩
  · cases he
    exact .inl rfl
  · cases he
    exact output_instruction hrun hr
  · have sends := sendsMessage_of_messageInstruction hrun
    simp only [code] at decoded within
    have none := no_message_byte ⟨evm.pc, by rwa [size_CODE] at within⟩
    simp only [decoded, Option.map_some, Option.getD_some] at none
    rw [sends] at none
    cases none

/-- A read reaches only frames of its own message. Each has no output, or the answer to an accepted
read. -/
theorem reached_by_read {msg : Message TARGET_FORK} {state : TransactionState} {sub : Substate}
    {gas : Nat} (frame : ContractFrame msg state) (h1 : 1 ≤ msg.blockEnv.number)
    (user : msg.caller ≠ SYSTEM_ADDRESS) {reached : Evm TARGET_FORK Nat}
    (h : RunReaches TARGET_FORK Nat (.frame (startFrame msg state sub gas)) reached) :
    reached.message = msg ∧ (reached.output = .empty ∨
      Accepted msg.blockEnv.number msg.calldata ∧
        reached.output = wordBytes (answer state msg.calldata)) := by
  obtain ⟨stopped, run, halted, sound⟩ := f2_read_sound msg state sub gas frame h1 user _ rfl
  obtain ⟨before, after⟩ := on_the_way h rfl run halted
  have kept := before.invariant (R := fun r => r.message = msg ∧ r.code = CODE ∧
      (r.running = true → r.output = .empty)) ?_ ⟨rfl, frame.1, fun _ => rfl⟩
  · refine ⟨kept.1, ?_⟩
    cases running : reached.running with
    | true => exact .inl (kept.2.2 running)
    | false =>
      obtain rfl := after.eq_of_stopped Step.running running
      by_cases ok : stopped.error = none
      · exact .inr (sound.1 ok)
      · exact .inl (sound.2 ok)
  · rintro a b hstep ⟨hm, hc, ho⟩
    cases hstep with
    | next running hstep =>
      have k := (stepRules_messageCode (fork := TARGET_FORK) (Meter := Nat)).step hstep
      refine ⟨k.1.trans hm, k.2.trans hc, fun still => ?_⟩
      rcases output_step hc hstep with stopped | same
      · rw [still] at stopped; cases stopped
      · exact same.trans (ho running)
    | halt => exact ⟨hm, hc, fun still => by cases still⟩

/-! ## The frames of a transaction that calls the contract -/

variable {env : BlockEnvironment TARGET_FORK} {block : BlockState} {included : Included}
  {tx : Transaction} {out : TransactionOutput}

/-- The first frame of a call is a call to the same account. -/
theorem firstFrame_target {chainId : Nat} {message : Message TARGET_FORK} {state : TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    {first : FirstFrame TARGET_FORK Nat} {target : Address} (call : message.target = some target)
    (h : prepareFirstFrame (Meter := Nat) chainId message state substate auths paid = .ok first) :
    first.message.target = some target ∧
      first.message.currentTarget = message.currentTarget := by
  obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps call h
  exact run.result_of (P := fun first => first.message.target = some target ∧
    first.message.currentTarget = message.currentTarget) (fun _ => ⟨call, rfl⟩) fun _ _ _ =>
    ⟨call, rfl⟩

/-- If a user calls the contract directly, with no EIP-7702 authorization, then the transaction
reaches only frames of that call. Each has no output, or the answer to an accepted read. -/
theorem reached_by_user (deployed : SystemDeployed (.ofBlock block)) (h1 : 1 ≤ env.number)
    (hnum : env.number < 2 ^ 256) (direct : tx.to = some DEPLOYED_ADDRESS)
    (noDelegation : tx.authorizations = []) (size : tx.data.size < 2 ^ 256)
    (user : included.sender ≠ SYSTEM_ADDRESS) :
    TransactionAll Nat (fun frame => frame.message.caller = included.sender ∧
      (frame.output = .empty ∨ Accepted env.number tx.data ∧
        frame.output = wordBytes (answer (.ofBlock block) tx.data))) env block included tx out := by
  intro target bought message output settled run first hfirst reached hreached
  obtain ⟨htarget, hbought, hmessage, -⟩ := id run
  cases transactionMessage_eq.symm.trans hmessage
  obtain rfl : target = DEPLOYED_ADDRESS := by
    simp only [messageTarget, direct] at htarget
    exact (Except.ok.inj htarget).symm
  have good := GoodAt.of_keepsAt (Inv := AsIn block) ⟨deployed, fun _ => rfl⟩
    (keepsAt_buyGas codeHyp hbought)
  have start := startOk_firstFrame (env := env) hfirst
    (fun t ht => by simp [direct] at ht; exact ht.symm) (fun hnone => by simp [direct] at hnone)
    (by simp [noDelegation]) rfl (by simp [direct, size]) good
  have hcaller := firstFrame_caller hfirst
  have hdata := (firstFrame_block_calldata hfirst).2
  obtain ⟨hcall, hat⟩ := firstFrame_target (target := DEPLOYED_ADDRESS) direct hfirst
  simp only [direct] at hdata
  unfold FirstFrame.start at start hreached
  simp only [hcall] at start hreached
  obtain ⟨⟨hblock, hcode⟩, good⟩ := start
  cases hreached with
  | @call _ _ entry _ entrySub _ _ entered body =>
    have good' := good.of_keepsAt (keepsAt_entered codeHyp entered)
    cases body with
    | body _ frames =>
      have frame : ContractFrame first.message entry :=
        ⟨(hcode hat).1, hat, exists_of_deployed good'.1, by rw [hblock]; exact hnum, (hcode hat).2⟩
      obtain ⟨hm, ho⟩ := reached_by_read frame (by rw [hblock]; exact h1)
        (by rw [hcaller]; exact user) frames
      refine ⟨by rw [hm]; exact hcaller, ?_⟩
      have same : answer entry first.message.calldata = answer (.ofBlock block) tx.data := by
        rw [hdata]
        exact good'.2 _
      rwa [same, hdata, hblock] at ho

/-! ## A transaction that passes the inclusion check

Such a transaction can pay for its gas. If all ether together is below `2^256` wei, then the
settlement cannot overflow a balance either. So a call to the contract runs to its end. -/

variable {chainId : UInt64} {used : BlockGas}

/-- The message of a transaction that calls the contract directly, with no value. -/
def directMessage (env : BlockEnvironment TARGET_FORK) (included : Included) (tx : Transaction) :
    Message TARGET_FORK where
  blockEnv := env
  txEnv := { origin := included.sender, gasPrice := included.gasPrice,
             blobVersionedHashes := fun _ => tx.blobHashes }
  caller := included.sender
  target := some DEPLOYED_ADDRESS
  currentTarget := DEPLOYED_ADDRESS
  gas := tx.gas.toNat - included.intrinsicGas
  value := 0
  calldata := tx.data
  codeAddress := some DEPLOYED_ADDRESS
  code := .empty
  depth := 0
  shouldTransferValue := true
  isStatic := false
  disablePrecompiles := false

/-- The data of a transaction that passes the check is shorter than `2^256` bytes, because each byte
costs gas. -/
theorem data_size_lt (checked : checkInclusion chainId env used (.ofBlock block) tx = .ok included) :
    tx.data.size < 2 ^ 256 := by
  have covers := (validateTransaction_ok (checkInclusion_validateTransaction checked)).2.1
  have := itemCount_le_div_four_of_minimumGas_le covers
  have := tx.gas.isLt
  omega

/-- A transaction that passes the check can pay for its gas. -/
theorem buys_gas (checked : checkInclusion chainId env used (.ofBlock block) tx = .ok included)
    (direct : tx.to = some DEPLOYED_ADDRESS) :
    ∃ bought, buyGas env (.ofBlock block) included.sender tx = .ok bought := by
  cases h : buyGas env (.ofBlock block) included.sender tx with
  | ok bought => exact ⟨bought, rfl⟩
  | error e =>
    obtain rfl := error_buyGas h
    refine absurd ?_ (processTransaction_ne_insufficientBalance checked included.sender)
    rw [processTransaction_of_lt_glamsterdam (by decide), runTransaction_unfold]
    simp [messageTarget, direct, h, Except.mapError, bind, Except.bind]

/-- **F-2 for a whole transaction.** A user transaction that calls the contract directly and passes
EthLib's inclusion check runs to its end, and gets the answer of F-2.

The transaction sends no value and carries no EIP-7702 authorization. Its gas limit covers 21,000 gas
for the read (`READ_GAS`), after the intrinsic gas. All ether together is below `2^256` wei. -/
theorem direct_call_answers (deployed : SystemDeployed (.ofBlock block)) (h1 : 1 ≤ env.number)
    (hnum : env.number < 2 ^ 256)
    (checked : checkInclusion chainId env used (.ofBlock block) tx = .ok included)
    (user : included.sender ≠ SYSTEM_ADDRESS) (direct : tx.to = some DEPLOYED_ADDRESS)
    (noValue : tx.value = 0) (noDelegation : tx.authorizations = [])
    (gas : included.intrinsicGas + READ_GAS ≤ tx.gas.toNat)
    (supply : (TransactionState.ofBlock block).supply < 2 ^ 256) :
    ∃ out, processTransaction env block included tx = .ok out ∧
      ((Accepted env.number tx.data ∧ out.error = none ∧
          out.messageOutput = wordBytes (answer (.ofBlock block) tx.data)) ∨
        (Rejected env.number tx.data ∧ out.error = some .revert ∧ out.messageOutput = .empty)) := by
  let sub := startSubstate TARGET_FORK env.coinbase included.sender DEPLOYED_ADDRESS tx
  let paid := paidWrites included.sender DEPLOYED_ADDRESS tx
  have hlt : tx.gas.toNat - included.intrinsicGas < 2 ^ 256 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) tx.gas.isLt
  have enough : ¬tx.gas.toNat - included.intrinsicGas < READ_GAS := by omega
  obtain ⟨bought, hbought⟩ := buys_gas checked direct
  have good := GoodAt.of_keepsAt (Inv := AsIn block) ⟨deployed, fun _ => rfl⟩
    (keepsAt_buyGas codeHyp hbought)
  have hmessage : transactionMessage env
      { origin := included.sender, gasPrice := included.gasPrice,
        blobVersionedHashes := fun _ => tx.blobHashes } included.sender
      DEPLOYED_ADDRESS (tx.gas.toNat - included.intrinsicGas) tx =
        .ok (directMessage env included tx) := by
    rw [transactionMessage_eq]
    simp [direct, noValue, directMessage]
  -- The first frame runs the pinned code.
  have hfirst := prepareFirstFrame_of_applyAuthorizations (Meter := Nat)
    (chainId := env.chainId.toNat) (state := bought) (substate := sub) (auths := [])
    (paid := paid) (message := directMessage env included tx) (target := DEPLOYED_ADDRESS)
    (c := CODE) (done := ⟨bought, sub.accessedAddresses, 0,
      (tx.gas.toNat - included.intrinsicGas : Nat), paid, ∅⟩) rfl rfl rfl
    (getAccountCode_of_deployed good.1) (fun _ => codeHyp.noDelegate)
  -- The locked read obligation gives the run of the message.
  obtain ⟨ended, hended, -, ends⟩ := f2_external_read
    { directMessage env included tx with code := CODE }
    (bought.recordAccountRead DEPLOYED_ADDRESS) sub
    ⟨⟨rfl, rfl, exists_of_deployed good.1, hnum, data_size_lt checked⟩, user, rfl, rfl, rfl⟩ h1 hlt
  obtain ⟨output, hcall, herror, houtput⟩ : ∃ output, processMessageCall (Meter := Nat)
      env.chainId.toNat (directMessage env included tx) bought sub [] paid = .ok output ∧
      output.error = ended.val.error ∧ output.output = ended.val.output := by
    rw [processMessageCall_unfold, hfirst]
    refine ⟨_, bind_ok_iff.mpr ⟨ended, hended, rfl⟩, error_ofFrame _ _ _, ?_⟩
    unfold CallOutput.ofFrame
    dsimp only
    split <;> rfl
  have hgas : allocateGas TARGET_FORK tx included.intrinsicGas =
      ⟨tx.gas.toNat - included.intrinsicGas, 0⟩ := by
    have before : ¬TARGET_FORK ≥ .glamsterdam := by decide
    simp [allocateGas, before]
  have htarget : messageTarget included.sender
      ((TransactionState.ofBlock block).getAccount included.sender).nonce.toNat tx =
        .ok DEPLOYED_ADDRESS := by
    simp [messageTarget, direct]
  -- The settlement and the deletions cannot fail.
  obtain ⟨settled, gasUsed, hsettle⟩ : ∃ settled gasUsed, settleGas env output.state included.sender
      tx (output.gasLeft + output.reservoir) output.refund = .ok (settled, gasUsed) := by
    cases h : settleGas env output.state included.sender tx (output.gasLeft + output.reservoir)
        output.refund with
    | ok p => exact ⟨p.1, p.2, rfl⟩
    | error e =>
      obtain ⟨address, rfl⟩ := error_settleGas h
      have after : ¬TARGET_FORK < .dencun := by decide
      refine absurd ?_ (processTransaction_ne_balanceOverflow checked
        (by rwa [SupplyRoom, ite_eq_right after]) address)
      rw [processTransaction_of_lt_glamsterdam (by decide), runTransaction_unfold]
      simp only [htarget, hbought, hgas, hmessage, noDelegation, Except.mapError, bind, Except.bind]
      dsimp only [directMessage, sub, paid] at hcall ⊢
      simp only [hcall, h]
  obtain ⟨final, hdelete⟩ : ∃ final, deleteAccounts TARGET_FORK settled output = .ok final := by
    cases h : deleteAccounts TARGET_FORK settled output with
    | ok final => exact ⟨final, rfl⟩
    | error e => exact absurd h (deleteAccounts_ne_error settled output e)
  refine ⟨_, (processTransaction_of_lt_glamsterdam (by decide)).trans (runTransaction_eq_ok_iff.mpr
    ⟨DEPLOYED_ADDRESS, bought, directMessage env included tx, output, settled, gasUsed, final,
      htarget, hbought, by rw [hgas]; exact hmessage, by rw [hgas, noDelegation]; exact hcall,
      hsettle, hdelete, rfl⟩), ?_⟩
  have same : answer (bought.recordAccountRead DEPLOYED_ADDRESS) tx.data =
      answer (.ofBlock block) tx.data := good.2 _
  rcases ends with ⟨accepted, ok, returned⟩ | ⟨rejected, reverted, nothing⟩ | ⟨low, -⟩
  · refine .inl ⟨accepted, herror.trans ok, houtput.trans (returned.trans ?_)⟩
    exact congrArg wordBytes same
  · exact .inr ⟨rejected, herror.trans reverted, houtput.trans nothing⟩
  · exact absurd low enough

/-- A direct call by a user is a `UserTransaction`, unless the word that it reads is a Keccak-256
collision with the pinned code. -/
theorem userTransaction_of_direct (deployed : SystemDeployed (.ofBlock block))
    (h1 : 1 ≤ env.number) (hnum : env.number < 2 ^ 256) (user : included.sender ≠ SYSTEM_ADDRESS)
    (direct : tx.to = some DEPLOYED_ADDRESS) (noDelegation : tx.authorizations = [])
    (size : tx.data.size < 2 ^ 256)
    (apart : Accepted env.number tx.data →
      ¬Collides CODE (wordBytes (answer (.ofBlock block) tx.data)))
    (run : processTransaction env block included tx = .ok out) :
    UserTransaction env block included tx out := by
  refine ⟨run, ?_, fun _ => ⟨by simp [noDelegation], ?_⟩, fun h => absurd h (by decide)⟩
  · intro _ _ _ _ _ steps first hfirst frame hreached _
    rw [(reached_by_user deployed h1 hnum direct noDelegation size user steps first hfirst frame
      hreached).1]
    exact user
  · intro _ _ _ _ _ steps first hfirst frame hreached
    rcases (reached_by_user deployed h1 hnum direct noDelegation size user steps first hfirst frame
      hreached).2 with nothing | ⟨accepted, word⟩
    · rw [nothing]
      exact fun collision => codeHyp.hash_ne collision.2.symm
    · rw [word]
      exact apart accepted

end

end Eip2935BlockHashVerify.Proofs.UserCall
