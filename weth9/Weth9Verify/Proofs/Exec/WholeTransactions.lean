import EthLib.Execution.Proofs.Transactions.Codes
import Weth9Verify.Proofs.Exec.Effective
import Weth9Verify.Proofs.Exec.Transactions

/-!
# The invariants for a whole transaction (`Weth9Verify.Proofs.Exec.WholeTransactions`)

Around its message, a transaction buys gas, applies authorizations, gives refunds, pays fees and deletes
accounts. None of this changes the storage of WETH9, and it adds ether only if WETH9 is the fee recipient. So
a transaction does to WETH9 what one admissible run with the same frames does, and the theorems about runs
carry over (INACCURACY-15).
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (Address U256 bind_ok_iff)
open EthLib.Execution.Evm EthLib.Execution.State EthLib.Execution.Transactions
open Weth9Verify.Evm Weth9Verify.Code.Weth9 Weth9Verify.Spec.Weth9 Weth9Verify.Spec.System

variable {users : List Address}

/-- The message of a transaction, once its authorizations are applied, is an admissible run with the same
frames. If it halts before its first frame, it has no frame and changes nothing. -/
theorem message_is_one_run (apart : SlotsApart users) {chainId : Nat} {message : Msg}
    {state : TransactionState} {sub : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {output : CallOutput} (origin : FromTransaction message)
    (deployed : Deployed state) (solvent : Solvent users state)
    (delegations : ∀ auth ∈ auths, ¬Collides CODE (delegationCode auth))
    (within : CallAll (Meter := Nat) (fun evm => KnownUsers users evm ∧ ¬Collides CODE evm.output)
      chainId message state sub auths paid)
    (calls : processMessageCall (Meter := Nat) chainId message state sub auths paid = .ok output) :
    ((∀ P : Frame → Prop, CallAll (Meter := Nat) P chainId message state sub auths paid) ∧
      storeOf output.state = storeOf state ∧ etherHeld output.state = etherHeld state) ∨
    ∃ run ended, Admissible users run ∧ run.EndsIn ended ∧
      (∀ P : Frame → Prop, CallAll (Meter := Nat) P chainId message state sub auths paid ↔
        ∀ evm, run.Visits evm → P evm) ∧
      run.msg.caller = message.caller ∧ run.msg.target = message.target ∧
      run.msg.value = message.value ∧ run.msg.calldata = message.calldata ∧
      storeOf run.before = storeOf state ∧ etherHeld run.before = etherHeld state ∧
      storeOf output.state = storeOf ended.state ∧ etherHeld output.state = etherHeld ended.state := by
  have hyp := codeHyp deployed
  rcases processMessageCall_ok_cases calls with ⟨_, read, halts, _, rfl⟩ | ⟨first, prepared, ended⟩
  · exact .inl ⟨fun _ first start => (nomatch halts.symm.trans start), rfl, rfl⟩
  refine .inr ?_
  obtain ⟨keeps, runs, names⟩ := prepareFirstFrame_keepsAt hyp origin.recipient delegations prepared
  obtain ⟨-, -, sameTarget, current⟩ := substate_prepareFirstFrame prepared
  have same := firstFrame_sameWeth deployed delegations prepared
  have deployed₂ : Deployed first.state := (keeps deployed).1
  obtain ⟨⟨_, _, _, fields⟩, -, -⟩ := prepareFirstFrame_fields prepared
  have gas : first.message.gas = first.meter := by rw [fields]; rfl
  have callerEq : first.message.caller = message.caller := by rw [fields]
  have valueEq : first.message.value = message.value := by rw [fields]
  have dataEq : first.message.calldata = message.calldata := by rw [fields]
  have outside : FromOutside first.message :=
    { sender := by rw [callerEq]; exact origin.sender
      precompiles := by rw [fields]; exact origin.precompiles
      ordinary := fun here => by
        have called : message.target = some WETH := by
          cases goal : message.target with
          | none => exact absurd (sameTarget.trans goal) (runs deployed here).2
          | some address => rw [origin.recipient address goal, ← current, here]
        exact firstFrame_callsWeth deployed delegations (origin.ordinary called) prepared
      creation := fun none => (names (sameTarget.symm.trans none)).trans
        (origin.creates (sameTarget.symm.trans none)) }
  have solvent₂ : Solvent users first.state := by
    unfold Solvent at solvent ⊢
    rw [totalBalance_eq] at solvent ⊢
    rw [same.store, same.ether]; exact solvent
  have frames : ∀ P : Frame → Prop, CallAll (Meter := Nat) P chainId message state sub auths paid ↔
      ∀ evm, RunReaches TARGET_FORK Nat first.start evm → P evm := fun P =>
    ⟨fun all evm => all first prepared evm, fun all other start evm => by
      obtain rfl : other = first := Except.ok.inj (start.symm.trans prepared)
      exact all evm⟩
  clear prepared keeps runs names current fields
  obtain ⟨msg, before, substate, refund, meter, held⟩ := first
  dsimp only at *
  subst gas
  have visits : ∀ P : Frame → Prop, CallAll (Meter := Nat) P chainId message state sub auths paid ↔
      ∀ evm, (Launch.mk msg before substate).Visits evm → P evm := frames
  have known := (visits _).1 within
  refine ⟨⟨msg, before, substate⟩, ?_⟩
  rcases ended with ⟨kind, evm, used, ran, rfl⟩ | ⟨_, kind, evm, used, ran, rfl⟩ <;>
  · refine ⟨evm, ⟨deployed₂, solvent₂, outside, apart, fun evm hits => (known evm hits).1,
      fun evm hits => (known evm hits).2⟩, ?_, visits, callerEq, sameTarget, valueEq, dataEq, same.store,
      same.ether, by rw [state_ofFrame], by rw [state_ofFrame]⟩
    show (match msg.target with
      | some _ => Ends msg before substate evm
      | none => ∃ within, processCreateMessage (Meter := Nat) TARGET_FORK msg before substate =
          .ok ⟨evm, within⟩)
    rw [sameTarget.trans kind]
    exact ⟨used, ran⟩

section

variable {env : BlockEnvironment TARGET_FORK} {block : BlockState} {used : BlockGas} {tx : Transaction}
  {included : Included} {out : TransactionOutput}

/-- A transaction that a block may include does to WETH9 what one admissible run with the same frames
does, except that fees can add ether if WETH9 is the fee recipient. If its message halts before the first
frame, there is no such run, and the ledger stays as it was. The code of WETH9 stays in either case. -/
theorem transaction_is_one_run_holds (apart : SlotsApart users) (deployed : SystemDeployed (.ofBlock block))
    (solvent : Solvent users (.ofBlock block))
    (inclusion : checkInclusion env.chainId env used (.ofBlock block) tx = .ok included)
    (size : tx.data.size < 2 ^ 256) (h : processTransaction env block included tx = .ok out)
    (codes : TransactionApart CODE env block included tx out)
    (within : TransactionAll Nat (KnownUsers users) env block included tx out) :
    SystemDeployed out.state ∧
    (((∀ P : Frame → Prop, TransactionAll Nat P env block included tx out) ∧
        storeOf out.state = storeOf (.ofBlock block) ∧
        etherHeld (.ofBlock block) ≤ etherHeld out.state ∧
        (env.coinbase ≠ WETH → etherHeld out.state = etherHeld (.ofBlock block))) ∨
      ∃ run ended, Admissible users run ∧ run.EndsIn ended ∧
        (∀ P : Frame → Prop, TransactionAll Nat P env block included tx out ↔
          ∀ evm, run.Visits evm → P evm) ∧
        run.msg.caller = included.sender ∧ run.msg.target = tx.to ∧
        run.msg.value = tx.value ∧ (tx.to ≠ none → run.msg.calldata = tx.data) ∧
        storeOf run.before = storeOf (.ofBlock block) ∧
        etherHeld run.before = etherHeld (.ofBlock block) ∧
        storeOf out.state = storeOf ended.state ∧ etherHeld ended.state ≤ etherHeld out.state ∧
        (env.coinbase ≠ WETH → etherHeld out.state = etherHeld ended.state)) := by
  refine ⟨(transaction_flow apart deployed solvent inclusion size h codes within).1, ?_⟩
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
  -- Before the message: the purchase of gas changes only the sender.
  have same₁ : SameWeth (.ofBlock block) bought' :=
    .of_outside (sameOutside_buyGas buys) (by simpa using Ne.symm other)
  have deployed₁ : Deployed bought' := (keepsAt_buyGas hyp buys deployed).1
  have fresh : WETH ∉ bought'.createdAccounts := by
    obtain ⟨mid, nonce, fee⟩ := bind_ok_iff.mp buys
    rw [TransactionState.createdAccounts_modifyState fee,
      TransactionState.createdAccounts_modifyState nonce]
    simp [TransactionState.ofBlock]
  have solvent₁ : Solvent users bought' := by
    unfold Solvent at solvent ⊢
    rw [totalBalance_eq] at solvent ⊢
    rw [same₁.store, same₁.ether]; exact solvent
  have origin := fromTransaction
    (reservoir := (allocateGas TARGET_FORK tx included.intrinsicGas).reservoir) rfl other size named sends
  -- After the message: fees can raise the ether, and the account of WETH9 is not deleted.
  obtain ⟨deployed₂, -, fresh₂⟩ := message_flow apart origin deployed₁ solvent₁ fresh delegations
    (fun first prepared evm hits =>
      { users := within run first prepared evm hits
        code := outputs run first prepared evm hits
        calls := fun _ => trivial
        forces := fun _ => trivial }) calls
  have deployed₃ : KeepsAt WETH CODE output'.state settled' := keepsAt_settleGas hyp settles
  obtain ⟨-, -, -, paid, -⟩ := settleGas_accounts settles WETH
  have same₃ : SameWeth settled' out.state := .of_outside outside (by
    rw [Std.ExtTreeSet.mem_toList, createdAccounts_settleGas settles]
    exact fresh₂)
  have storeEnd : storeOf out.state = storeOf output'.state :=
    same₃.store.trans (funext fun slot => congrFun (deployed₃ deployed₂).2 _)
  have etherEnd : etherHeld output'.state ≤ etherHeld out.state := by
    rw [same₃.ether]
    show (output'.state.getAccount WETH).balance.toNat ≤ (settled'.getAccount WETH).balance.toNat
    omega
  have etherSame : env.coinbase ≠ WETH → etherHeld out.state = etherHeld output'.state := fun away => by
    rw [ite_eq_right other, ite_eq_right away] at paid
    rw [same₃.ether]; exact paid
  -- The frames of the transaction are those of its message.
  have frames : ∀ P : Frame → Prop, TransactionAll Nat P env block included tx out ↔
      CallAll (Meter := Nat) P env.chainId.toNat _ bought' _ tx.authorizations _ := fun P =>
    ⟨fun all => all run, fun all _ _ _ _ _ other => by
      obtain rfl := Except.ok.inj (other.1.symm.trans run.1)
      obtain rfl := Except.ok.inj (other.2.1.symm.trans run.2.1)
      obtain rfl := Except.ok.inj (other.2.2.1.symm.trans run.2.2.1)
      exact all⟩
  rcases message_is_one_run apart origin deployed₁ solvent₁ delegations (fun first prepared evm hits =>
      ⟨within run first prepared evm hits, outputs run first prepared evm hits⟩) calls with
    ⟨none, store, ether⟩ |
    ⟨launch, ended, admissible, ends, visits, caller, goal, value, data, store₀, ether₀, store₁, ether₁⟩
  · refine .inl ⟨fun P => (frames P).2 (none P), storeEnd.trans (store.trans same₁.store), ?_⟩
    rw [← same₁.ether, ← ether]; exact ⟨etherEnd, etherSame⟩
  · have fromTx : message'.value = tx.value ∧ (tx.to ≠ none → message'.calldata = tx.data) := by
      unfold transactionMessage at sends
      cases recipient : tx.to <;> rw [recipient] at sends <;> cases sends
      · exact ⟨rfl, fun some => absurd rfl some⟩
      · exact ⟨rfl, fun _ => rfl⟩
    have sender : message'.caller = included.sender := caller_transactionMessage sends
    have recipient : message'.target = tx.to := (target_transactionMessage sends).1
    exact .inr ⟨launch, ended, admissible, ends, fun P => (frames P).trans (visits P),
      caller.trans sender, goal.trans recipient, value.trans fromTx.1,
      fun called => data.trans (fromTx.2 called), store₀.trans same₁.store, ether₀.trans same₁.ether,
      storeEnd.trans store₁, ether₁ ▸ etherEnd, fun away => (etherSame away).trans ether₁⟩

theorem balanceOf_same {s t : TransactionState} (same : storeOf s = storeOf t) (owner : Address) :
    balanceOf s owner = balanceOf t owner := congrFun same _

theorem allowance_same {s t : TransactionState} (same : storeOf s = storeOf t) (owner spender : Address) :
    allowance s owner spender = allowance t owner spender := congrFun same _

/-- I-1 to I-4, I-6 and I-7 for a whole transaction. `Every P` says that `P` holds of every frame that the
transaction runs. `calls` are the calls to WETH9 in it that take effect. -/
theorem transaction_keeps_the_invariants_holds (apart : SlotsApart users)
    (deployed : SystemDeployed (.ofBlock block)) (solvent : Solvent users (.ofBlock block))
    (inclusion : checkInclusion env.chainId env used (.ofBlock block) tx = .ok included)
    (size : tx.data.size < 2 ^ 256) (h : processTransaction env block included tx = .ok out)
    (codes : TransactionApart CODE env block included tx out)
    (within : TransactionAll Nat (KnownUsers users) env block included tx out) :
    let before := TransactionState.ofBlock block
    let Every (P : Frame → Prop) := TransactionAll Nat P env block included tx out
    SystemDeployed out.state ∧ Solvent users out.state ∧
    Every (fun evm => evm.message.currentTarget ≠ WETH → Solvent users evm.state) ∧
    Every (fun evm => evm.message.currentTarget = WETH →
      evm = startFrame evm.message evm.state evm.substate evm.gas → AddsWithoutWrap evm) ∧
    etherHeld before + totalBalance users out.state ≤ etherHeld out.state + totalBalance users before ∧
    (env.coinbase ≠ WETH → Every (fun evm => ¬ForcesEther evm) →
      etherHeld before + totalBalance users out.state = etherHeld out.state + totalBalance users before) ∧
    (∀ slot, (∀ entry : Entry, entry.Within users → entry.slot ≠ slot) →
      storeOf out.state slot = storeOf before slot) ∧
    ∃ calls,
      ((calls = [] ∧ ∀ P, Every P) ∨
        ∃ run ended, Admissible users run ∧ run.EndsIn ended ∧
          (∀ P, Every P ↔ ∀ evm, run.Visits evm → P evm) ∧ Effective run.start ended calls) ∧
      Chain calls (storeOf before) (storeOf out.state) ∧
      (∀ owner ∈ users, balanceOf out.state owner < balanceOf before owner →
        ∃ evm ∈ calls, MayDebit owner evm) ∧
      (∀ owner ∈ users, ∀ spender ∈ users, (∀ evm ∈ calls, ¬Approves owner spender evm) →
        allowance out.state owner spender ≤ allowance before owner spender ∧
        (allowance before owner spender = UNLIMITED → allowance out.state owner spender = UNLIMITED) ∧
        ((∀ evm ∈ calls, ¬Spends owner spender evm) →
          allowance out.state owner spender = allowance before owner spender)) ∧
      (HasCodes before → HasCodes out.state ∧
        ∀ owner ∈ users, (∀ evm ∈ calls, ¬MayDebit owner evm) → ∀ wad, wad ≤ balanceOf before owner →
          CanRedeem AFFORDABLE_GAS owner wad out.state (AcceptsPayment wad out.state)) := by
  intro before Every
  obtain ⟨after, flows⟩ := transaction_flow apart deployed solvent inclusion size h codes within
  have sound : Solvent users out.state := flows.solvent (by unfold Solvent at solvent; omega)
  -- I-7 follows from I-3, for any list of calls.
  have redeems : ∀ calls : List Frame, (∀ owner ∈ users, balanceOf out.state owner < balanceOf before owner →
      ∃ evm ∈ calls, MayDebit owner evm) → HasCodes before → HasCodes out.state ∧
        ∀ owner ∈ users, (∀ evm ∈ calls, ¬MayDebit owner evm) → ∀ wad, wad ≤ balanceOf before owner →
          CanRedeem AFFORDABLE_GAS owner wad out.state (AcceptsPayment wad out.state) := by
    intro calls debits known
    have known' : HasCodes out.state := (processTransaction_hasCodes h known).1
    refine ⟨known', fun owner mem quiet wad covered msg sub redeems accepts runnable => ?_⟩
    have kept : balanceOf before owner ≤ balanceOf out.state owner := BitVec.not_lt.mp fun less =>
      let ⟨evm, listed, may⟩ := debits owner mem less
      quiet evm listed may
    exact redeem sub (account_of_deployed after) sound mem (BitVec.le_trans covered kept) redeems
      (receives_exists known' msg.txEnv msg.caller) accepts
      { runnable with enough := Nat.le_trans affordable runnable.enough }
  refine ⟨after, sound, ?_⟩
  rcases (transaction_is_one_run_holds apart deployed solvent inclusion size h codes within).2 with
    ⟨none, store, ether, same⟩ |
    ⟨run, ended, admissible, ends, frames, -, -, -, -, store₀, ether₀, store₁, ether₁, same⟩
  · -- No frame runs, and nothing is written.
    have debits : ∀ owner ∈ users, balanceOf out.state owner < balanceOf before owner →
        ∃ evm ∈ ([] : List Frame), MayDebit owner evm := fun owner _ less => by
      rw [balanceOf_same store owner] at less
      exact absurd less (BitVec.lt_irrefl _)
    refine ⟨none _, none _, ?_, fun away _ => ?_, fun slot _ => by rw [store], [], .inl ⟨rfl, none⟩, store,
      debits, fun owner _ spender _ _ => ?_, redeems _ debits⟩
    · rw [totalBalance_eq, totalBalance_eq, store]; exact Nat.add_le_add_right ether _
    · rw [totalBalance_eq, totalBalance_eq, store, same away]
    · rw [allowance_same store owner spender]; exact ⟨BitVec.le_refl _, id, fun _ => rfl⟩
  · have flow := i2_exact_flow_holds users run ended admissible ends
    rw [totalBalance_eq, totalBalance_eq, store₀, ← store₁, ether₀] at flow
    obtain ⟨calls, list, chain⟩ := ledger_is_trace_holds admissible ends
    have changes := changes_need_effective_calls admissible ends list
    rw [store₀, ← store₁] at chain changes
    refine ⟨(frames _).2 fun evm visits => (i1_solvency_during_run_holds users run evm admissible).1 visits,
      (frames _).2 fun evm visits here starts =>
        i6_no_overflow_holds users run evm admissible ⟨visits, here, starts⟩,
      ?_, fun away calm => ?_, changes.confined, calls, .inr ⟨run, ended, admissible, ends, frames, list⟩,
      chain, changes.debit, changes.allowance, redeems _ changes.debit⟩
    · rw [totalBalance_eq, totalBalance_eq]; exact flow.1.trans (Nat.add_le_add_right ether₁ _)
    · rw [totalBalance_eq, totalBalance_eq, same away]; exact flow.2 ((frames _).1 calm)

end

end Weth9Verify.Proofs.Exec
