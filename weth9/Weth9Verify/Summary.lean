import Weth9Verify.Proofs.Exec.Collision
import Weth9Verify.Proofs.Exec.Functions
import Weth9Verify.Proofs.Exec.Gas
import Weth9Verify.Proofs.Exec.Getters
import Weth9Verify.Proofs.Exec.Payment
import Weth9Verify.Proofs.System

/-!
# Verification Summary for `weth9`

Every final theorem, listed also in `Test/Axioms.lean`.

`<Mod>_<name>` proves exactly the locked statement `Weth9Verify.Spec.<Mod>.<name>`. All 39 obligations
of `Spec/obligations.json` are here, and none has a further hypothesis. `all_pinned_code_sizes` and the
eight theorems at the end are not obligations. Their statements are written out here, with no
definition from `Proofs/`.

Every theorem about a call is about the rules of one fork, `Evm.TARGET_FORK`, which is Fusaka. Mainnet
left that fork on 9 December 2025 (INACCURACY-10 in `docs/FINDINGS.md`).
-/

namespace Weth9Verify.Summary

theorem all_pinned_code_sizes : Weth9Verify.Code.Weth9.CODE.size = Weth9Verify.Code.Weth9.CODE_SIZE :=
  Weth9Verify.Proofs.System.all_pinned_code_sizes

/-! ## The functions: F-1 to F-7

Each theorem is about a call to WETH9 while it is deployed. A theorem about an effect is about a call
that succeeds. "With enough gas" also means that the sender holds the value that it sends, and that the
world has less than 2^256 wei.

A theorem that says that a call succeeds leaves out two kinds of calls: a STATICCALL, except to a getter
(INACCURACY-1), and ether sent to a function that is not payable (`Weth9_common_rejects_value`).
Section 6 of `docs/FINDINGS.md` lists every assumption. -/

/-- F-1, F-2, F-3, F-4, F-5, F-6, F-7. After a failed call the state reads as before, and the
caller gets no log. -/
theorem Weth9_common_failure_changes_nothing : Spec.Weth9.common_failure_changes_nothing :=
  Proofs.Exec.common_failure_changes_nothing_holds

/-- F-3, F-4, F-5, F-6, F-7. Every function except `deposit` and the fallback rejects ether. -/
theorem Weth9_common_rejects_value : Spec.Weth9.common_rejects_value :=
  Proofs.Exec.common_rejects_value_holds

/-- F-1. `deposit()`: `balanceOf[caller] += CALLVALUE`, the event `Deposit` (also for 0), no
data. -/
theorem Weth9_f1_deposit_effect : Spec.Weth9.f1_deposit_effect :=
  Proofs.Exec.f1_deposit_effect_holds

/-- F-1. With enough gas, `deposit()` succeeds for any caller and value. -/
theorem Weth9_f1_deposit_succeeds : Spec.Weth9.f1_deposit_succeeds :=
  Proofs.Exec.f1_deposit_succeeds_holds

/-- F-2. Calldata under 4 bytes, or with an unknown selector, does exactly the same. -/
theorem Weth9_f2_fallback_effect : Spec.Weth9.f2_fallback_effect :=
  Proofs.Exec.f2_fallback_effect_holds

/-- F-2. With enough gas, such a call succeeds. -/
theorem Weth9_f2_fallback_succeeds : Spec.Weth9.f2_fallback_succeeds :=
  Proofs.Exec.f2_fallback_succeeds_holds

/-- F-3. Debit first, then a CALL with `wad`, empty calldata and 2,300 gas (at most that if
`wad = 0`), which must succeed; then `Withdrawal`. -/
theorem Weth9_f3_withdraw_effect : Spec.Weth9.f3_withdraw_effect :=
  Proofs.Exec.f3_withdraw_effect_holds

/-- F-3. `balanceOf[caller] < wad` reverts. -/
theorem Weth9_f3_withdraw_rejects : Spec.Weth9.f3_withdraw_rejects :=
  Proofs.Exec.f3_withdraw_rejects_holds

/-- F-3. With enough gas, a covered withdrawal succeeds if the recipient accepts, and reverts if
it does not. -/
theorem Weth9_f3_withdraw_follows_payment : Spec.Weth9.f3_withdraw_follows_payment :=
  Proofs.Exec.f3_withdraw_follows_payment_holds

/-- F-4. `approve` overwrites the allowance, emits `Approval` and returns `true`. -/
theorem Weth9_f4_approve_effect : Spec.Weth9.f4_approve_effect :=
  Proofs.Exec.f4_approve_effect_holds

/-- F-4. With enough gas, `approve` succeeds. -/
theorem Weth9_f4_approve_succeeds : Spec.Weth9.f4_approve_succeeds :=
  Proofs.Exec.f4_approve_succeeds_holds

/-- F-5. Allowance, debit, credit, in this order; `Transfer`; `true`. A self-transfer keeps the
balance, if the balance and the allowance are in different slots (INACCURACY-9). -/
theorem Weth9_f5_transferFrom_effect : Spec.Weth9.f5_transferFrom_effect :=
  Proofs.Exec.f5_transferFrom_effect_holds

/-- F-5. Too low a balance, or too low a finite allowance of another caller, reverts. -/
theorem Weth9_f5_transferFrom_rejects : Spec.Weth9.f5_transferFrom_rejects :=
  Proofs.Exec.f5_transferFrom_rejects_holds

/-- F-5. With enough gas, every other `transferFrom` succeeds. -/
theorem Weth9_f5_transferFrom_succeeds : Spec.Weth9.f5_transferFrom_succeeds :=
  Proofs.Exec.f5_transferFrom_succeeds_holds

/-- F-6. As F-5 with `src = caller`; no allowance is mentioned at all. -/
theorem Weth9_f6_transfer_effect : Spec.Weth9.f6_transfer_effect :=
  Proofs.Exec.f6_transfer_effect_holds

/-- F-6. `balanceOf[caller] < wad` reverts. -/
theorem Weth9_f6_transfer_rejects : Spec.Weth9.f6_transfer_rejects :=
  Proofs.Exec.f6_transfer_rejects_holds

/-- F-6. With enough gas, every other `transfer` succeeds. -/
theorem Weth9_f6_transfer_succeeds : Spec.Weth9.f6_transfer_succeeds :=
  Proofs.Exec.f6_transfer_succeeds_holds

/-- F-7. `totalSupply` (= `B`), `balanceOf`, `allowance`, `decimals` return their values and
write nothing. -/
theorem Weth9_f7_words_effect : Spec.Weth9.f7_words_effect :=
  Proofs.Exec.f7_words_effect_holds

/-- F-7. `name` and `symbol` return the ABI encoding of their strings and write nothing, if slots 0
and 1 hold these strings (INACCURACY-6). -/
theorem Weth9_f7_strings_effect : Spec.Weth9.f7_strings_effect :=
  Proofs.Exec.f7_strings_effect_holds

/-- F-7. With enough gas, every getter succeeds, also under STATICCALL; `name` and `symbol` on the
same condition. -/
theorem Weth9_f7_getters_succeed : Spec.Weth9.f7_getters_succeed :=
  Proofs.Exec.f7_getters_succeed_holds

/-! ## The system: I-1 to I-7

A run is one message that anyone but WETH9 sends, with all its nested calls. Most theorems about a run
compare the state after it with the state before it. Only `System_i1_solvency_during_run` and
`System_i6_no_overflow` speak about moments inside a run. Of the theorems in this section, only
`System_i1_solvency_reachable` covers whole transactions. `transaction_keeps_the_invariants` below carries the
others over (INACCURACY-15).

Each theorem about a run, and each on I-7, assumes that WETH9 is deployed and solvent at the start.
`System_i1_solvency_reachable` proves that this holds in every reachable state.

A theorem that names `users` is about these accounts only, a list of all that take part. `S` is the sum
of their balances. To read it as the sum over all addresses, one more assumption about Keccak-256 is
needed (INACCURACY-9 in `docs/FINDINGS.md`).

A call "takes effect" if it succeeds and no failure around it rolls it back (`Effective` in `Spec/`). -/

/-- I-1. `CODE` has the size and the Keccak-256 hash given in SPEC.md. -/
theorem System_i1_documented_runtime : Spec.System.i1_documented_runtime :=
  Proofs.System.i1_documented_runtime

/-- I-1. A fresh deployment exists, and has `S = 0`. -/
theorem System_i1_base_case : Spec.System.i1_base_case :=
  Proofs.System.i1_base_case

/-- I-1. `S <= B` survives any message from outside, with all nested calls. -/
theorem System_i1_solvency_preserved : Spec.System.i1_solvency_preserved :=
  Proofs.System.i1_solvency_preserved

/-- I-1, I-5. `S <= B` in every frame that is not of WETH9, and `S + CALLVALUE <= B` when a call
to WETH9 starts. -/
theorem System_i1_solvency_during_run : Spec.System.i1_solvency_during_run :=
  Proofs.System.i1_solvency_during_run

/-- I-1, F-7. In every reachable state, and so after every transaction: code, `S <= B`, nothing stored
outside the metadata and the entries of `users`, metadata intact. -/
theorem System_i1_solvency_reachable : Spec.System.i1_solvency_reachable :=
  Proofs.System.i1_solvency_reachable

/-- I-2. `B - S` is not lower after a run than before it, and it is the same if no SELFDESTRUCT in the run
has WETH9 as its beneficiary. One that fails or is rolled back counts too, and then only the first half is
left (INACCURACY-14). -/
theorem System_i2_exact_flow : Spec.System.i2_exact_flow :=
  Proofs.System.i2_exact_flow

/-- I-2. A direct call that succeeds changes both `S` and `B` by `+CALLVALUE`, `-wad` or zero. For
`withdraw`, this assumes that meanwhile no other call enters WETH9 and no SELFDESTRUCT has it as its
beneficiary, not even one that is rolled back. -/
theorem System_i2_flow_by_function : Spec.System.i2_flow_by_function :=
  Proofs.System.i2_flow_by_function

/-- I-3. If a balance falls in a run, a call that was entitled to debit it, by an amount above zero, took
effect. `ledger_is_trace` adds the exact amounts. -/
theorem System_i3_no_unauthorised_debit : Spec.System.i3_no_unauthorised_debit :=
  Proofs.System.i3_no_unauthorised_debit

/-- I-3, I-4. A run changes only balances and allowances of the accounts that take part. After it, every
other slot holds what it held before (T-6). -/
theorem System_i3_storage_confined : Spec.System.i3_storage_confined :=
  Proofs.System.i3_storage_confined

/-- I-4. If no `approve` by the owner takes effect, an allowance is not higher after a run than before it, and
an unlimited one stays unlimited. -/
theorem System_i4_allowance_integrity : Spec.System.i4_allowance_integrity :=
  Proofs.System.i4_allowance_integrity

/-- I-4. The exact new value of every allowance after a direct call that succeeds, except `withdraw`,
whose recipient may call WETH9. -/
theorem System_i4_allowance_by_function : Spec.System.i4_allowance_by_function :=
  Proofs.System.i4_allowance_by_function

/-- I-5, F-3. Under any runner: all that WETH9 ever sends is the payment, from the debited state. -/
theorem System_i5_debits_before_paying : Spec.System.i5_debits_before_paying :=
  Proofs.System.i5_debits_before_paying

/-- I-5, F-3. Under any runner: a withdrawal that succeeds ends in the state that the callee left. -/
theorem System_i5_writes_nothing_after_paying : Spec.System.i5_writes_nothing_after_paying :=
  Proofs.System.i5_writes_nothing_after_paying

/-- I-5. Under any runner: WETH9 stays solvent, if it starts so and the callee keeps it solvent. -/
theorem System_i5_solvent_with_any_callee : Spec.System.i5_solvent_with_any_callee :=
  Proofs.System.i5_solvent_with_any_callee

/-- I-6. No addition to a balance wraps, at any depth of any run; derived from I-1. -/
theorem System_i6_no_overflow : Spec.System.i6_no_overflow :=
  Proofs.System.i6_no_overflow

/-- I-7. With enough gas, a holder that accepts a 2,300-gas transfer, whichever accounts and slots
are warm, can withdraw any part of its balance. `i7_redeemable_actual` covers every other holder
(INACCURACY-11). -/
theorem System_i7_redeemable : Spec.System.i7_redeemable :=
  Proofs.System.i7_redeemable

/-- I-7. With enough gas, a holder without code, not a precompile, can always withdraw. -/
theorem System_i7_plain_account_redeems : Spec.System.i7_plain_account_redeems :=
  Proofs.System.i7_plain_account_redeems

/-- I-7. After any run, a holder as in `System_i7_redeemable` can still withdraw as much (T-7), unless
a call that was entitled to debit it, by an amount above zero, took effect. `i7_no_lockout_actual` covers every
other holder. -/
theorem System_i7_no_lockout : Spec.System.i7_no_lockout :=
  Proofs.System.i7_no_lockout

/-- F-3, I-1, I-7. A run with an accepting recipient that succeeds, and one with a rejecting
recipient that reverts (A-1), both with gas that a real transaction can supply. -/
theorem System_NonVacuousWitnesses : Spec.System.NonVacuousWitnesses :=
  Proofs.System.NonVacuousWitnesses

/-! ## Beyond the obligations -/

section

open EthLib.Base (Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic (Reaches Step)
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Transactions (BlockGas HasCodes Included Transaction TransactionAll TransactionApart
  TransactionOutput checkInclusion processTransaction)
open Weth9Verify.Code.Weth9 (CODE)
open Weth9Verify.Evm (Reverts TARGET_FORK)
open Weth9Verify.Spec.Weth9 Weth9Verify.Spec.System

/-- I-3, I-4 and I-7 for a whole run, with amounts. The ledger after a run is the ledger before it, changed by
exactly the calls to WETH9 that take effect: each once, in the order in which they start, and each by exactly
the effect of its function. So nothing else lowers a balance or changes an allowance. -/
theorem ledger_is_trace {users : List Address} {run : Launch} {ended : Frame}
    (admissible : Admissible users run) (ends : run.EndsIn ended) :
    ∃ calls, Effective run.start ended calls ∧ Chain calls (storeOf run.before) (storeOf ended.state) :=
  Proofs.Exec.ledger_is_trace_holds admissible ends

/-- I-7, for every recipient (INACCURACY-11). With enough gas, a covered withdrawal always gets as far
as its payment. It succeeds if that payment does, and reverts if not.

The payment is the one that the run really sends, from its frame `sender`. So it starts with exactly
the accounts and slots warm that are warm at that moment. -/
theorem i7_redeemable_actual : ∃ minGas, minGas ≤ AFFORDABLE_GAS ∧
    ∀ users state owner wad, SlotsApart users → SystemDeployed state → HasCodes state →
      Solvent users state → owner ∈ users → wad ≤ balanceOf state owner →
      ∀ msg sub, Redeems owner wad msg → Runnable minGas msg state →
        ∃ sender receiver,
          (∃ (evm : Frame) (resume : Frame → Except EvmError Frame),
            Reaches (Step TARGET_FORK)
              (startFrame msg state sub (GasMeter.start msg.gas msg.reservoir)) evm ∧
            evm.running = true ∧
            step TARGET_FORK evm =
              .ok (.child sender (payment msg wad PAYMENT_GAS receiver) resume)) ∧
          ∀ paid,
            Ends (payment msg wad PAYMENT_GAS receiver) sender.state sender.substate.child paid →
            ∃ ended, Ends msg state sub ended ∧
              (paid.error = none → ended.error = none) ∧
              (paid.error ≠ none → Reverts state ended) :=
  Proofs.Exec.i7_redeemable_actual_holds

/-- I-7, no other account can prevent it (T-7), for every recipient. After any run, the holder can still
withdraw all that it could before, exactly as in `i7_redeemable_actual`, unless a call that
was entitled to debit it, by an amount above zero, took effect in the run. -/
theorem i7_no_lockout_actual : ∃ minGas, minGas ≤ AFFORDABLE_GAS ∧
    ∀ users run ended owner wad, Admissible users run → run.EndsIn ended →
      owner ∈ users → wad ≤ balanceOf run.before owner → HasCodes run.before →
      ∃ calls, Effective run.start ended calls ∧ ((∀ evm ∈ calls, ¬MayDebit owner evm) →
        ∀ msg sub, Redeems owner wad msg → Runnable minGas msg ended.state →
          ∃ sender receiver,
            (∃ (evm : Frame) (resume : Frame → Except EvmError Frame),
              Reaches (Step TARGET_FORK)
                (startFrame msg ended.state sub (GasMeter.start msg.gas msg.reservoir)) evm ∧
              evm.running = true ∧
              step TARGET_FORK evm =
                .ok (.child sender (payment msg wad PAYMENT_GAS receiver) resume)) ∧
            ∀ paid,
              Ends (payment msg wad PAYMENT_GAS receiver) sender.state sender.substate.child paid →
              ∃ last, Ends msg ended.state sub last ∧
                (paid.error = none → last.error = none) ∧
                (paid.error ≠ none → Reverts ended.state last)) :=
  Proofs.Exec.i7_no_lockout_actual_holds

/-- What a whole transaction does to WETH9 (INACCURACY-15). Around its message, a transaction buys gas,
applies authorizations, gives refunds, pays fees and deletes accounts. None of this changes the code or the
storage of WETH9, and it adds ether to WETH9 only if WETH9 is the fee recipient.

So the transaction does to WETH9 what one admissible run does, and it goes through exactly the frames of that
run. Every theorem about a run applies to that one. If the message halts before its first frame, there is no
frame and no such run, and the storage stays as it was. -/
theorem transaction_is_one_run {users : List Address} {env : BlockEnvironment TARGET_FORK}
    {block : BlockState} {used : BlockGas} {tx : Transaction} {included : Included} {out : TransactionOutput}
    (apart : SlotsApart users) (deployed : SystemDeployed (.ofBlock block))
    (solvent : Solvent users (.ofBlock block))
    (inclusion : checkInclusion env.chainId env used (.ofBlock block) tx = .ok included)
    (size : tx.data.size < 2 ^ 256) (ends : processTransaction env block included tx = .ok out)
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
        (env.coinbase ≠ WETH → etherHeld out.state = etherHeld ended.state)) :=
  Proofs.Exec.transaction_is_one_run_holds apart deployed solvent inclusion size ends codes within

/-- I-1 to I-4, I-6 and I-7 for a whole transaction, with all that it does before and after its message
(INACCURACY-15). `Every P` says that `P` holds of every frame that the transaction runs. -/
theorem transaction_keeps_the_invariants {users : List Address} {env : BlockEnvironment TARGET_FORK}
    {block : BlockState} {used : BlockGas} {tx : Transaction} {included : Included} {out : TransactionOutput}
    (apart : SlotsApart users) (deployed : SystemDeployed (.ofBlock block))
    (solvent : Solvent users (.ofBlock block))
    (inclusion : checkInclusion env.chainId env used (.ofBlock block) tx = .ok included)
    (size : tx.data.size < 2 ^ 256) (ends : processTransaction env block included tx = .ok out)
    (codes : TransactionApart CODE env block included tx out)
    (within : TransactionAll Nat (KnownUsers users) env block included tx out) :
    let before := TransactionState.ofBlock block
    let Every (P : Frame → Prop) := TransactionAll Nat P env block included tx out
    -- I-1. WETH9 is deployed and solvent after the transaction, and solvent whenever other code runs in it.
    SystemDeployed out.state ∧ Solvent users out.state ∧
    Every (fun evm => evm.message.currentTarget ≠ WETH → Solvent users evm.state) ∧
    -- I-6. No call to WETH9 that starts in it adds to a balance with a wrap.
    Every (fun evm => evm.message.currentTarget = WETH →
      evm = startFrame evm.message evm.state evm.substate evm.gas → AddsWithoutWrap evm) ∧
    -- I-2. `B - S` does not fall. It is the same if WETH9 gets no fees and no SELFDESTRUCT names it, not even
    -- one that fails (INACCURACY-14).
    etherHeld before + totalBalance users out.state ≤ etherHeld out.state + totalBalance users before ∧
    (env.coinbase ≠ WETH → Every (fun evm => ¬ForcesEther evm) →
      etherHeld before + totalBalance users out.state = etherHeld out.state + totalBalance users before) ∧
    -- T-6. Every slot that is no entry of `users` holds what it held before.
    (∀ slot, (∀ entry : Entry, entry.Within users → entry.slot ≠ slot) →
      storeOf out.state slot = storeOf before slot) ∧
    -- `calls` are the calls to WETH9 that take effect in the run of `transaction_is_one_run`. If there is no
    -- frame, there is no such call.
    ∃ calls,
      ((calls = [] ∧ ∀ P, Every P) ∨
        ∃ run ended, Admissible users run ∧ run.EndsIn ended ∧
          (∀ P, Every P ↔ ∀ evm, run.Visits evm → P evm) ∧ Effective run.start ended calls) ∧
      -- The ledger changes by exactly the effects of these calls, as in `ledger_is_trace`.
      Chain calls (storeOf before) (storeOf out.state) ∧
      -- I-3. If a balance falls, one of them was entitled to debit it.
      (∀ owner ∈ users, balanceOf out.state owner < balanceOf before owner →
        ∃ evm ∈ calls, MayDebit owner evm) ∧
      -- I-4. If none is an `approve` by the owner, an allowance does not rise, and an unlimited one stays. It
      -- does not change at all if none is a `transferFrom` by the spender either.
      (∀ owner ∈ users, ∀ spender ∈ users, (∀ evm ∈ calls, ¬Approves owner spender evm) →
        allowance out.state owner spender ≤ allowance before owner spender ∧
        (allowance before owner spender = UNLIMITED → allowance out.state owner spender = UNLIMITED) ∧
        ((∀ evm ∈ calls, ¬Spends owner spender evm) →
          allowance out.state owner spender = allowance before owner spender)) ∧
      -- I-7. If none may debit a holder, it can still withdraw all that it could before, if it accepts the
      -- payment as in `System_i7_redeemable`. For every other holder, `i7_redeemable_actual` applies to
      -- `out.state`, which meets its premises.
      (HasCodes before → HasCodes out.state ∧
        ∀ owner ∈ users, (∀ evm ∈ calls, ¬MayDebit owner evm) → ∀ wad, wad ≤ balanceOf before owner →
          CanRedeem AFFORDABLE_GAS owner wad out.state (AcceptsPayment wad out.state)) :=
  Proofs.Exec.transaction_keeps_the_invariants_holds apart deployed solvent inclusion size ends codes within

/-- I-5. All premises of `System_i5_solvent_with_any_callee` hold at once in one concrete withdrawal. It pays
more than zero wei, and its callee succeeds. So the premise about the callee, `KeepsSolvency`, can hold. -/
theorem i5_premises_have_a_witness : ∃ (users : List Address) (bound : Nat)
    (runChild : MessageRunner TARGET_FORK Nat bound) (msg : Msg) (entry : TransactionState)
    (sub : Substate) (gas : Nat) (ended : Frame),
    SlotsApart users ∧ CallsWeth msg ∧ Involves users msg ∧
      totalBalance users entry + msg.value.toNat ≤ etherHeld entry ∧
      (∀ sender sent paid, CallsOut runChild (startFrame msg entry sub gas) sender sent paid →
        KeepsSolvency users sender sent paid) ∧
      RunsWith runChild (startFrame msg entry sub gas) ended ∧ ended.error = none ∧
      ∃ sender sent paid, CallsOut runChild (startFrame msg entry sub gas) sender sent paid ∧
        paid.error = none ∧ 0 < sent.value :=
  Proofs.Exec.i5_premises_have_a_witness_holds

end

/-- A gas bound. A call to WETH9 with at least 82,278 gas, not under a STATICCALL, never runs out of
gas: it succeeds, or a check of the code reverts it. This covers every function, and a withdrawal to
any recipient. The bound is enough, but not the least. It holds at the gas prices of Fusaka. -/
theorem gas_bound {msg : Spec.Weth9.Msg} {before : EthLib.Execution.State.TransactionState}
    {sub : EthLib.Execution.Evm.Substate} {ended : Spec.Weth9.Frame}
    (calls : Spec.Weth9.CallsWeth msg) (deployed : Spec.Weth9.Deployed before)
    (codes : EthLib.Execution.Transactions.HasCodes before)
    (metadata : Spec.System.MetadataIntact before) (dynamic : msg.isStatic = false)
    (gas : 82278 ≤ msg.gas) (ends : Spec.Weth9.Ends msg before sub ended) :
    ended.error = none ∨ Evm.Reverts before ended :=
  Proofs.Exec.gas_bound_holds calls deployed codes metadata dynamic gas ends

/-- INACCURACY-9: why the specs assume `SlotsApart`. If a balance and an allowance shared a slot, a
successful `approve(guy, wad)` would set that balance to `wad`, without any ether. This is no
counterexample, because no such collision of Keccak-256 is known. -/
theorem approve_mints_of_collision {owner guy : EthLib.Base.Address} {wad : EthLib.Base.U256}
    {msg : Spec.Weth9.Msg} {before : EthLib.Execution.State.TransactionState}
    {sub : EthLib.Execution.Evm.Substate} {ended : Spec.Weth9.Frame}
    (calls : Spec.Weth9.CallsWeth msg) (deployed : Spec.Weth9.Deployed before)
    (asks : Spec.Weth9.decode msg.calldata = .approve guy wad)
    (ends : Spec.Weth9.Ends msg before sub ended) (ok : ended.error = none)
    (collision : Spec.Weth9.balanceSlot owner = Spec.Weth9.allowanceSlot msg.caller guy) :
    Spec.Weth9.balanceOf ended.state owner = wad :=
  Proofs.Exec.approve_mints_of_collision calls deployed asks ends ok collision

end Weth9Verify.Summary
