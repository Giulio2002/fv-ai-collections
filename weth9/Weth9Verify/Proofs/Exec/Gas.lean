import Weth9Verify.Proofs.Exec.Getters
import Weth9Verify.Proofs.Exec.Payment

/-!
# Enough gas for any call (`Weth9Verify.Proofs.Exec.Gas`)

`gas_TREE` bounds the gas that a path through the code needs, and the two trees of the strings stay
within the same bound. So a call with 82,278 gas never runs out of it, whatever the state holds and
whatever the recipient of a withdrawal does.

The bound is enough, but not the least: the tree takes the highest price for each storage access.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (U256 toAddressMasked)
open EthLib.Execution.Blocks (Log)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Transactions (HasCodes)
open Weth9Verify.Evm
open Weth9Verify.Spec.Weth9
open Weth9Verify.Spec.System

/-- The outcome is a halt of the code itself: `STOP`, `RETURN` or `REVERT`. -/
def Act.Halts : Act → Prop
  | .revert | .done .. => True
  | _ => False

section

variable {bound : Nat} {runChild : MessageRunner TARGET_FORK Nat bound} {start last : Frame}
  {within : GasMeter.gasHeld start.gas ≤ bound}

/-- With enough gas, a run whose outcome is a halt of the code ends without an error, or reverts. -/
theorem Follows.halts {act : Act} {w : Bool} {c : Nat} (h : Follows act w c start)
    (halts : act.Halts) (gas : c ≤ start.gas)
    (account : w = true → start.state.getAccountOptional WETH ≠ none)
    (run : runFrame (step TARGET_FORK) (step_decreases TARGET_FORK) bound runChild start within =
      .ok last) : last.error = none ∨ last.error = some .revert := by
  have h := h.enough (runChild := runChild) gas account within
  cases act with
  | revert =>
    obtain ⟨last', run', error, -⟩ := h
    cases run.symm.trans run'
    exact .inr error
  | done =>
    obtain ⟨last', run', error, -⟩ := h
    cases run.symm.trans run'
    exact .inl error
  | _ => exact halts.elim

/-- So does a run that makes a payment, for any callee, if the state knows the code of the callee. -/
theorem Follows.pay_halts {wrote w : Bool} {store : Store} {logs : List Log} {dst value : U256}
    {rest c : Nat} {next : U256 → Store → U256 → Act}
    (h : Follows (.pay wrote store logs dst value rest false next) w c start)
    (halts : ∀ flag σ wei, (next flag σ wei).Halts)
    (known : ∃ receiver, Receives start.message.txEnv start.state (toAddressMasked dst) receiver)
    (gas : c ≤ start.gas) (account : start.state.getAccountOptional WETH ≠ none)
    (run : runFrame (step TARGET_FORK) (step_decreases TARGET_FORK) bound runChild start within =
      .ok last) : last.error = none ∨ last.error = some .revert := by
  have full : ¬Short w c start := by
    rintro ⟨short | none, -⟩
    · exact Nat.not_lt.mpr gas short
    · exact account none.2
  obtain ⟨mid, comes, running, -, cases⟩ := h.resolve_left full
  obtain ⟨within', eq⟩ := run_from (runChild := runChild) comes.path within
  rw [eq] at run
  rcases cases with ⟨-, none⟩ | ⟨-, after, eq, -, enough, f⟩ |
    ⟨-, -, sender, receiver, sent, resume, eq, -, -, -, enough, -, -, after⟩
  · obtain ⟨receiver, receives⟩ := known
    exact (none ⟨receiver, (receives_same comes.state).mpr receives⟩).elim
  · -- The EVM does not start the callee.
    rw [runFrame_of_step_eq_next running eq] at run
    exact f.halts (halts ..) (enough gas) nofun run
  · have lt := Nat.lt_of_lt_of_le (step_decreases TARGET_FORK running eq).1 within'
    cases ran : runChild sender _ lt with
    | error e =>
      rw [runFrame_of_runChild_eq_error running eq lt ran] at run
      cases run
    | ok child =>
      obtain ⟨after, resumed, -, -, -, -, left, f⟩ := after child.val
      rw [runFrame_of_step_eq_child running eq lt ran resumed] at run
      refine f.halts (halts ..) ?_ nofun run
      rw [left]
      exact Nat.le_trans (enough gas).2 (Nat.le_add_right _ _)

end

/-- **Gas.** A call to WETH9 with at least 82,278 gas, not under a STATICCALL, never runs out of gas,
and no other exceptional halt ends it. It succeeds, or a check of the code reverts it.

This covers every function, the fallback, and a withdrawal to any recipient. A recipient that fails
makes the withdrawal revert. -/
theorem gas_bound_holds {msg : Msg} {before : TransactionState} {sub : Substate} {ended : Frame}
    (calls : CallsWeth msg) (deployed : Deployed before) (codes : HasCodes before)
    (metadata : MetadataIntact before) (dynamic : msg.isStatic = false) (gas : 82278 ≤ msg.gas)
    (ends : Ends msg before sub ended) : ended.error = none ∨ Reverts before ended := by
  obtain ⟨entry, entrySub, last, entered, run, rfl⟩ := (ends_iff calls.2).mp ends
  have arrived := arrives deployed entered
  have account := account_of_deployed arrived.deployed
  have writes : ¬msg.isStatic = true := by rw [dynamic]; exact Bool.false_ne_true
  have h := follows calls entry entrySub (GasMeter.start msg.gas msg.reservoir)
  have halted : last.error = none ∨ last.error = some .revert := by
    cases action : decode msg.calldata with
    | withdraw wad =>
      rw [action] at h
      simp only [act] at h
      split at h
      · exact h.halts trivial gas (fun _ => account) run
      rename_i value
      split at h
      · exact h.halts trivial gas (fun _ => account) run
      obtain ⟨rfl, rfl⟩ := entered_of_noValue (Decidable.not_not.mp value) entered
      refine h.pay_halts (fun flag _ _ => by split <;> trivial) ?_ gas account run
      rw [masked_caller]
      exact receives_exists codes msg.txEnv msg.caller
    | name =>
      have h := follows_string calls entrySub (GasMeter.start msg.gas msg.reservoir)
        (entry := entry) (.inl ⟨action, rfl, by rw [arrived.store]; exact metadata.name⟩)
      split at h <;> exact h.halts trivial gas (fun _ => account) run
    | symbol =>
      have h := follows_string calls entrySub (GasMeter.start msg.gas msg.reservoir)
        (entry := entry) (.inr ⟨action, rfl, by rw [arrived.store]; exact metadata.symbol⟩)
      split at h <;> exact h.halts trivial gas (fun _ => account) run
    | _ =>
      rw [action] at h
      simp only [act] at h
      repeat' split at h
      all_goals first
        | contradiction
        | exact h.halts trivial gas (fun _ => account) run
  rcases halted with ok | failed
  · rw [rollbackOnError_of_error_eq_none ok]
    exact .inl ok
  · have error : (rollbackOnError before last).error = some .revert := by
      rcases rollbackOnError_cases before last with ⟨-, eq⟩ | ⟨-, eq⟩ <;> rw [eq] <;> exact failed
    obtain ⟨within, eq⟩ := ends
    exact .inr ⟨processMessage_reads_of_error eq (by rw [error]; rfl), error⟩

end Weth9Verify.Proofs.Exec
