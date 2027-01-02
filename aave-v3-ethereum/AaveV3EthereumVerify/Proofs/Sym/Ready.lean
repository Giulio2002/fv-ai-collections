import AaveV3EthereumVerify.Proofs.Sym.Start
import EthLib.Execution.Proofs.Evm.Call.MissingCode
import EthLib.Execution.Proofs.Evm.Call.Funded
import EthLib.Execution.Proofs.Evm.Call.NoAccount
import EthLib.Execution.Proofs.Evm.Call.Overflow
import EthLib.Execution.Proofs.Evm.Call.StateAborts

/-!
# Every call from a real state has an outcome (`AaveV3EthereumVerify.Proofs.Sym.Ready`)

EthLib aborts a run only with an error of the state, and `Ready` excludes each of them. Then a run with enough
gas and with callees that keep to the limits cannot stop early.

`Lively` is liveness with a number for the gas, and about one run that has an outcome. So it also applies to a message that a
contract sends. The number is less than what one transaction may carry, since a proxy takes its share.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open AaveV3EthereumVerify.Spec

variable {p : Par} {M : Msg} {Q : Goal} {state entry : TransactionState} {substate entrySubstate : Substate}

theorem funded_of_entered (entered : Entered Spec.F M state substate entry entrySubstate) : Funded M state := by
  intro moves
  by_cases zero : M.value = 0
  · rw [zero]
    exact Nat.zero_le _
  rcases entered with ⟨no, -⟩ | ⟨-, moved, -⟩
  · exact absurd ⟨moves, zero⟩ no
  have same : startState Spec.F M state = state := by
    rcases startState_cases M state with ⟨old, -⟩ | ⟨-, h⟩
    · exact absurd old (by decide)
    · exact h
  rw [same] at moved
  refine Nat.le_of_not_lt fun less => ?_
  rw [TransactionState.moveEther_insufficient _ _ _ _ _ less] at moved
  cases moved

theorem completed_of_ready (ready : Ready M state)
    (entered : Entered Spec.F M state substate entry entrySubstate) : ∃ ended, Completed M state substate ended := by
  cases h : processMessage (Meter := Nat) Spec.F M state substate with
  | ok r => exact ⟨r.1, r.2, h⟩
  | error x =>
    exfalso
    obtain ⟨error, rfl⟩ := processMessage_eq_error ready.words h
    cases error with
    | noAccount a => exact processMessage_ne_noAccount ready.account a h
    | missingCode c => exact processMessage_ne_missingCode ready.codes c h
    | insufficientBalance a => exact processMessage_ne_insufficientBalance (funded_of_entered entered) a h
    | balanceOverflow a => exact processMessage_ne_balanceOverflow ready.supply a h

/-- With enough gas, callees that keep to `Modest` and no write in a static call, no run stops early. -/
theorem not_early {calls : List OutCall} {stopped : Frame} (modest : Modest calls)
    (enough : p.slack + p.lax + p.A + 64 * p.B + 2 ^ 22 + 64 ≤ M.gas) (live : M.isStatic = true → ¬Q.static) :
    ¬Early p M Q calls stopped := by
  rintro (⟨-, short⟩ | ⟨-, static, allowed⟩)
  · cases calls with
    | nil =>
      have := short.all
      have : uses [] = 0 := rfl
      omega
    | cons c rest =>
      have h1 := short.last (List.cons_ne_nil _ _)
      have h2 : uses (c :: rest).dropLast ≤ 2 ^ 22 := modest.gas
      omega
  · exact live static allowed

/-- The goal that a run does all that the script says, without an early stop. -/
def finishing (M : Msg) (state : TransactionState) (substate : Substate) (script : Script) : Goal where
  stop calls b := ∀ ended, Ends state b ended → (ended.error = none ∨ ended.error = some .revert) ∧
    Follows M state substate ended script calls
  sent _ _ := True
  wrote _ _ _ := True
  static := False

/-- Each run with at least `least` gas and at most 64 KiB of calldata does all that the script says, if `modest` holds of its
calls. -/
def Lively {α : Type} (least : Nat) (modest : List OutCall → Prop) (code : ByteArray) (covers : α → Msg → World → Prop)
    (script : α → Msg → World → Script) : Prop :=
  ∀ (request : α) (M : Msg) (state entry : TransactionState) (substate entrySubstate : Substate) (ended : Frame),
    CallOf code M → least ≤ M.gas → M.calldata.size ≤ 2 ^ 16 → Entered Spec.F M state substate entry entrySubstate →
    covers request M (.of entry M.currentTarget) → Completed M state substate ended →
    ∃ calls, Runs M state substate entry calls ended ∧
      (modest calls → (ended.error = none ∨ ended.error = some .revert) ∧
        Follows M state substate ended (script request M (.of entry M.currentTarget)) calls)

/-- The largest number that the liveness statements of `Spec/` allow as the gas that is enough, and the gas of the
witnesses. The proofs work for any number from 15,000,000 on, so if `Spec/` takes another one, change only this line. -/
abbrev GAS_BOUND : Nat := CALL_GAS

/-- What the specification allows is enough then. -/
theorem Lively.finishes {α : Type} {least : Nat} {modest : List OutCall → Prop} {code : ByteArray}
    {covers : α → Msg → World → Prop} {script : α → Msg → World → Script} (h : Lively least modest code covers script)
    (le : least ≤ GAS_BOUND := by decide) : FinishesIf modest code covers script := by
  refine ⟨least, le, fun request M state entry substate entrySubstate call enough ready entered hc => ?_⟩
  obtain ⟨ended, completed⟩ := completed_of_ready ready entered
  obtain ⟨calls, runs, follows⟩ := h request M state entry substate entrySubstate ended call enough ready.calldata entered hc
    completed
  exact ⟨calls, ended, completed, runs, follows⟩

/-- Liveness from the tree of the code, for calldata and replies of at most 64 KiB. -/
theorem lively_of {α : Type} {code : ByteArray} {covers : α → Msg → World → Prop}
    {script : α → Msg → World → Script} (n : Nat) (is : p.pr.Is code) (limits : p.L = { calldata := 2 ^ 16, reply := 2 ^ 16 })
    (gas : p.slack + p.lax + p.A + 64 * p.B + 2 ^ 22 + 64 ≤ 14500000)
    (tree : ∀ (request : α) (M : Msg) (state entry : TransactionState) (substate entrySubstate : Substate),
      CallOf code M → Entered Spec.F M state substate entry entrySubstate →
      covers request M (.of entry M.currentTarget) → (explore p (fun _ => false) n {}).Meets p M
        (finishing M state substate (script request M (.of entry M.currentTarget))) entry entrySubstate.logs) :
    Lively 14500000 Modest code covers script := by
  intro request M state entry substate entrySubstate ended call enough small entered hc completed
  have holds : p.Holds M := by
    constructor <;> rw [limits]
    · exact small
    · decide
    · decide
  obtain ⟨calls, stopped, runs, rest⟩ := outcome (p := p)
    (Q := finishing M state substate (script request M (.of entry M.currentTarget)))
    ⟨by rw [call.code]; exact is, call.gas⟩ holds n (fun _ _ => trivial) (tree request M state entry substate entrySubstate
      call entered hc) call.noPrecompile entered completed
  refine ⟨calls, runs, fun modest => ?_⟩
  obtain ⟨-, ends, why⟩ := rest (Runs.real_of runs (by rw [limits]; exact modest.replies) (by rw [limits]))
  rcases why with early | stop
  · exact absurd early (not_early modest (by omega) fun _ h => h)
  · exact stop ended ends

end AaveV3EthereumVerify.Proofs.Sym
