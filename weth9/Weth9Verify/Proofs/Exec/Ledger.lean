import Weth9Verify.Spec.System

/-!
# Sums over the ledger (`Weth9Verify.Proofs.Exec.Ledger`)

How each effect of the specification changes the sum of the balances of a set of users.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (Address U256)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open Weth9Verify.Evm
open Weth9Verify.Spec.Weth9
open Weth9Verify.Spec.System

/-- The sum of the balances of `users`, in a storage of WETH9. -/
def total (users : List Address) (σ : Store) : Nat :=
  (users.map fun owner => (σ (balanceSlot owner)).toNat).sum

theorem totalBalance_eq (users : List Address) (state : TransactionState) :
    totalBalance users state = total users (storeOf state) := rfl

theorem Store.set_same (σ : Store) (slot value : U256) : σ.set slot value slot = value :=
  ite_eq_left rfl

theorem Store.set_other (σ : Store) {slot other : U256} (value : U256) (h : other ≠ slot) :
    σ.set slot value other = σ other :=
  ite_eq_right h

/-- One changed term changes a sum by the difference. -/
theorem sum_change {α : Type} (f g : α → Nat) (a : α) : ∀ l : List α, l.Nodup → a ∈ l →
    (∀ b ∈ l, b ≠ a → g b = f b) → (l.map g).sum + f a = (l.map f).sum + g a
  | x :: l, nodup, mem, same => by
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp nodup
    simp only [List.map_cons, List.sum_cons]
    by_cases h : x = a
    · subst h
      have : l.map g = l.map f := List.map_congr_left fun b hb =>
        same b (List.mem_cons_of_mem _ hb) fun e => fresh (e ▸ hb)
      rw [this]
      omega
    · have rest := sum_change f g a l nodup ((List.mem_cons.mp mem).resolve_left (Ne.symm h))
        fun b hb => same b (List.mem_cons_of_mem _ hb)
      have := same x List.mem_cons_self h
      omega

section

variable {users : List Address} {owner spender src dst caller : Address} {σ τ : Store} {wad : U256}

theorem SlotsApart.balance_inj (apart : SlotsApart users) (ho : owner ∈ users) (hs : src ∈ users)
    (h : balanceSlot owner = balanceSlot src) : owner = src := by
  have := apart.distinct (.balance owner) (.balance src) ho hs h
  cases this
  rfl

theorem SlotsApart.allowance_ne (apart : SlotsApart users) (ho : owner ∈ users)
    (hs : spender ∈ users) (hb : src ∈ users) : allowanceSlot owner spender ≠ balanceSlot src := by
  intro h
  have := apart.distinct (.allowance owner spender) (.balance src) ⟨ho, hs⟩ hb h
  cases this

theorem total_congr (same : ∀ owner ∈ users, σ (balanceSlot owner) = τ (balanceSlot owner)) :
    total users σ = total users τ := by
  unfold total
  rw [List.map_congr_left fun owner mem => by rw [same owner mem]]

/-- A write to the balance of `owner`. -/
theorem total_set (apart : SlotsApart users) (mem : owner ∈ users) (value : U256) :
    total users (σ.set (balanceSlot owner) value) + (σ (balanceSlot owner)).toNat =
      total users σ + value.toNat := by
  have := sum_change (fun o => (σ (balanceSlot o)).toNat)
    (fun o => (σ.set (balanceSlot owner) value (balanceSlot o)).toNat) owner users apart.nodup mem
    fun other hother ne => by
      rw [Store.set_other σ value fun h => ne (SlotsApart.balance_inj apart hother mem h)]
  rwa [Store.set_same] at this

/-- A write to an allowance of `users`. -/
theorem total_setAllowance (apart : SlotsApart users) (ho : owner ∈ users) (hs : spender ∈ users)
    (value : U256) : total users (σ.set (allowanceSlot owner spender) value) = total users σ :=
  total_congr fun _ mem =>
    Store.set_other σ value (SlotsApart.allowance_ne apart ho hs mem).symm

theorem balance_le_total (mem : owner ∈ users) (σ : Store) :
    (σ (balanceSlot owner)).toNat ≤ total users σ := by
  unfold total
  induction users with
  | nil => cases mem
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · omega
    · have := ih mem
      omega

theorem total_debit (apart : SlotsApart users) (mem : owner ∈ users)
    (covered : wad ≤ σ (balanceSlot owner)) :
    total users (debit owner wad σ) + wad.toNat = total users σ := by
  have := total_set (σ := σ) apart mem (σ (balanceSlot owner) - wad)
  rw [BitVec.toNat_sub_of_le covered] at this
  have : wad.toNat ≤ (σ (balanceSlot owner)).toNat := covered
  unfold debit
  omega

theorem total_credit_le (apart : SlotsApart users) (mem : owner ∈ users) :
    total users (credit owner wad σ) ≤ total users σ + wad.toNat := by
  have := total_set (σ := σ) apart mem (σ (balanceSlot owner) + wad)
  rw [BitVec.toNat_add] at this
  have := Nat.mod_le ((σ (balanceSlot owner)).toNat + wad.toNat) (2 ^ 256)
  unfold credit
  omega

theorem total_credit (apart : SlotsApart users) (mem : owner ∈ users)
    (fits : (σ (balanceSlot owner)).toNat + wad.toNat < 2 ^ 256) :
    total users (credit owner wad σ) = total users σ + wad.toNat := by
  have := total_set (σ := σ) apart mem (σ (balanceSlot owner) + wad)
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt fits] at this
  unfold credit
  omega

theorem total_spend (apart : SlotsApart users) (hs : src ∈ users) (hc : caller ∈ users) :
    total users (spendAllowance caller src wad σ) = total users σ := by
  unfold spendAllowance
  split
  · exact total_setAllowance apart hs hc _
  · rfl

/-- The allowance is not a balance, so the balance of `src` is the same after it is spent. -/
theorem spend_balance (apart : SlotsApart users) (hs : src ∈ users) (hc : caller ∈ users)
    (ho : owner ∈ users) :
    spendAllowance caller src wad σ (balanceSlot owner) = σ (balanceSlot owner) := by
  unfold spendAllowance
  split
  · exact Store.set_other σ _ (SlotsApart.allowance_ne apart hs hc ho).symm
  · rfl

/-- After the debit, the balance of `dst` has room for `wad`, if the sum of the balances fits. -/
theorem room_after_debit (apart : SlotsApart users) (hs : src ∈ users) (hd : dst ∈ users)
    (covered : wad ≤ σ (balanceSlot src)) :
    (debit src wad σ (balanceSlot dst)).toNat + wad.toNat ≤ total users σ := by
  have := total_debit apart hs covered
  have := balance_le_total hd (debit src wad σ)
  omega

theorem total_move (apart : SlotsApart users) (hs : src ∈ users) (hd : dst ∈ users)
    (covered : wad ≤ σ (balanceSlot src)) (fits : total users σ < 2 ^ 256) :
    total users (credit dst wad (debit src wad σ)) = total users σ := by
  rw [total_credit apart hd (Nat.lt_of_le_of_lt (room_after_debit apart hs hd covered) fits)]
  exact total_debit apart hs covered

theorem total_move_le (apart : SlotsApart users) (hs : src ∈ users) (hd : dst ∈ users)
    (covered : wad ≤ σ (balanceSlot src)) :
    total users (credit dst wad (debit src wad σ)) ≤ total users σ := by
  rw [← total_debit apart hs covered]
  exact total_credit_le apart hd

end

end Weth9Verify.Proofs.Exec
