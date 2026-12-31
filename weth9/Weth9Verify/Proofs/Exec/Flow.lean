import Weth9Verify.Proofs.Exec.Effect

/-!
# What a part of a run may do to WETH9 (`Weth9Verify.Proofs.Exec.Flow`)

`Flow users E X out s t` relates the states before and after a part of a run. It says at once all
that I-1, I-2 and T-6 need, and it composes, so one induction over a run proves all of them.

* `E` holds of each start of a call to WETH9 in that part.
* `X` holds if a SELFDESTRUCT in that part has WETH9 as its beneficiary, even if it then fails.
* `out` is the ether that the part brings to WETH9 before the ledger counts it. It is negative after
  a withdrawal has reduced a balance and not yet paid.

It also says which calls in `E` may have changed a balance or an allowance, and `Trace E σ τ` explains
a change of the ledger from `σ` to `τ` by some of the calls in `E`, one after the other, each with
exactly the effect of its function. Neither says that these calls succeeded. So I-3 and I-4 for a run
come from `Effective`, which counts only the calls that do and that nothing rolls back.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (Address U256)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open Weth9Verify.Evm
open Weth9Verify.Code.Weth9
open Weth9Verify.Spec.Weth9
open Weth9Verify.Spec.System

/-! ## The ledger -/

/-- The change of the ledger is one that the calls in `E` are entitled to. -/
structure Changes (users : List Address) (E : Frame → Prop) (σ τ : Store) : Prop where
  /-- Only the entries of `users` change. -/
  confined : ∀ slot, (∀ entry : Entry, entry.Within users → entry.slot ≠ slot) → τ slot = σ slot
  /-- A balance falls only if some call in `E` may debit it. -/
  debit : ∀ owner ∈ users, τ (balanceSlot owner) < σ (balanceSlot owner) →
    ∃ evm, E evm ∧ MayDebit owner evm
  /-- An allowance changes as in I-4. -/
  allowance : ∀ owner ∈ users, ∀ spender ∈ users, (∀ evm, E evm → ¬Approves owner spender evm) →
    τ (allowanceSlot owner spender) ≤ σ (allowanceSlot owner spender) ∧
      (σ (allowanceSlot owner spender) = UNLIMITED →
        τ (allowanceSlot owner spender) = UNLIMITED) ∧
      ((∀ evm, E evm → ¬Spends owner spender evm) →
        τ (allowanceSlot owner spender) = σ (allowanceSlot owner spender))
  /-- Without a call to WETH9, nothing changes. -/
  untouched : (∀ evm, ¬E evm) → τ = σ

namespace Changes

variable {users : List Address} {E E' : Frame → Prop} {σ τ υ : Store}

theorem refl (users : List Address) (E : Frame → Prop) (σ : Store) : Changes users E σ σ where
  confined _ _ := rfl
  debit _ _ h := absurd h (BitVec.lt_irrefl _)
  allowance _ _ _ _ _ := ⟨BitVec.le_refl _, id, fun _ => rfl⟩
  untouched _ := rfl

theorem trans (h : Changes users E σ τ) (k : Changes users E τ υ) : Changes users E σ υ where
  confined slot free := (k.confined slot free).trans (h.confined slot free)
  debit owner mem less := by
    by_cases first : τ (balanceSlot owner) < σ (balanceSlot owner)
    · exact h.debit owner mem first
    · exact k.debit owner mem (by
        have := BitVec.not_lt.mp first
        simp only [BitVec.lt_def, BitVec.le_def] at *
        omega)
  allowance owner ho spender hs quiet := by
    obtain ⟨le, unlimited, same⟩ := h.allowance owner ho spender hs quiet
    obtain ⟨le', unlimited', same'⟩ := k.allowance owner ho spender hs quiet
    exact ⟨BitVec.le_trans le' le, fun u => unlimited' (unlimited u),
      fun calm => (same' calm).trans (same calm)⟩
  untouched none := (k.untouched none).trans (h.untouched none)

/-- More calls allow more changes. -/
theorem mono (sub : ∀ evm, E evm → E' evm) (h : Changes users E σ τ) : Changes users E' σ τ where
  confined := h.confined
  debit owner mem less :=
    let ⟨evm, known, may⟩ := h.debit owner mem less
    ⟨evm, sub evm known, may⟩
  allowance owner ho spender hs quiet :=
    let ⟨le, unlimited, same⟩ := h.allowance owner ho spender hs fun evm known =>
      quiet evm (sub evm known)
    ⟨le, unlimited, fun calm => same fun evm known => calm evm (sub evm known)⟩
  untouched none := h.untouched fun evm known => none evm (sub evm known)

end Changes

section

variable {users : List Address} {E : Frame → Prop} {msg : Msg} {σ : Store}

theorem SlotsApart.allowance_inj {owner spender owner' spender' : Address}
    (apart : SlotsApart users) (ho : owner ∈ users) (hs : spender ∈ users) (ho' : owner' ∈ users)
    (hs' : spender' ∈ users)
    (h : allowanceSlot owner spender = allowanceSlot owner' spender') :
    owner = owner' ∧ spender = spender' := by
  have := apart.distinct (.allowance owner spender) (.allowance owner' spender') ⟨ho, hs⟩
    ⟨ho', hs'⟩ h
  cases this
  exact ⟨rfl, rfl⟩

section

variable {owner spender who src dst caller : Address} {wad : U256}

theorem credit_confined (mem : who ∈ users) {slot : U256}
    (free : ∀ entry : Entry, entry.Within users → entry.slot ≠ slot) :
    credit who wad σ slot = σ slot :=
  Store.set_other σ _ (Ne.symm (free (.balance who) mem))

theorem debit_confined (mem : who ∈ users) {slot : U256}
    (free : ∀ entry : Entry, entry.Within users → entry.slot ≠ slot) :
    debit who wad σ slot = σ slot :=
  Store.set_other σ _ (Ne.symm (free (.balance who) mem))

theorem spend_confined (hs : src ∈ users) (hc : caller ∈ users) {slot : U256}
    (free : ∀ entry : Entry, entry.Within users → entry.slot ≠ slot) :
    spendAllowance caller src wad σ slot = σ slot := by
  unfold spendAllowance
  split
  · exact Store.set_other σ _ (Ne.symm (free (.allowance src caller) ⟨hs, hc⟩))
  · rfl

theorem credit_allowance (apart : SlotsApart users) (ho : owner ∈ users) (hs : spender ∈ users)
    (mem : who ∈ users) :
    credit who wad σ (allowanceSlot owner spender) = σ (allowanceSlot owner spender) :=
  Store.set_other σ _ (SlotsApart.allowance_ne apart ho hs mem)

theorem debit_allowance (apart : SlotsApart users) (ho : owner ∈ users) (hs : spender ∈ users)
    (mem : who ∈ users) :
    debit who wad σ (allowanceSlot owner spender) = σ (allowanceSlot owner spender) :=
  Store.set_other σ _ (SlotsApart.allowance_ne apart ho hs mem)

theorem debit_other (apart : SlotsApart users) (ho : owner ∈ users) (mem : who ∈ users)
    (ne : owner ≠ who) : debit who wad σ (balanceSlot owner) = σ (balanceSlot owner) :=
  Store.set_other σ _ fun h => ne (SlotsApart.balance_inj apart ho mem h)

/-- A credit that does not wrap lowers no balance. -/
theorem credit_rises (apart : SlotsApart users) (ho : owner ∈ users) (mem : who ∈ users)
    (fits : (σ (balanceSlot who)).toNat + wad.toNat < 2 ^ 256) :
    σ (balanceSlot owner) ≤ credit who wad σ (balanceSlot owner) := by
  by_cases same : owner = who
  · subst same
    unfold credit
    rw [Store.set_same, BitVec.le_def, BitVec.toNat_add, Nat.mod_eq_of_lt fits]
    omega
  · unfold credit
    rw [Store.set_other σ _ fun h => same (SlotsApart.balance_inj apart ho mem h)]
    exact BitVec.le_refl _

/-- A transfer lowers no balance but that of its source. -/
theorem move_lowers (apart : SlotsApart users) (ho : owner ∈ users) (hs : src ∈ users)
    (hd : dst ∈ users) (covered : wad ≤ σ (balanceSlot src)) (fits : total users σ < 2 ^ 256)
    (less : credit dst wad (debit src wad σ) (balanceSlot owner) < σ (balanceSlot owner)) :
    owner = src := by
  refine Decidable.byContradiction fun ne => ?_
  have rises := credit_rises (σ := debit src wad σ) apart ho hd
    (Nat.lt_of_le_of_lt (room_after_debit apart hs hd covered) fits)
  rw [debit_other apart ho hs ne] at rises
  exact absurd less (BitVec.not_lt.mpr rises)

end

/-- An amount of zero moves nothing. -/
theorem zero_moves_nothing (caller src dst : Address) (σ : Store) :
    debit src 0#256 σ = σ ∧ credit dst 0#256 σ = σ ∧ spendAllowance caller src 0#256 σ = σ := by
  have same : ∀ slot, σ.set slot (σ slot) = σ := fun slot => by
    funext other; unfold Store.set; split
    · rename_i h; rw [h]
    · rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold debit; rw [BitVec.sub_zero]; exact same _
  · unfold credit; rw [BitVec.add_zero]; exact same _
  · unfold spendAllowance; split
    · rw [BitVec.sub_zero]; exact same _
    · rfl

/-- What one call writes is a change that this call is entitled to. -/
theorem effect_changes (apart : SlotsApart users) (involves : Involves users msg)
    (allowed : Allowed msg σ (decode msg.calldata))
    (fits : total users σ + msg.value.toNat < 2 ^ 256) {evm : Frame} (message : evm.message = msg)
    (store : storeOf evm.state = σ) (known : E evm) :
    Changes users E σ (effect msg σ (decode msg.calldata)) := by
  subst message
  obtain ⟨caller, others⟩ := involves
  have touched : (∀ evm, ¬E evm) → effect evm.message σ (decode evm.message.calldata) = σ :=
    fun none => (none evm known).elim
  revert allowed others touched
  cases action : decode evm.message.calldata with
  | deposit =>
    intro _ _ touched
    refine ⟨fun _ free => credit_confined caller free, fun owner ho less => ?_,
      fun owner ho spender hs _ => ?_, touched⟩
    · have := balance_le_total caller σ
      exact absurd less (BitVec.not_lt.mpr (credit_rises apart ho caller (by omega)))
    · simp only [effect, credit_allowance apart ho hs caller]
      exact ⟨BitVec.le_refl _, id, fun _ => trivial⟩
  | withdraw wad =>
    intro _ _ touched
    refine ⟨fun _ free => debit_confined caller free, fun owner ho less => ?_,
      fun owner ho spender hs _ => ?_, touched⟩
    · have some : wad ≠ 0#256 := by
        rintro rfl
        simp only [effect, (zero_moves_nothing 0 _ 0 σ).1] at less
        exact BitVec.lt_irrefl _ less
      refine ⟨evm, known, .inl ⟨?_, .inl ⟨wad, some, action⟩⟩⟩
      refine Decidable.byContradiction fun ne => ?_
      simp only [effect, debit_other apart ho caller (Ne.symm ne)] at less
      exact BitVec.lt_irrefl _ less
    · simp only [effect, debit_allowance apart ho hs caller]
      exact ⟨BitVec.le_refl _, id, fun _ => trivial⟩
  | approve guy wad =>
    intro _ others touched
    have hg := others guy (by simp [affected])
    refine ⟨fun _ free => Store.set_other σ _ (Ne.symm (free (.allowance _ guy) ⟨caller, hg⟩)),
      fun owner ho less => ?_, fun owner ho spender hs quiet => ?_, touched⟩
    · simp only [effect, setAllowance,
        Store.set_other σ _ (SlotsApart.allowance_ne apart caller hg ho).symm] at less
      exact absurd less (BitVec.lt_irrefl _)
    · have other : allowanceSlot owner spender ≠ allowanceSlot evm.message.caller guy := by
        intro same
        obtain ⟨rfl, rfl⟩ := SlotsApart.allowance_inj apart ho hs caller hg same
        exact quiet evm known ⟨rfl, wad, action⟩
      simp only [effect, setAllowance, Store.set_other σ _ other]
      exact ⟨BitVec.le_refl _, id, fun _ => trivial⟩
  | transfer dst wad =>
    intro allowed others touched
    have hd := others dst (by simp [affected])
    refine ⟨fun _ free => (credit_confined hd free).trans (debit_confined caller free),
      fun owner ho less => ?_, fun owner ho spender hs _ => ?_, touched⟩
    · have some : wad ≠ 0#256 := by
        rintro rfl
        simp only [effect, (zero_moves_nothing 0 _ 0 _).1, (zero_moves_nothing 0 0 _ _).2.1] at less
        exact BitVec.lt_irrefl _ less
      have := move_lowers apart ho caller hd (allowed.transfer dst wad rfl) (by omega) less
      exact ⟨evm, known, .inl ⟨this.symm, .inr ⟨dst, wad, some, action⟩⟩⟩
    · simp only [effect, credit_allowance apart ho hs hd, debit_allowance apart ho hs caller]
      exact ⟨BitVec.le_refl _, id, fun _ => trivial⟩
  | transferFrom src dst wad =>
    intro allowed others touched
    have hsrc := others src (by simp [affected])
    have hd := others dst (by simp [affected])
    have free := allowed.transferFrom src dst wad rfl
    refine ⟨fun _ free => (credit_confined hd free).trans ((debit_confined hsrc free).trans
      (spend_confined hsrc caller free)), fun owner ho less => ?_,
      fun owner ho spender hs quiet => ?_, touched⟩
    · have some : wad ≠ 0#256 := by
        rintro rfl
        simp only [effect, transferEffect, (zero_moves_nothing _ _ 0 _).2.2,
          (zero_moves_nothing 0 _ 0 _).1, (zero_moves_nothing 0 0 _ _).2.1] at less
        exact BitVec.lt_irrefl _ less
      have balance := fun {o : Address} (ho : o ∈ users) =>
        spend_balance (σ := σ) (wad := wad) apart hsrc caller ho
      have covered : wad ≤ spendAllowance evm.message.caller src wad σ (balanceSlot src) := by
        rw [balance hsrc]
        exact BitVec.not_lt.mp fun low => free (.inl low)
      rw [← balance ho] at less
      obtain rfl := move_lowers apart ho hsrc hd covered
        (by rw [total_spend apart hsrc caller]; omega) less
      refine ⟨evm, known, .inr ⟨dst, wad, some, action, ?_⟩⟩
      unfold allowance
      rw [store]
      by_cases own : evm.message.caller = owner
      · exact .inl own
      by_cases unlimited : σ (allowanceSlot owner evm.message.caller) = UNLIMITED
      · exact .inr (.inl unlimited)
      · exact .inr (.inr (BitVec.not_lt.mp fun low => free (.inr ⟨Ne.symm own, unlimited, low⟩)))
    · simp only [effect, transferEffect, credit_allowance apart ho hs hd,
        debit_allowance apart ho hs hsrc]
      unfold spendAllowance
      split
      · rename_i finite
        by_cases same : allowanceSlot owner spender = allowanceSlot src evm.message.caller
        · obtain ⟨rfl, rfl⟩ := SlotsApart.allowance_inj apart ho hs hsrc caller same
          have enough : wad ≤ σ (allowanceSlot owner evm.message.caller) :=
            BitVec.not_lt.mp fun low => free (.inr ⟨finite.1, finite.2, low⟩)
          refine ⟨?_, fun unlimited => absurd unlimited finite.2, fun calm => ?_⟩
          · rw [Store.set_same, BitVec.le_def, BitVec.toNat_sub_of_le enough]
            omega
          · exact absurd ⟨rfl, Ne.symm finite.1, dst, wad, action⟩ (calm evm known)
        · rw [Store.set_other σ _ same]
          exact ⟨BitVec.le_refl _, id, fun _ => rfl⟩
      · exact ⟨BitVec.le_refl _, id, fun _ => rfl⟩
  | _ => exact fun _ _ _ => .refl users E σ

end

/-! ## Calls that explain a change -/

/-- The effect of one call of `E` leads from `σ` to `τ`. The call starts from `σ`, it passes the checks
of its function, and `τ` is what this function writes. The call may have been rolled back all the same.
A getter writes nothing, so it is no such call. -/
def Writes (E : Frame → Prop) (σ τ : Store) : Prop :=
  ∃ evm, E evm ∧ storeOf evm.state = σ ∧
    match decode evm.message.calldata with
    | .deposit => τ = credit evm.message.caller evm.message.value σ
    | .withdraw wad => evm.message.value = 0 ∧ wad ≤ σ (balanceSlot evm.message.caller) ∧
        τ = debit evm.message.caller wad σ
    | .approve guy wad => evm.message.value = 0 ∧ τ = setAllowance evm.message.caller guy wad σ
    | .transferFrom src dst wad => evm.message.value = 0 ∧
        ¬TransferBlocked evm.message.caller src wad σ ∧
        τ = transferEffect evm.message.caller src dst wad σ
    | .transfer dst wad => evm.message.value = 0 ∧ wad ≤ σ (balanceSlot evm.message.caller) ∧
        τ = credit dst wad (debit evm.message.caller wad σ)
    | _ => False

/-- The effects of calls of `E`, one after the other, lead from `σ` to `τ`, or nothing changes. -/
def Trace (E : Frame → Prop) (σ τ : Store) : Prop := τ = σ ∨ Relation.TransGen (Writes E) σ τ

namespace Trace

variable {E E' : Frame → Prop} {σ τ υ : Store}

theorem trans (h : Trace E σ τ) (k : Trace E τ υ) : Trace E σ υ := by
  rcases h with rfl | h
  · exact k
  · rcases k with rfl | k
    · exact .inr h
    · exact .inr (h.trans k)

theorem mono (sub : ∀ evm, E evm → E' evm) (h : Trace E σ τ) : Trace E' σ τ := by
  have one : ∀ {σ τ}, Writes E σ τ → Writes E' σ τ := fun ⟨evm, known, rest⟩ =>
    ⟨evm, sub evm known, rest⟩
  rcases h with same | h
  · exact .inl same
  · refine .inr ?_
    induction h with
    | single h => exact .single (one h)
    | tail _ h ih => exact .tail ih (one h)

/-- What one call writes. -/
theorem of_effect {evm : Frame} (known : E evm) (store : storeOf evm.state = σ)
    (allowed : Allowed evm.message σ (decode evm.message.calldata)) :
    Trace E σ (effect evm.message σ (decode evm.message.calldata)) := by
  have writes : ∀ {τ}, _ → Trace E σ τ := fun h => .inr (.single ⟨evm, known, store, h⟩)
  revert allowed writes
  cases decode evm.message.calldata with
  | deposit => exact fun _ writes => writes rfl
  | withdraw wad => exact fun h writes => writes ⟨h.value nofun, h.withdraw wad rfl, rfl⟩
  | approve guy wad => exact fun h writes => writes ⟨h.value nofun, rfl⟩
  | transferFrom src dst wad =>
    exact fun h writes => writes ⟨h.value nofun, h.transferFrom src dst wad rfl, rfl⟩
  | transfer dst wad => exact fun h writes => writes ⟨h.value nofun, h.transfer dst wad rfl, rfl⟩
  | _ => exact fun _ _ => .inl rfl

end Trace

/-! ## The ledger and the ether -/

/-- What a part of a run may do to WETH9. -/
structure Flow (users : List Address) (E : Frame → Prop) (X : Prop) (out : Int)
    (s t : TransactionState) : Prop where
  /-- `B - S` does not fall, apart from `out`. -/
  rises : (etherHeld s : Int) + total users (storeOf t) ≤
    etherHeld t + total users (storeOf s) + out
  /-- It is constant, apart from `out`, unless `X` holds. -/
  balanced : ¬X → (etherHeld s : Int) + total users (storeOf t) =
    etherHeld t + total users (storeOf s) + out
  /-- The ledger changes only as the calls to WETH9 may change it. -/
  ledger : Changes users E (storeOf s) (storeOf t)
  /-- The effects of some of these calls explain the change exactly. -/
  trace : Trace E (storeOf s) (storeOf t)

namespace Flow

variable {users : List Address} {E E' : Frame → Prop} {X X' : Prop} {out out' : Int}
  {s t u : TransactionState}

theorem trans (h : Flow users E X out s t) (k : Flow users E X out' t u) :
    Flow users E X (out + out') s u where
  rises := by have := h.rises; have := k.rises; omega
  balanced calm := by have := h.balanced calm; have := k.balanced calm; omega
  ledger := h.ledger.trans k.ledger
  trace := h.trace.trans k.trace

/-- A part of a run that keeps the storage and does not lower the balance. -/
theorem of_store (store : storeOf t = storeOf s) (ether : etherHeld s ≤ etherHeld t)
    (calm : ¬X → etherHeld t = etherHeld s) : Flow users E X 0 s t where
  rises := by rw [store]; omega
  balanced none := by rw [store, calm none]; omega
  ledger := store ▸ .refl users E _
  trace := .inl store

theorem of_same (store : storeOf t = storeOf s) (ether : etherHeld t = etherHeld s) :
    Flow users E X 0 s t :=
  of_store store (Nat.le_of_eq ether.symm) fun _ => ether

theorem refl (s : TransactionState) : Flow users E X 0 s s := of_same rfl rfl

theorem mono (calls : ∀ evm, E evm → E' evm) (forced : X → X') (h : Flow users E X out s t) :
    Flow users E' X' out s t where
  rises := h.rises
  balanced calm := h.balanced fun x => calm (forced x)
  ledger := h.ledger.mono calls
  trace := h.trace.mono calls

/-- A solvent start gives a solvent end. -/
theorem solvent (h : Flow users E X out s t)
    (start : (totalBalance users s : Int) + out ≤ etherHeld s) : Solvent users t := by
  have := h.rises
  unfold Solvent
  rw [totalBalance_eq] at start ⊢
  omega

/-- The move of the value of a message, before the first instruction, shifts `out`. -/
theorem shift {entry : TransactionState} (store : storeOf entry = storeOf s)
    (ether : (etherHeld entry : Int) + out = etherHeld s + out') (h : Flow users E X out' entry t) :
    Flow users E X out s t where
  rises := by have := h.rises; rw [store] at this; omega
  balanced calm := by have := h.balanced calm; rw [store] at this; omega
  ledger := store ▸ h.ledger
  trace := store ▸ h.trace

/-- A write to the storage of WETH9 that changes the sum of the balances by `out`. -/
theorem of_write {τ : Store} (state : SetsStorage τ s t)
    (sum : (total users τ : Int) = total users (storeOf s) + out)
    (ledger : Changes users E (storeOf s) τ) (trace : Trace E (storeOf s) τ) :
    Flow users E X out s t where
  rises := by rw [SetsStorage.store state, etherHeld_same state]; omega
  balanced _ := by rw [SetsStorage.store state, etherHeld_same state]; omega
  ledger := SetsStorage.store state ▸ ledger
  trace := SetsStorage.store state ▸ trace

end Flow

/-! ## A frame of WETH9 -/

theorem deployed_same {σ : Store} {s t : TransactionState} (h : SetsStorage σ s t)
    (deployed : Deployed s) : Deployed t := by
  refine ⟨?_, (h.1.2.2.2 _).trans deployed.2⟩
  rw [SetsStorage.account h]
  exact deployed.1

section

variable {users : List Address} {E : Frame → Prop} {X : Prop} {bound : Nat}
  {runChild : MessageRunner TARGET_FORK Nat bound} {msg : Msg} {entry : TransactionState}
  {sub : Substate} {gas : Nat} {last : Frame}
  {within : GasMeter.gasHeld (startFrame msg entry sub gas).gas ≤ bound}

/-- A call to WETH9 that succeeds, if its payment, for a withdrawal, changes only what it may. -/
theorem weth_flow (calls : CallsWeth msg) (apart : SlotsApart users) (involves : Involves users msg)
    (deployed : Deployed entry)
    (solvent : totalBalance users entry + msg.value.toNat ≤ etherHeld entry)
    (known : E (startFrame msg entry sub gas))
    (pays : ∀ sender wad paymentGas receiver paid,
      CallsOut runChild (startFrame msg entry sub gas) sender (payment msg wad paymentGas receiver)
        paid → Deployed sender.state →
      totalBalance users sender.state + wad.toNat ≤ etherHeld sender.state → paid.error = none →
      Deployed paid.state ∧ Flow users E X wad.toNat sender.state paid.state)
    (run : runFrame (step TARGET_FORK) (step_decreases TARGET_FORK) bound runChild
      (startFrame msg entry sub gas) within = .ok last) (ok : last.error = none) :
    Deployed last.state ∧ Flow users E X msg.value.toNat entry last.state := by
  rw [totalBalance_eq] at solvent
  have small := etherHeld_lt entry
  by_cases action : ∃ wad, decode msg.calldata = .withdraw wad
  · obtain ⟨wad, action⟩ := action
    obtain ⟨value, covered, sender, receiver, paymentGas, paid, out, -, -, state, succeeded, state',
      -⟩ := withdraw_success calls action run ok
    have allowed : Allowed msg (storeOf entry) (decode msg.calldata) := by
      rw [action]
      exact ⟨fun _ => value, fun _ h => by cases h; exact covered, nofun, nofun⟩
    have writes := effect_changes (E := E) apart involves allowed (by omega) (evm :=
      startFrame msg entry sub gas) rfl rfl known
    have sum := total_effect apart involves allowed (by omega)
    have trace := Trace.of_effect (evm := startFrame msg entry sub gas) known rfl allowed
    change Trace E (storeOf entry) (effect msg (storeOf entry) (decode msg.calldata)) at trace
    rw [action] at writes sum trace
    have first : Flow users E X (-wad.toNat) entry sender.state := .of_write state sum writes trace
    have debited := total_debit apart involves.1 covered
    obtain ⟨deployed', second⟩ := pays _ _ _ _ _ out (deployed_same state deployed) (by
      rw [totalBalance_eq, etherHeld_same state, SetsStorage.store state]
      show total users (debit msg.caller wad (storeOf entry)) + wad.toNat ≤ _
      omega) succeeded
    refine ⟨deployed_same state' deployed', ?_⟩
    have all := (first.trans second).trans
      (.of_same (SetsStorage.store state') (etherHeld_same state'))
    have none : (-(wad.toNat : Int) + wad.toNat + 0) = msg.value.toNat := by
      rw [value]
      show _ = ((0 : Nat) : Int)
      omega
    rwa [none] at all
  · have other : ∀ wad, decode msg.calldata ≠ .withdraw wad := fun wad h => action ⟨wad, h⟩
    obtain ⟨allowed, state⟩ := call_success calls other run ok
    have writes := effect_changes (E := E) apart involves allowed (by omega) (evm :=
      startFrame msg entry sub gas) rfl rfl known
    have sum := total_effect apart involves allowed (by omega)
    have moved : flow msg (decode msg.calldata) = msg.value.toNat := by
      cases h : decode msg.calldata with
      | withdraw wad => exact (other wad h).elim
      | deposit => rfl
      | _ => rw [allowed.value (by rw [h]; nofun)]; rfl
    rw [moved] at sum
    exact ⟨deployed_same state deployed, .of_write state sum writes
      (Trace.of_effect (evm := startFrame msg entry sub gas) known rfl allowed)⟩

end

end Weth9Verify.Proofs.Exec
