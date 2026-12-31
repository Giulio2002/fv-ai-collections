import Weth9Verify.Proofs.Exec.Functions

/-!
# The getters (`Weth9Verify.Proofs.Exec.Getters`)

F-7. The strings need a second tree for each: there the executor knows what the slot of the string
holds, so its loops end.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (Address U256 toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open Weth9Verify.Evm
open Weth9Verify.Code.Weth9
open Weth9Verify.Spec.Weth9

/-! ## The way through the dispatcher -/

/-- The part of a tree that a call with this selector reaches. -/
def select (sel : U256) : T → T
  | .branch c e yes no =>
    if e = .bin .lt .cdsize (.lit 4) then select sel no
    else match e with
      | .bin .eq (.lit s) e' =>
        if e' = eSel then if BitVec.ofNat 256 s = sel then yes else select sel no
        else .branch c e yes no
      | _ => .branch c e yes no
  | t => t

theorem run_select {sel : U256} {ρ : Env} (σ : Store) (wei : U256)
    (size : ρ.msg.calldata.size < 2 ^ 256) (long : 4 ≤ ρ.msg.calldata.size)
    (asks : calldataSelector ρ.msg.calldata = sel) :
    ∀ t : T, t.run ρ σ wei = (select sel t).run ρ σ wei
  | .branch c e yes no => by
    unfold select
    split
    · rename_i h
      subst h
      rw [run_lt, ite_eq_right, run_select σ wei size long asks no]
      show ¬BitVec.ofNat 256 _ < BitVec.ofNat 256 4
      rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt size]
      exact Nat.not_lt.mpr long
    · split
      · split
        · rename_i h
          subst h
          rw [run_test, asks]
          split
          · rfl
          · exact run_select σ wei size long asks no
        · rfl
      · rfl
  | .goto .. | .stop .. | .ret .. | .revert .. | .sload .. | .balance .. | .sstore .. | .log ..
  | .call .. => rfl

/-! ## The strings -/

/-- `name()` or `symbol()`, when its slot holds a string of 1 to 31 bytes. -/
def shortStringT (slot : Nat) (text : ByteArray) : T :=
  .sload 2122 0 (.lit slot) <|
  .sload 2231 1 (.lit slot) <|
  .sload 2190 2 (.lit slot) <|
  .ret 464 [.lit 32, .lit text.size, .lit (loadWord text 0 32).toNat]

theorem run_shortString {ρ : Env} (σ : Store) (wei : U256) (slot : Nat) (text : ByteArray) :
    (noValueT (shortStringT slot text)).run ρ σ wei =
      if ρ.msg.value ≠ 0 then .revert else .done false σ [] (abiShortString text) := by
  rw [run_noValue]
  have out : bytesOf [BitVec.ofNat 256 32, BitVec.ofNat 256 text.size,
      BitVec.ofNat 256 (loadWord text 0 32).toNat] = abiShortString text := by
    show wordBytes _ ++ (wordBytes _ ++ (wordBytes _ ++ ByteArray.empty)) = _
    rw [ByteArray.append_empty, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact ByteArray.append_assoc.symm
  rw [← out]
  rfl

/-- The slot of `name`, known. -/
def KNOWN_NAME : List (Nat × Nat) := [(0, (shortStringWord NAME).toNat)]

/-- The slot of `symbol`, known. -/
def KNOWN_SYMBOL : List (Nat × Nat) := [(1, (shortStringWord SYMBOL).toNat)]

theorem nameTree : select SEL_NAME (exec KNOWN_NAME 3000 .start) =
    noValueT (shortStringT 0 NAME) := by decide +kernel

theorem nameTree_gas : (exec KNOWN_NAME 3000 .start).gas ≤ 82278 := by decide +kernel

theorem symbolTree : select SEL_SYMBOL (exec KNOWN_SYMBOL 3000 .start) =
    noValueT (shortStringT 1 SYMBOL) := by decide +kernel

theorem symbolTree_gas : (exec KNOWN_SYMBOL 3000 .start).gas ≤ 82278 := by decide +kernel

theorem knows_one {σ : Store} {k v : Nat} (h : σ (BitVec.ofNat 256 k) = BitVec.ofNat 256 v) :
    Knows [(k, v)] σ := by
  intro k' v' found
  simp only [List.lookup_cons, List.lookup_nil] at found
  split at found
  · rename_i same
    obtain rfl := eq_of_beq same
    cases found
    exact h
  · cases found

/-- What `decode` says about a call of a getter. -/
theorem decode_long {calldata : ByteArray} (h : decode calldata ≠ .deposit) :
    4 ≤ calldata.size := by
  apply Nat.le_of_not_lt
  intro short
  exact h (ite_eq_left short)

theorem selector_of_name {calldata : ByteArray} (h : decode calldata = .name) :
    calldataSelector calldata = SEL_NAME := by
  unfold decode at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | assumption

theorem selector_of_symbol {calldata : ByteArray} (h : decode calldata = .symbol) :
    calldataSelector calldata = SEL_SYMBOL := by
  unfold decode at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | assumption

/-- A call follows the part of the tree that its selector reaches. -/
theorem follows_select {K : List (Nat × Nat)} {fuel : Nat} {sel : U256} {t : T}
    (path : select sel (exec K fuel .start) = t) (few : (exec K fuel .start).gas ≤ 82278)
    {msg : Msg} (calls : CallsWeth msg) {entry : TransactionState} (sub : Substate) (gas : Nat)
    (known : Knows K (storeOf entry)) (long : 4 ≤ msg.calldata.size)
    (asks : calldataSelector msg.calldata = sel) :
    Follows (t.run (.start msg) (storeOf entry) (weiOf entry)) true 82278
      (startFrame msg entry sub gas) := by
  have h := follows_tree rfl calls entry sub gas known (fuel := fuel)
  rw [run_select (ρ := .start msg) _ _ calls.2.calldata long asks, path] at h
  exact h.mono (fun _ => rfl) few

/-- A call of `name()` or `symbol()`, when its slot holds its string. -/
theorem follows_string {msg : Msg} (calls : CallsWeth msg) {entry : TransactionState}
    (sub : Substate) (gas : Nat) {text : ByteArray}
    (holds : getterString entry (decode msg.calldata) text) :
    Follows (if msg.value ≠ 0 then .revert
        else .done false (storeOf entry) [] (abiShortString text)) true 82278
      (startFrame msg entry sub gas) := by
  rcases holds with ⟨asks, rfl, slot⟩ | ⟨asks, rfl, slot⟩
  · have known : Knows KNOWN_NAME (storeOf entry) :=
      knows_one (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact slot)
    have h := follows_select nameTree nameTree_gas calls sub gas known
      (decode_long (by rw [asks]; exact nofun)) (selector_of_name asks)
    rwa [run_shortString] at h
  · have known : Knows KNOWN_SYMBOL (storeOf entry) :=
      knows_one (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact slot)
    have h := follows_select symbolTree symbolTree_gas calls sub gas known
      (decode_long (by rw [asks]; exact nofun)) (selector_of_symbol asks)
    rwa [run_shortString] at h

/-! ## F-7 -/

/-- A successful run that writes nothing and logs nothing. -/
theorem readOnly {msg : Msg} {before entry : TransactionState} {sub entrySub : Substate}
    {ended : Frame} {gas : Nat} (value : msg.value = 0)
    (entered : Entered TARGET_FORK msg before sub entry entrySub)
    (comes : Comes false (storeOf entry) [] (startFrame msg entry entrySub gas) ended) :
    ReadOnly before sub ended := by
  obtain ⟨rfl, rfl⟩ := entered_of_noValue value entered
  refine ⟨SetsStorage.readsAs comes.state, ?_, ?_, comes.sub.accountsToDelete,
    comes.sub.touchedAccounts, comes.sub.refundCounter rfl⟩
  · rw [comes.sub.logs]; exact Array.append_empty
  · rw [comes.sub.simulatedLogs]; exact Array.append_empty

/-- What a getter of a word does. -/
theorem act_word {msg : Msg} {before : TransactionState} {word : U256} (value : msg.value = 0)
    (asks : getterWord before (decode msg.calldata) = some word) :
    act msg (storeOf before) (weiOf before) (decode msg.calldata) =
      .done false (storeOf before) [] (wordBytes word) := by
  revert asks
  cases decode msg.calldata <;> intro asks <;> first
    | (cases asks; done)
    | (obtain rfl := Option.some.inj asks
       exact ite_eq_right fun h => h value)

theorem act_getter {msg : Msg} {σ : Store} {wei : U256} {action : Action}
    (getter : action = .name ∨ action = .symbol ∨ ∃ before word,
      getterWord before action = some word) (value : msg.value ≠ 0) :
    act msg σ wei action = .revert := by
  rcases getter with rfl | rfl | ⟨before, word, asks⟩
  · exact ite_eq_left value
  · exact ite_eq_left value
  · cases action <;> first
      | (cases asks; done)
      | exact ite_eq_left value

/-- **F-7**, the getters that return one word. -/
theorem f7_words_effect_holds : f7_words_effect := by
  intro word msg before sub ended calls deployed asks ends ok
  obtain ⟨entry, entrySub, entered, arrived, run, h⟩ := success_of_ends calls deployed ends ok
  by_cases value : msg.value = 0
  · obtain ⟨rfl, rfl⟩ := entered_of_noValue value entered
    rw [act_word value asks] at h
    obtain ⟨comes, -, out⟩ := h.success run ok
    exact ⟨⟨ok, out⟩, readOnly value entered comes⟩
  · rw [act_getter (.inr (.inr ⟨_, _, asks⟩)) value] at h
    exact (h.success run ok).elim

theorem f7_strings_effect_holds : f7_strings_effect := by
  intro text msg before sub ended calls deployed asks ends ok
  obtain ⟨entry, entrySub, entered, arrived, run, -⟩ := success_of_ends calls deployed ends ok
  have holds : getterString entry (decode msg.calldata) text := by
    unfold getterString
    rw [arrived.store]
    exact asks
  have h := follows_string calls entrySub (GasMeter.start msg.gas msg.reservoir) holds
  split at h
  · exact (h.success run ok).elim
  · rename_i value
    obtain ⟨comes, -, out⟩ := h.success run ok
    exact ⟨out, readOnly (Decidable.not_not.mp value) entered comes⟩

theorem f7_getters_succeed_holds : f7_getters_succeed := by
  refine ⟨82278, affordable, fun msg before sub calls deployed good runnable => ?_⟩
  obtain ⟨asks, value⟩ := good
  obtain ⟨entry, entrySub, entered⟩ := entered_of_funded sub runnable.funded runnable.supply
  obtain ⟨rfl, rfl⟩ := entered_of_noValue value entered
  have h : ∃ output, Follows (.done false (storeOf entry) [] output) true 82278
      (startFrame msg entry entrySub (GasMeter.start msg.gas msg.reservoir)) := by
    rcases asks with ⟨word, asks⟩ | ⟨text, asks⟩
    · have h := follows calls entry entrySub (GasMeter.start msg.gas msg.reservoir)
      rw [act_word value asks] at h
      exact ⟨_, h⟩
    · have h := follows_string calls entrySub (GasMeter.start msg.gas msg.reservoir) asks
      rw [ite_eq_right fun g => g value] at h
      exact ⟨_, h⟩
  obtain ⟨output, h⟩ := h
  obtain ⟨last, run, error, -⟩ := h.enough (runChild := processRunner TARGET_FORK msg.gas)
    runnable.enough (fun _ => account_of_deployed deployed) (Nat.le_refl _)
  refine ⟨last, (ends_iff calls.2).mpr ⟨entry, entrySub, last, entered, run, ?_⟩, error⟩
  exact (rollbackOnError_of_error_eq_none error).symm

end Weth9Verify.Proofs.Exec
