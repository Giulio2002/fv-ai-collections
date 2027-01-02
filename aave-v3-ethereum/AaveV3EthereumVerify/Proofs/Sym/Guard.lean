import AaveV3EthereumVerify.Proofs.Sym.Refuse

/-!
# Trees that check something first (`AaveV3EthereumVerify.Proofs.Sym.Guard`)
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Execution.Evm
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Spec

/-- Each path reverts before it writes or sends anything, or it has found facts that pass the test. -/
def Tree.guards (L : Limits) (test : Facts → Bool) : Facts → Tree → Bool
  | _, .revert _ => true
  | F, .branch cond yes no => test F || match cond.decide L F with
    | some true => yes.guards L test F
    | some false => no.guards L test F
    | none => yes.guards L test ((cond, true) :: F) && no.guards L test ((cond, false) :: F)
  | F, .read _ _ next => test F || next.guards L test F
  | F, _ => test F

variable {M : Msg} {e : Env} {K : SFrame → Cfg → Prop} {static : Prop} {log0 : Array Log}

/-- If the facts that pass the test cannot be, then the run is refused. -/
theorem Tree.holds_of_guards {L : Limits} {test : Facts → Bool} (hL : L.Hold M e)
    (no : ∀ F : Facts, F.Hold M e → test F = true → False) : ∀ {t : Tree} {F : Facts} {c : Cfg},
      t.guards L test F = true → F.Hold M e → t.holds K (refusing static) M log0 e c
  | .revert _, _, _, _, _ => fun _ _ h _ => h
  | .branch cond yes other, F, c, h, hF => by
    unfold Tree.guards at h
    cases ht : test F with
    | true => exact (no F hF ht).elim
    | false =>
      rw [ht, Bool.false_or] at h
      cases hd : cond.decide L F with
      | some b =>
        have hb := W.decide_sound hL hF hd
        rw [hd] at h
        cases b with
        | true => exact ⟨fun _ => holds_of_guards hL no h hF, fun hn => absurd ((W.true_iff cond).mpr (hb.mpr rfl)) hn⟩
        | false => exact ⟨fun ht => (nomatch hb.mp ((W.true_iff cond).mp ht)), fun _ => holds_of_guards hL no h hF⟩
      | none =>
        rw [hd] at h
        have h := Bool.and_eq_true_iff.mp h
        exact ⟨fun ht => holds_of_guards hL no h.1 (hF.cons ⟨fun _ => rfl, fun _ => (W.true_iff cond).mp ht⟩),
          fun hn => holds_of_guards hL no h.2
            (hF.cons ⟨fun h' => absurd ((W.true_iff cond).mpr h') hn, (fun h' => nomatch h')⟩)⟩
  | .read _ _ next, F, c, h, hF => by
    unfold Tree.guards at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact (no F hF h).elim
    · exact fun _ => holds_of_guards (t := next) hL no h hF
  | .stuck _, F, _, h, hF | .cut _, F, _, h, hF | .stop _, F, _, h, hF | .bad _, F, _, h, hF | .sstore _ _ _, F, _, h, hF
  | .tstore _ _ _, F, _, h, hF | .log _ _ _, F, _, h, hF | .call _ _ _ _ _ _, F, _, h, hF => (no F hF h).elim

/-! ## Checks between calls and writes -/

/-- The run does not succeed. What it sends and writes on the way is open. -/
def failing : Goal where
  stop _ b := b.error ≠ none
  sent _ _ := True
  wrote _ _ _ := True

/-- Each path fails, or finds facts that pass the test, whatever it sends and writes before. -/
def Tree.checks (L : Limits) (test : Facts → Bool) : Facts → Tree → Bool
  | _, .revert _ => true
  | _, .bad _ => true
  | F, .branch cond yes no => test F || match cond.decide L F with
    | some true => yes.checks L test F
    | some false => no.checks L test F
    | none => yes.checks L test ((cond, true) :: F) && no.checks L test ((cond, false) :: F)
  | F, .read _ _ next => test F || next.checks L test F
  | F, .sstore _ _ next => test F || next.checks L test F
  | F, .tstore _ _ next => test F || next.checks L test F
  | F, .log _ _ next => test F || next.checks L test F
  | F, .call _ _ _ _ _ next => test F || next.checks L test F
  | F, _ => test F

/-- If the facts that pass the test cannot be, then the run fails. -/
theorem Tree.holds_of_checks {L : Limits} {test : Facts → Bool} (hL : L.Hold M e)
    (no : ∀ F : Facts, F.Hold M e → test F = true → False) : ∀ {t : Tree} {F : Facts} {c : Cfg},
      t.checks L test F = true → F.Hold M e → t.holds K failing M log0 e c
  | .revert _, _, _, _, _ => fun _ _ h _ => by show _ ≠ none; rw [h]; nofun
  | .bad _, _, _, _, _ => fun _ _ h => by show _ ≠ none; rw [h]; nofun
  | .branch cond yes other, F, c, h, hF => by
    unfold Tree.checks at h
    cases ht : test F with
    | true => exact (no F hF ht).elim
    | false =>
      rw [ht, Bool.false_or] at h
      cases hd : cond.decide L F with
      | some b =>
        have hb := W.decide_sound hL hF hd
        rw [hd] at h
        cases b with
        | true => exact ⟨fun _ => holds_of_checks hL no h hF, fun hn => absurd ((W.true_iff cond).mpr (hb.mpr rfl)) hn⟩
        | false => exact ⟨fun ht => (nomatch hb.mp ((W.true_iff cond).mp ht)), fun _ => holds_of_checks hL no h hF⟩
      | none =>
        rw [hd] at h
        have h := Bool.and_eq_true_iff.mp h
        exact ⟨fun ht => holds_of_checks hL no h.1 (hF.cons ⟨fun _ => rfl, fun _ => (W.true_iff cond).mp ht⟩),
          fun hn => holds_of_checks hL no h.2
            (hF.cons ⟨fun h' => absurd ((W.true_iff cond).mpr h') hn, (fun h' => nomatch h')⟩)⟩
  | .read _ _ next, F, c, h, hF => by
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact (no F hF h).elim
    · exact fun _ => holds_of_checks (t := next) hL no h hF
  | .sstore _ _ next, F, c, h, hF => by
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact (no F hF h).elim
    · exact ⟨fun _ => trivial, fun _ => ⟨fun _ _ _ _ => ⟨trivial, trivial⟩, holds_of_checks (t := next) hL no h hF⟩⟩
  | .tstore _ _ next, F, c, h, hF => by
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact (no F hF h).elim
    · exact ⟨fun _ => trivial, fun _ => ⟨fun _ _ _ _ => ⟨trivial, trivial⟩, holds_of_checks (t := next) hL no h hF⟩⟩
  | .log _ _ next, F, c, h, hF => by
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact (no F hF h).elim
    · exact ⟨fun _ => trivial, fun _ => holds_of_checks (t := next) hL no h hF⟩
  | .call _ _ _ _ _ next, F, c, h, hF => by
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact (no F hF h).elim
    · exact ⟨fun _ _ _ _ _ _ => ⟨fun _ _ => trivial, holds_of_checks (t := next) hL no h hF⟩,
        fun _ _ _ => holds_of_checks (t := next) hL no h hF⟩
  | .stuck _, F, _, h, hF | .cut _, F, _, h, hF | .stop _, F, _, h, hF => (no F hF h).elim

/-- Each path fails, or comes to a place that passes the test. -/
def Tree.returns (ok : SFrame → Bool) : Tree → Bool
  | .cut s => ok s
  | .revert _ => true
  | .bad _ => true
  | .branch _ yes no => yes.returns ok && no.returns ok
  | .read _ _ next => next.returns ok
  | .sstore _ _ next => next.returns ok
  | .tstore _ _ next => next.returns ok
  | .log _ _ next => next.returns ok
  | .call _ _ _ _ _ next => next.returns ok
  | .stop _ => false
  | .stuck _ => false

theorem Tree.holds_of_returns {ok : SFrame → Bool} (hK : ∀ s c, ok s = true → K s c) :
    ∀ {t : Tree} {c : Cfg}, t.returns ok = true → t.holds K failing M log0 e c
  | .cut s, c, h => hK s c h
  | .revert _, _, _ => fun _ _ h _ => by show _ ≠ none; rw [h]; nofun
  | .bad _, _, _ => fun _ _ h => by show _ ≠ none; rw [h]; nofun
  | .branch _ yes no, _, h => by
    have h := Bool.and_eq_true_iff.mp h
    exact ⟨fun _ => holds_of_returns hK h.1, fun _ => holds_of_returns hK h.2⟩
  | .read _ _ next, _, h => fun _ => holds_of_returns (t := next) hK h
  | .sstore _ _ next, _, h => ⟨fun _ => trivial, fun _ => ⟨fun _ _ _ _ => ⟨trivial, trivial⟩, holds_of_returns (t := next) hK h⟩⟩
  | .tstore _ _ next, _, h => ⟨fun _ => trivial, fun _ => ⟨fun _ _ _ _ => ⟨trivial, trivial⟩, holds_of_returns (t := next) hK h⟩⟩
  | .log _ _ next, _, h => ⟨fun _ => trivial, fun _ => holds_of_returns (t := next) hK h⟩
  | .call _ _ _ _ _ next, _, h => ⟨fun _ _ _ _ _ _ => ⟨fun _ _ => trivial, holds_of_returns (t := next) hK h⟩,
      fun _ _ _ => holds_of_returns (t := next) hK h⟩
  | .stop _, _, h => nomatch h
  | .stuck _, _, h => nomatch h

end AaveV3EthereumVerify.Proofs.Sym
