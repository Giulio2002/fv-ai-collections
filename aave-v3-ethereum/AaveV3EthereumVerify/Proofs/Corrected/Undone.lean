import AaveV3EthereumVerify.Proofs.Corrected.Permit

/-!
# A batch is undone if one of its calls fails (`AaveV3EthereumVerify.Proofs.Corrected.Undone`)

After each call the code of `multicall` tests the answer, and reverts if the call failed. So at every moment all calls
that ended have succeeded, or the code is on its way to a revert. This holds for any calldata.
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Base (U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Proofs.Sym
open AaveV3EthereumVerify.Code.AavePoolEthImpl

variable {M : Msg} {e : Env} {log0 : Array Log}

/-- All these calls have succeeded. -/
def AllOk (calls : List OutCall) : Prop := ∀ oc ∈ calls, oc.ended.error = none

/-- A run that ends well has sent only calls that succeeded. -/
def undone : Goal where
  stop calls b := AllOk calls ∨ b.error ≠ none
  sent _ _ := True
  wrote _ _ _ := True

def isVar (i : Nat) : W → Bool
  | .var j => Nat.beq j i
  | _ => false

/-- Where variable `i` is zero, every path ends with an error. -/
def failsAfter (i : Nat) : Tree → Bool
  | .revert _ => true
  | .bad _ => true
  | .branch cond yes no => (isVar i cond || failsAfter i yes) && failsAfter i no
  | .read _ _ next => failsAfter i next
  | _ => false

theorem holds_of_failsAfter {K : SFrame → Cfg → Prop} {i : Nat} (zero : e.w i = 0) :
    ∀ {t : Tree} {c : Cfg}, failsAfter i t = true → t.holds K undone M log0 e c
  | .revert _, _, _ => fun _ _ h _ => .inr (by rw [h]; nofun)
  | .bad _, _, _ => fun _ _ h => .inr (by rw [h]; nofun)
  | .branch cond yes no, c, h => by
    obtain ⟨hy, hn⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨fun holds => ?_, fun _ => holds_of_failsAfter zero hn⟩
    rcases Bool.or_eq_true_iff.mp hy with var | hy
    · cases cond with
      | var j =>
        have : j = i := Nat.eq_of_beq_eq_true var
        subst this
        exact absurd zero ((W.true_iff (.var j)).mp holds)
      | _ => nomatch var
    · exact holds_of_failsAfter zero hy
  | .read _ _ next, _, h => fun _ => holds_of_failsAfter zero (t := next) h
  | .stuck _, _, h => nomatch h
  | .cut _, _, h => nomatch h
  | .stop _, _, h => nomatch h
  | .sstore _ _ _, _, h => nomatch h
  | .tstore _ _ _, _, h => nomatch h
  | .log _ _ _, _, h => nomatch h
  | .call _ _ _ _ _ _, _, h => nomatch h

/-- After each call, the paths on which it failed end with an error. -/
def testsCalls : Tree → Bool
  | .stuck _ => false
  | .cut _ => true
  | .stop _ => true
  | .revert _ => true
  | .bad _ => true
  | .branch _ yes no => testsCalls yes && testsCalls no
  | .read _ _ next => testsCalls next
  | .sstore _ _ next => testsCalls next
  | .tstore _ _ next => testsCalls next
  | .log _ _ next => testsCalls next
  | .call _ _ _ i _ next => testsCalls next && failsAfter i next

theorem holds_of_testsCalls : ∀ {t : Tree} {c : Cfg}, testsCalls t = true → AllOk c.done →
    t.holds (fun _ c' => AllOk c'.done) undone M log0 e c
  | .stuck _, _, h, _ => nomatch h
  | .cut _, _, _, ok => ok
  | .stop _, _, _, ok => fun _ _ _ _ _ _ => .inl ok
  | .revert _, _, _, ok => fun _ _ _ _ => .inl ok
  | .bad _, _, _, ok => fun _ _ _ => .inl ok
  | .branch _ yes no, _, h, ok =>
    have h := Bool.and_eq_true_iff.mp h
    ⟨fun _ => holds_of_testsCalls (t := yes) h.1 ok, fun _ => holds_of_testsCalls (t := no) h.2 ok⟩
  | .read _ _ next, _, h, ok => fun _ => holds_of_testsCalls (t := next) h ok
  | .sstore _ _ next, _, h, ok =>
    ⟨fun _ => trivial, fun _ => ⟨fun _ _ _ _ => ⟨trivial, trivial⟩, holds_of_testsCalls (t := next) h ok⟩⟩
  | .tstore _ _ next, _, h, ok =>
    ⟨fun _ => trivial, fun _ => ⟨fun _ _ _ _ => ⟨trivial, trivial⟩, holds_of_testsCalls (t := next) h ok⟩⟩
  | .log _ _ next, _, h, ok => ⟨fun _ => trivial, fun _ => holds_of_testsCalls (t := next) h ok⟩
  | .call kind _ _ i _ next, c, h, ok => by
    obtain ⟨tested, fails⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨fun oc _ _ _ answer _ => ⟨fun _ _ => trivial, ?_⟩, fun _ _ _ => holds_of_testsCalls tested ok⟩
    cases hx : oc.ended.error with
    | none =>
      refine holds_of_testsCalls tested fun o ho => ?_
      rcases List.mem_append.mp (show o ∈ c.done ++ [oc] from ho) with ho | ho
      · exact ok o ho
      · rw [List.mem_singleton.mp ho]
        exact hx
    | some x =>
      refine holds_of_failsAfter ?_ fails
      rw [answer, hx]
      rfl

theorem multicall_undone_if_one_fails : AavePoolEthImpl.multicall_undone_if_one_fails := by
  rintro M state entry substate calls ended call has runs ⟨oc, mem, failed⟩
  have completed := completed_of_runs call.noPrecompile runs
  obtain ⟨entrySubstate, stopped, entered, path, halted, rolled⟩ := runs
  have good : Good anySize M undone calls stopped := by
    by_cases free : M.value = 0
    · refine good_of_fn (f := multicallFn) (member 16 rfl) call free has (fun _ _ => trivial) (fun _ _ c => AllOk c.done)
        (fun e _ => holds_of_testsCalls (by decide +kernel) fun _ h => nomatch h) (fun i x hx e c _ _ inv => ?_) path
      match i, hx with
      | 0, hx => cases hx; exact holds_of_testsCalls (by decide +kernel) inv
      | 1, hx => cases hx; exact holds_of_testsCalls (by decide +kernel) inv
      | 2, hx => cases hx; exact holds_of_testsCalls (by decide +kernel) inv
      | _ + 3, hx => cases hx
    · exact good_of_noFunction (Q := undone) call (.inl free) (fun _ _ => trivial) (fun _ _ h => .inr (by rw [h]; nofun)) path
  have bad : stopped.error ≠ none := by
    rcases good.stop halted with (⟨h, -⟩ | ⟨h, -⟩) | (ok | h)
    · rw [h]; nofun
    · rw [h]; nofun
    · exact absurd (ok oc mem) failed
    · exact h
  rcases ends_of_completed completed rolled with ⟨h, -⟩ | ⟨x, -, he, -, reads⟩
  · exact absurd h bad
  · exact ⟨by rw [he]; nofun, reads⟩

end AaveV3EthereumVerify.Proofs.Pool
