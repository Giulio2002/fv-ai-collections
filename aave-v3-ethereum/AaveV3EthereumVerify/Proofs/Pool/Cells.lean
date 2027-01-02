import AaveV3EthereumVerify.Proofs.Pool.Points
import AaveV3EthereumVerify.Proofs.Sym.Writes

/-!
# Small steps for loops that read their own memory (`AaveV3EthereumVerify.Proofs.Pool.Cells`)

Loops with a `Head` need the same few facts in every turn: what a cell of the memory holds, the bounds of its variables as
facts of the executor, and the numbers of the addresses that it writes to.
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Base (U256)
open EthLib.Execution.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Proofs.Sym

variable {M : Msg} {e : Env} {F : Facts} {memory memory' : ByteArray}

/-- Finds the number of a word, which the goal may write in another way. -/
macro "number" : tactic => `(tactic| first | exact eval_lit | assumption | (apply eval_as; (value); (omega)))

/-- The same for the address of a write. -/
macro "address" : tactic => `(tactic| (apply toNat_as; (value); (omega); (omega)))

/-- Two ranges of memory are apart. -/
macro "apart" : tactic => `(tactic| ((try simp only [size_wordBytes]); omega))

theorem cells_cons {x : W} {k : Chunk} {cells : Mem} {p : Nat} {b : ByteArray} (holds : Holding memory p b)
    (at_ : (x.eval M e).toNat = p) (bytes : k.all M e = b)
    (rest : ∀ y ∈ cells, Holding memory (y.1.eval M e).toNat (y.2.all M e)) :
    ∀ y ∈ (x, k) :: cells, Holding memory (y.1.eval M e).toNat (y.2.all M e) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · rw [at_, bytes]
    exact holds
  · exact rest y hy

theorem cells_nil : ∀ y ∈ ([] : Mem), Holding memory (y.1.eval M e).toNat (y.2.all M e) := fun _ h => nomatch h

theorem holds_notAbove {a : W} {n q : Nat} (h : a.eval M e = natWord q) (le : q ≤ n) (small : n < 2 ^ 256)
    (rest : F.Hold M e) : Facts.Hold M e (notAbove n a :: F) := by
  refine rest.cons ⟨fun h' => absurd ((W.true_iff _).mpr h') ?_, fun h' => nomatch h'⟩
  show ¬(BitVec.ofNat 256 n).toNat < (a.eval M e).toNat
  rw [h, ofNat_toNat small, word_toNat (by omega)]
  omega

theorem holds_notBelow {a : W} {n q : Nat} (h : a.eval M e = natWord q) (le : n ≤ q) (small : q < 2 ^ 256)
    (rest : F.Hold M e) : Facts.Hold M e (notBelow n a :: F) := by
  refine rest.cons ⟨fun h' => absurd ((W.true_iff _).mpr h') ?_, fun h' => nomatch h'⟩
  show ¬(a.eval M e).toNat < (BitVec.ofNat 256 n).toNat
  rw [h, ofNat_toNat (by omega), word_toNat small]
  omega

theorem holds_less {a b : W} {i n : Nat} (ha : a.eval M e = natWord i) (hb : b.eval M e = natWord n) (lt : i < n)
    (small : n < 2 ^ 256) (rest : F.Hold M e) : Facts.Hold M e ((.bin .lt a b, true) :: F) := by
  refine rest.cons ⟨fun _ => rfl, fun _ => (W.true_iff _).mp ?_⟩
  show (a.eval M e).toNat < (b.eval M e).toNat
  rw [ha, hb, word_toNat small, word_toNat (by omega)]
  exact lt

/-- The memory of a frame, when its size fits into a word. -/
theorem before_bytes (h : e.b 0 = memory) (small : memory.size < 2 ^ 138) :
    (Chunk.data (.ret 0) (.lit 0) (.rsize 0)).all M e = memory := chunk_reply (by rw [h]; omega) h

/-- The memory only grows. -/
theorem Make_grown {ws : Writes} (make : ws.Make memory') (mem : (0, memory) ∈ ws) : memory.size ≤ memory'.size := by
  have : memory.size = 0 ∨ 0 + memory.size ≤ memory'.size := make.within _ mem
  omega

theorem natWord_toNat (x : U256) : natWord x.toNat = x := BitVec.ofNat_toNat ..

/-- Finds the newest write to a range that starts where one of the writes starts, and passes the writes before it. -/
syntax "lies" term : tactic
macro_rules
  | `(tactic| lies $make) => `(tactic| first
      | exact Writes.Has.hit (Writes.Make.fits $make (by inside))
      | (refine Writes.Has.skip (by apart) ?_; lies $make))

end AaveV3EthereumVerify.Proofs.Pool
