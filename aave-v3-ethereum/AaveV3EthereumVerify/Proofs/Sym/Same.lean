import AaveV3EthereumVerify.Proofs.Sym.Loop

/-!
# Comparing trees (`AaveV3EthereumVerify.Proofs.Sym.Same`)

`Tree.same` compares what `explore` finds with a tree that is written down, so that the kernel runs the
executor once and all proofs can use the written tree. `Prog.is_ofNat` gives a program from its code.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic

/-! ## Trees -/

def Src.same : Src → Src → Bool
  | .calldata, .calldata => true
  | .code, .code => true
  | .ret a, .ret b => Nat.beq a b
  | _, _ => false

theorem Src.eq_of_same : ∀ {a b : Src}, a.same b = true → a = b
  | .calldata, .calldata, _ => rfl
  | .code, .code, _ => rfl
  | .ret _, .ret _, h => by rw [Nat.eq_of_beq_eq_true h]

def Piece.same : Piece → Piece → Bool
  | .word v, .word v' => v.same v'
  | .part v a n, .part v' a' n' => v.same v' && (Nat.beq a a' && Nat.beq n n')
  | .src s a n, .src s' a' n' => s.same s' && (a.same a' && n.same n')
  | .zeros n, .zeros n' => n.same n'
  | _, _ => false

theorem Piece.eq_of_same {a b : Piece} (h : a.same b = true) : a = b := by
  cases a <;> cases b <;> simp only [Piece.same, Bool.and_eq_true, Bool.false_eq_true] at h
  · rw [W.eq_of_same h]
  · rw [W.eq_of_same h.1, Nat.eq_of_beq_eq_true h.2.1, Nat.eq_of_beq_eq_true h.2.2]
  · rw [Src.eq_of_same h.1, W.eq_of_same h.2.1, W.eq_of_same h.2.2]
  · rw [W.eq_of_same h]

/-- Whether two lists are the same, item by item. -/
def listSame {α : Type} (same : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => same a b && listSame same as bs
  | _, _ => false

theorem eq_of_listSame {α : Type} {same : α → α → Bool} (one : ∀ {a b}, same a b = true → a = b) :
    ∀ {as bs : List α}, listSame same as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [listSame, Bool.and_eq_true] at h
    rw [one h.1, eq_of_listSame one h.2]

def Chunk.same : Chunk → Chunk → Bool
  | .word v, .word v' => v.same v'
  | .data s a n, .data s' a' n' => s.same s' && (a.same a' && n.same n')
  | .out k n, .out k' n' => Nat.beq k k' && n.same n'
  | _, _ => false

theorem Chunk.eq_of_same {a b : Chunk} (h : a.same b = true) : a = b := by
  cases a <;> cases b <;> simp only [Chunk.same, Bool.and_eq_true, Bool.false_eq_true] at h
  · rw [W.eq_of_same h]
  · rw [Src.eq_of_same h.1, W.eq_of_same h.2.1, W.eq_of_same h.2.2]
  · rw [Nat.eq_of_beq_eq_true h.1, W.eq_of_same h.2]

/-- Two writes to memory. -/
def writeSame (a b : W × Chunk) : Bool := a.1.same b.1 && a.2.same b.2

theorem eq_of_writeSame {a b : W × Chunk} (h : writeSame a b = true) : a = b := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  exact Prod.ext (W.eq_of_same h1) (Chunk.eq_of_same h2)

def Read.same : Read → Read → Bool
  | .sload a, .sload b => a.same b
  | .tload a, .tload b => a.same b
  | .codesize a, .codesize b => a.same b
  | .codehash a, .codehash b => a.same b
  | _, _ => false

theorem Read.eq_of_same {a b : Read} (h : a.same b = true) : a = b := by
  cases a <;> cases b <;> simp only [Read.same, Bool.false_eq_true] at h
  all_goals rw [W.eq_of_same h]

/-- Nothing but the place, the stack, the memory and the ranges is said in `s`. -/
def SFrame.bare (s : SFrame) : Bool :=
  Nat.beq s.nw 0 && (Nat.beq s.nb 0 && (s.ret.isNone && (s.facts.isEmpty && (s.gasVars.isEmpty &&
    (Nat.beq s.before 0 && (Nat.beq s.since 0 && Nat.beq s.top 0))))))

theorem SFrame.eq_of_bare {s : SFrame} (h : s.bare = true) :
    s = { pc := s.pc, stack := s.stack, mem := s.mem, out := s.out } := by
  obtain ⟨pc, stack, mem, nw, nb, ret, facts, gasVars, before, since, top, out⟩ := s
  simp only [SFrame.bare, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at h
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  rw [Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3, h4, h5, h6, Nat.eq_of_beq_eq_true h7,
    Nat.eq_of_beq_eq_true h8, Nat.eq_of_beq_eq_true h9]

/-- Whether two trees are the same. A cut counts only when it says nothing but the place, the stack, the memory and
the ranges, and trees with an error count as different. -/
def Tree.same : Tree → Tree → Bool
  | .stuck a, .stuck b => Nat.beq a b
  | .cut a, .cut b => a.bare && (b.bare && (Nat.beq a.pc b.pc && (listSame W.same a.stack b.stack &&
    (listSame writeSame a.mem b.mem && listSame (listSame Piece.same) a.out b.out))))
  | .stop a, .stop b => listSame Piece.same a b
  | .revert a, .revert b => listSame Piece.same a b
  | .branch a t u, .branch b t' u' => a.same b && (t.same t' && u.same u')
  | .read r i t, .read r' i' t' => r.same r' && (Nat.beq i i' && t.same t')
  | .sstore k v t, .sstore k' v' t' => k.same k' && (v.same v' && t.same t')
  | .tstore k v t, .tstore k' v' t' => k.same k' && (v.same v' && t.same t')
  | .log a d t, .log a' d' t' => listSame W.same a a' && (listSame Piece.same d d' && t.same t')
  | .call c d i f r t, .call c' d' i' f' r' t' =>
    decide (c = c') && (d.same d' && (listSame Piece.same i i' && (Nat.beq f f' && (Nat.beq r r' && t.same t'))))
  | _, _ => false

theorem Tree.eq_of_same : ∀ {a b : Tree}, a.same b = true → a = b := by
  intro a
  induction a with
  | stuck _ => intro b h; cases b <;> simp only [Tree.same, Bool.false_eq_true] at h; rw [Nat.eq_of_beq_eq_true h]
  | cut _ =>
    intro b h; cases b <;> simp only [Tree.same, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [SFrame.eq_of_bare h.1, SFrame.eq_of_bare h.2.1, Nat.eq_of_beq_eq_true h.2.2.1,
      eq_of_listSame W.eq_of_same h.2.2.2.1, eq_of_listSame eq_of_writeSame h.2.2.2.2.1,
      eq_of_listSame (eq_of_listSame Piece.eq_of_same) h.2.2.2.2.2]
  | stop _ =>
    intro b h; cases b <;> simp only [Tree.same, Bool.false_eq_true] at h
    rw [eq_of_listSame Piece.eq_of_same h]
  | revert _ =>
    intro b h; cases b <;> simp only [Tree.same, Bool.false_eq_true] at h
    rw [eq_of_listSame Piece.eq_of_same h]
  | bad _ => intro b h; cases b <;> simp only [Tree.same, Bool.false_eq_true] at h
  | branch _ _ _ iht ihu =>
    intro b h; cases b <;> simp only [Tree.same, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [W.eq_of_same h.1, iht h.2.1, ihu h.2.2]
  | read _ _ _ ih =>
    intro b h; cases b <;> simp only [Tree.same, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [Read.eq_of_same h.1, Nat.eq_of_beq_eq_true h.2.1, ih h.2.2]
  | sstore _ _ _ ih =>
    intro b h; cases b <;> simp only [Tree.same, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [W.eq_of_same h.1, W.eq_of_same h.2.1, ih h.2.2]
  | tstore _ _ _ ih =>
    intro b h; cases b <;> simp only [Tree.same, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [W.eq_of_same h.1, W.eq_of_same h.2.1, ih h.2.2]
  | log _ _ _ ih =>
    intro b h; cases b <;> simp only [Tree.same, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [eq_of_listSame W.eq_of_same h.1, eq_of_listSame Piece.eq_of_same h.2.1, ih h.2.2]
  | call _ _ _ _ _ _ ih =>
    intro b h; cases b <;> simp only [Tree.same, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, W.eq_of_same h.2.1, eq_of_listSame Piece.eq_of_same h.2.2.1, Nat.eq_of_beq_eq_true h.2.2.2.1,
      Nat.eq_of_beq_eq_true h.2.2.2.2.1, ih h.2.2.2.2.2]

/-! ## Programs -/

/-- The bitmap of these jump destinations. -/
def destsOf (l : List Nat) : Nat := l.foldl (fun acc d => acc ||| (1 <<< d)) 0

theorem mem_of_testBit_destsOf {l : List Nat} {d : Nat} (h : (destsOf l).testBit d = true) : d ∈ l := by
  have key : ∀ (l : List Nat) (acc : Nat),
      (l.foldl (fun acc d => acc ||| (1 <<< d)) acc).testBit d = true → acc.testBit d = true ∨ d ∈ l := by
    intro l
    induction l with
    | nil => intro acc h; exact .inl h
    | cons k l ih =>
      intro acc h
      rcases ih _ h with h | h
      · rw [Nat.testBit_or, Bool.or_eq_true] at h
        rcases h with h | h
        · exact .inl h
        · rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h
          exact .inr (h ▸ List.mem_cons_self)
      · exact .inr (List.mem_cons_of_mem _ h)
  rcases key l 0 h with h | h
  · rw [Nat.zero_testBit] at h; cases h
  · exact h

/-- A program is its code, when the bitmap has only jump destinations of the code. -/
theorem Prog.is_ofNat {n size dests : Nat} {code : ByteArray} (eq : code = NatCode.ofNat n size)
    (h : Nat.beq (destsOf (NatCode.jumpDests n size)) dests = true) : (⟨n, size, dests⟩ : Prog).Is code where
  eq := eq
  dests d hd := by
    subst eq
    have : (destsOf (NatCode.jumpDests n size)).testBit d = true := by rw [Nat.eq_of_beq_eq_true h]; exact hd
    exact NatCode.isValidJumpDest_ofNat_iff.mpr (mem_of_testBit_destsOf this)

end AaveV3EthereumVerify.Proofs.Sym
