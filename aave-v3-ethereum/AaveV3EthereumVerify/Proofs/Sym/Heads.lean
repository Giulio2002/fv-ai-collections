import AaveV3EthereumVerify.Proofs.Sym.Same

/-!
# Loops whose invariant speaks about the memory (`AaveV3EthereumVerify.Proofs.Sym.Heads`)

A `Place` forgets the memory, and a `Point` keeps ranges that the executor can read by itself. Some loops need more: they
follow pointers that lie in memory, or leave bytes behind that no one knows.

Here the invariant is a statement about the real stack and the real memory of a frame at a jump destination. Where it
holds, its author gives a `Head`, which describes this frame by words with variables, and shows that the tree from there
leads back to the invariant (`Head.Goes`). So different turns of a loop may use different heads. When the executor stops, it
says what it wrote to memory since the head, and `Mem.Has` turns this into facts about the new memory.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Spec

variable {p : Par} {M : Msg} {bound : Nat} {Q : Goal} {log0 : Array Log} {s : SFrame} {e e₀ : Env} {c : Cfg}
  {evm : Frame} {memory : ByteArray} {m : Mem} {a : Nat} {bs : ByteArray}

/-! ## What lies in memory -/

/-- The memory holds these bytes from `a` on. -/
structure Holding (memory : ByteArray) (a : Nat) (bs : ByteArray) : Prop where
  fits : bs.size = 0 ∨ a + bs.size ≤ memory.size
  bytes : ∀ j < bs.size, byteAtOrZero memory (a + j) = byteAtOrZero bs j

/-- All bytes of a write. -/
def Chunk.all (M : Msg) (e : Env) : Chunk → ByteArray
  | .word v => wordBytes (v.eval M e)
  | .data src s n => bufferBytes (src.bytes M e) (s.eval M e).toNat (n.eval M e).toNat
  | .out k n => bufferBytes (e.b k) 0 (min (n.eval M e).toNat (e.b k).size)

theorem Chunk.size_all : ∀ c : Chunk, (c.all M e).size = c.size M e
  | .word _ => size_wordBytes _
  | .data _ _ _ => size_bufferBytes ..
  | .out _ _ => size_bufferBytes ..

theorem Chunk.byte_all : ∀ {c : Chunk} {j : Nat}, j < c.size M e → byteAtOrZero (c.all M e) j = c.byte M e j
  | .word _, _, _ => rfl
  | .data _ _ _, _, h => (byteAtOrZero_bufferBytes ..).trans (ite_eq_left h)
  | .out _ _, _, h => (byteAtOrZero_bufferBytes ..).trans ((ite_eq_left h).trans (by rw [Nat.zero_add]; rfl))

/-- After the writes `m`, the bytes from `a` on are these, in a memory of the size `S`. -/
structure Mem.Has (M : Msg) (e : Env) (S : Nat) (m : Mem) (a : Nat) (bs : ByteArray) : Prop where
  fits : bs.size = 0 ∨ a + bs.size ≤ S
  bytes : ∀ j < bs.size, Mem.at M e (a + j) m = byteAtOrZero bs j

theorem Mem.Has.holding (h : Mem.Has M e memory.size m a bs) (is : Mem.Is M e m memory) : Holding memory a bs :=
  ⟨h.fits, fun j hj => (is.bytes _).trans (h.bytes j hj)⟩

/-- The newest write. -/
theorem Mem.Has.hit {S : Nat} {x : W} {c : Chunk} (within : Mem.Within M e S ((x, c) :: m)) (ha : (x.eval M e).toNat = a)
    (hb : c.all M e = bs) : Mem.Has M e S ((x, c) :: m) a bs := by
  subst ha hb
  refine ⟨?_, fun j hj => ?_⟩
  · rw [Chunk.size_all]
    exact within _ List.mem_cons_self
  · rw [Chunk.size_all] at hj
    rw [Mem.at_cons, ite_eq_left (by omega), Nat.add_sub_cancel_left, Chunk.byte_all hj]

/-- A write somewhere else. -/
theorem Mem.Has.skip {S : Nat} {x : W} {c : Chunk} (h : Mem.Has M e S m a bs)
    (apart : a + bs.size ≤ (x.eval M e).toNat ∨ (x.eval M e).toNat + c.size M e ≤ a ∨ c.size M e = 0) :
    Mem.Has M e S ((x, c) :: m) a bs :=
  ⟨h.fits, fun j hj => by rw [Mem.at_cons_of_apart (by omega)]; exact h.bytes j hj⟩

/-- The memory of the head, when return data number 0 is this memory. -/
theorem Mem.Has.base {S : Nat} (h : Holding memory a bs) (is : e.b 0 = memory) (small : memory.size < P) (grown : memory.size ≤ S) :
    Mem.Has M e S [(W.lit 0, Chunk.data (.ret 0) (.lit 0) (.rsize 0))] a bs := by
  have size : ((W.rsize 0).eval M e).toNat = memory.size := by
    show (BitVec.ofNat 256 (e.b 0).size).toNat = _
    rw [is, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt small
  refine ⟨h.fits.imp id fun h => Nat.le_trans h grown, fun j hj => ?_⟩
  have inside := h.fits.resolve_left (by omega)
  rw [← h.bytes j hj]
  show (if 0 ≤ a + j ∧ a + j < 0 + (W.eval M e (.rsize 0)).toNat then byteAtOrZero (e.b 0) (0 + (a + j - 0)) else 0) = _
  rw [size, is, ite_eq_left (by omega), Nat.zero_add, Nat.sub_zero]

theorem Holding.append {b1 b2 : ByteArray} (h1 : Holding memory a b1) (h2 : Holding memory (a + b1.size) b2) :
    Holding memory a (b1 ++ b2) := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [ByteArray.size_append]
    rcases h1.fits with h | h <;> rcases h2.fits with h' | h' <;> omega
  · rw [ByteArray.size_append] at hj
    rw [EthLib.Base.byteAtOrZero_append]
    by_cases h : j < b1.size
    · rw [ite_eq_left h, h1.bytes j h]
    · rw [ite_eq_right h, ← h2.bytes _ (by omega)]
      congr 1
      omega

theorem Holding.empty : Holding memory a .empty := ⟨.inl rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- Bytes inside the others. -/
theorem Holding.part {b1 b2 b3 : ByteArray} (h : Holding memory a (b1 ++ b2 ++ b3)) : Holding memory (a + b1.size) b2 := by
  have size : (b1 ++ b2 ++ b3).size = b1.size + b2.size + b3.size := by rw [ByteArray.size_append, ByteArray.size_append]
  refine ⟨?_, fun j hj => ?_⟩
  · rcases h.fits with h | h <;> omega
  · rw [Nat.add_assoc, h.bytes _ (by omega), EthLib.Base.byteAtOrZero_append, ByteArray.size_append, ite_eq_left (by omega),
      EthLib.Base.byteAtOrZero_append, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- What a read of these bytes gives. -/
theorem Holding.read (h : Holding memory a bs) : bufferBytes memory a bs.size = bs := by
  refine EthLib.Base.eq_of_byteAtOrZero (size_bufferBytes ..) fun j => ?_
  rw [byteAtOrZero_bufferBytes]
  split
  · rename_i hj
    exact h.bytes j hj
  · exact (EthLib.Base.byteAtOrZero_of_size_le (by omega)).symm

/-- A word in memory. -/
theorem Holding.word {v : U256} (h : Holding memory a (wordBytes v)) : loadWord memory a 32 = v := by
  have read := h.read
  rw [size_wordBytes] at read
  have := congrArg (fun b => loadWord b 0 32) read
  rw [← Logic.wordBytes_loadWord_eq_bufferBytes] at this
  rw [Logic.loadWord_wordBytes, Logic.loadWord_wordBytes] at this
  exact this

theorem Holding.of_word {v : U256} (fits : a + 32 ≤ memory.size) (h : loadWord memory a 32 = v) :
    Holding memory a (wordBytes v) := by
  have bytes : wordBytes v = bufferBytes memory a 32 := by rw [← h, Logic.wordBytes_loadWord_eq_bufferBytes]
  refine ⟨.inr (by rw [size_wordBytes]; exact fits), fun j hj => ?_⟩
  rw [size_wordBytes] at hj
  rw [bytes, byteAtOrZero_bufferBytes, ite_eq_left hj]

/-! ## Heads -/

/-- Frames at a jump destination, by words with variables. Return data number 0 is the whole memory, and number 1 the real
return data. In front of the memory, `cells` names what lies at some addresses, so that the executor finds it there. -/
structure Head where
  pc : Nat
  stack : List W
  facts : Facts := []
  cells : Mem := []
  /-- The variables have numbers below this one. -/
  nw : Nat
  /-- And so has the return data. -/
  nb : Nat := 2

namespace Head

/-- The frame just after the jump destination. Variable `nw` is the gas that is left there. -/
def frame (h : Head) : SFrame where
  pc := h.pc + 1
  stack := h.stack
  mem := h.cells ++ [(.lit 0, .data (.ret 0) (.lit 0) (.rsize 0))]
  nw := h.nw + 1
  nb := h.nb
  ret := some 1
  facts := h.facts
  gasVars := [h.nw]
  since := P
  top := 2 ^ 138

/-- With the values of `e`, the head describes the frames with this stack and this memory. -/
structure Shows (h : Head) (M : Msg) (e : Env) (stack : List U256) (memory : ByteArray) : Prop where
  stack : stack = h.stack.map (W.eval M e)
  facts : h.facts.Hold M e
  cells : ∀ x ∈ h.cells, Holding memory (x.1.eval M e).toNat (x.2.all M e)

theorem Shows.mem {h : Head} {stack : List U256} (shows_ : h.Shows M e stack memory) (is : e.b 0 = memory)
    (small : memory.size < P) (words : memory.size % 32 = 0) : Mem.Is M e h.frame.mem memory := by
  have size : ((W.rsize 0).eval M e).toNat = memory.size := by
    show (BitVec.ofNat 256 (e.b 0).size).toNat = _
    rw [is, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt small
  have base : ∀ i, Mem.at M e i [(W.lit 0, Chunk.data (.ret 0) (.lit 0) (.rsize 0))] = byteAtOrZero memory i := fun i => by
    show (if 0 ≤ i ∧ i < 0 + (W.eval M e (.rsize 0)).toNat then byteAtOrZero (e.b 0) (0 + (i - 0)) else 0) = _
    rw [size, is, Nat.zero_add, Nat.zero_add, Nat.sub_zero]
    split
    · rfl
    · exact (EthLib.Base.byteAtOrZero_of_size_le (by omega)).symm
  refine ⟨fun i => ?_, fun w hw => ?_, words⟩
  · show byteAtOrZero memory i = Mem.at M e i (h.cells ++ _)
    have cells := shows_.cells
    generalize h.cells = l at cells
    induction l with
    | nil => exact (base i).symm
    | cons x l ih =>
      obtain ⟨x, k⟩ := x
      show _ = Mem.at M e i ((x, k) :: (l ++ _))
      rw [Mem.at_cons]
      split
      · rename_i cov
        have holds := cells _ List.mem_cons_self
        have := holds.bytes (i - (x.eval M e).toNat) (by rw [Chunk.size_all]; show _ < k.size M e; omega)
        rw [Chunk.byte_all (show _ < k.size M e by omega)] at this
        rw [← this]
        show _ = byteAtOrZero memory ((x.eval M e).toNat + _)
        congr 1
        omega
      · exact ih fun y hy => cells y (List.mem_cons_of_mem _ hy)
  · rcases List.mem_append.mp hw with hw | hw
    · have := (shows_.cells w hw).fits
      rwa [Chunk.size_all] at this
    · rw [List.mem_singleton.mp hw]
      right
      show 0 + (W.eval M e (.rsize 0)).toNat ≤ memory.size
      omega

/-- The values of the variables, with the gas, the memory and the return data of a real frame. -/
def env (h : Head) (v : Nat → U256) (b : Nat → ByteArray) (evm : Frame) : Env where
  w i := if i = h.nw then BitVec.ofNat 256 evm.gas else v i
  b k := if k = 0 then evm.memory else if k = 1 then evm.returnData else b k

theorem sat {h : Head} {v : Nat → U256} {b : Nat → ByteArray} (fits : p.Fits M) (all : 2 ^ 138 ≤ p.L.reply)
    (pc : h.pc = s.pc) (sat : Sat p M log0 s e₀ c evm) (sizes : ∀ k, (b k).size ≤ p.L.reply)
    (shows_ : ∀ e, p.L.Hold M e → (∀ i < h.nw, e.w i = v i) → e.b 0 = evm.memory → (∀ k, 2 ≤ k → k < h.nb → e.b k = b k) →
      h.Shows M e evm.stack.val evm.memory) (nb : 2 ≤ h.nb) :
    Sat p M log0 h.frame (h.env v b (afterDest evm)) c (afterDest evm) := by
  have val := sat.val e₀ (.refl sat.hold)
  have fix := sat.fix
  have gasP := fits.gas
  have paid := fix.fits
  have size : evm.memory.size < 2 ^ 138 := size_lt_of_gas (gas := M.gas) (by omega) gasP
  have ret : evm.returnData.size ≤ p.L.reply := by
    rw [val.ret]
    split
    · exact Nat.zero_le _
    · exact sat.hold.reply _
  refine ⟨⟨fix.running, fix.error, fix.output, fix.message, fix.code, fix.jumps, ?_, fix.world, fix.logs, ?_, ?_,
    fun hne => ?_, ?_, fix.depth⟩, ⟨sat.hold.calldata, fun k => ?_, sat.hold.small, sat.hold.smallCalldata⟩,
    fun e he => ?_⟩
  · show evm.pc + 1 = h.pc + 1
    rw [fix.pc, pc]
  · show evm.gas - 1 + memoryGasCost evm.memory.size ≤ M.gas
    omega
  · show M.gas ≤ evm.gas - 1 + memoryGasCost evm.memory.size + p.slack + 0 + P + uses c.done
    omega
  · show M.gas ≤ p.slack + p.lax + 0 + uses c.done.dropLast + 64 * (evm.gas - 1 + memoryGasCost evm.memory.size + P) + 63
    omega
  · exact Nat.le_of_lt size
  · show (if k = 0 then evm.memory else if k = 1 then evm.returnData else b k).size ≤ p.L.reply
    split
    · omega
    · split
      · exact ret
      · exact sizes k
  · have hb : e.b 0 = evm.memory := he.b 0 (by show 0 < h.nb; omega)
    have at_ := shows_ e he.hold (fun i hi => (he.w i (Nat.lt_succ_of_lt hi)).trans (ite_eq_right (Nat.ne_of_lt hi))) hb
      fun k h2 hk => (he.b k hk).trans ((ite_eq_right (by omega)).trans (ite_eq_right (by omega)))
    refine ⟨at_.stack, at_.mem hb (Nat.lt_trans size (by decide)) val.mem.words, ?_, at_.facts, fun i hi => ?_⟩
    · exact (he.b 1 (by show 1 < h.nb; omega)).symm
    · rw [List.mem_singleton.mp hi, he.w _ (Nat.lt_succ_self _)]
      show evm.gas - 1 ≤ (if h.nw = h.nw then BitVec.ofNat 256 (evm.gas - 1) else _).toNat
      rw [ite_eq_left rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold P at gasP; omega)]

/-! ## Loops -/

/-- Where the executor stops, the place, the stack and the memory are kept. With a `ghost`, the variable of the gas at the
last head, it also checks that a gas opcode or a jump destination was paid since then. -/
def arrive (pcs : List Nat) (ghost : Option Nat) (s : SFrame) : Tree :=
  bif (match ghost with
    | none => true
    | some g => s.gasVars.contains g) && pcs.any fun pc => Nat.beq pc s.pc then
    .cut { pc := s.pc, stack := s.stack, mem := s.mem }
  else .stuck s.pc

/-- All that the code does from a head, up to the next of these places. -/
def tree (p : Par) (pcs : List Nat) (n : Nat) (h : Head) : Tree :=
  (explore p (fun s => pcs.any fun pc => Nat.beq pc s.pc) n h.frame).bind (arrive pcs (some h.nw))

/-- All places are jump destinations. -/
def dests (p : Par) (pcs : List Nat) : Bool := pcs.all fun pc => Nat.blt pc p.pr.size && Nat.beq (p.pr.byte pc) 0x5b

/-- An invariant: what it says of the place, the stack, the memory, the gas that is left, and the world. -/
abbrev Inv := Nat → List U256 → ByteArray → Nat → Cfg → Prop

/-- The invariant holds of every real frame where the executor stops, if `bound` holds of its gas. -/
def Back (M : Msg) (e : Env) (bound : Nat → Prop) (I : Inv) (s : SFrame) (c : Cfg) : Prop :=
  ∀ g, bound g → ∀ memory, Mem.Is M e s.mem memory → memory.size < 2 ^ 138 →
    I s.pc (s.stack.map (W.eval M e)) memory g c

/-- Some head describes this frame, and the tree from there leads back to the invariant. -/
def Goes (p : Par) (M : Msg) (Q : Goal) (log0 : Array Log) (pcs : List Nat) (n : Nat) (I : Inv) (pc : Nat)
    (stack : List U256) (memory : ByteArray) (g : Nat) (c : Cfg) : Prop :=
  ∃ (h : Head) (v : Nat → U256) (b : Nat → ByteArray), (h.pc = pc ∧ 2 ≤ h.nb) ∧ (∀ k, (b k).size ≤ p.L.reply) ∧
    ∀ e, p.L.Hold M e → (∀ i < h.nw, e.w i = v i) → e.b 0 = memory → (∀ k, 2 ≤ k → k < h.nb → e.b k = b k) →
      h.Shows M e stack memory ∧ (h.tree p pcs n).holds (Back M e (· < g) I) Q M log0 e c

/-- Every run from one of the places meets the goal, if the invariant holds there. -/
theorem covers (code : p.Fits M) (all : 2 ^ 138 ≤ p.L.reply) (big : P ≤ p.B)
    {pcs : List Nat} {n : Nat} (dests : Head.dests p pcs = true) {I : Inv}
    (keep : ∀ pc ∈ pcs, ∀ stack memory g c, Q.At M c → memory.size < 2 ^ 138 → I pc stack memory g c →
      Goes p M Q log0 pcs n I pc stack memory g c) :
    ∀ (g : Nat) {s : SFrame} {e₀ : Env} {c : Cfg} {evm : Frame}, evm.gas = g → s.pc ∈ pcs →
      Sat p M log0 s e₀ c evm → Q.At M c → I s.pc evm.stack.val evm.memory evm.gas c → Covers p M bound Q c.done evm := by
  intro g
  induction g using Nat.strongRecOn with
  | ind g ih =>
  intro s e₀ c evm hg hp sat sent inv
  have gasP := code.gas
  have paid := sat.fix.fits
  have size : evm.memory.size < 2 ^ 138 := size_lt_of_gas (gas := M.gas) (by omega) gasP
  obtain ⟨h, v, b, ⟨pc, nb⟩, sizes, goes⟩ := keep s.pc hp _ _ _ c sent size inv
  have check := List.all_eq_true.mp dests s.pc hp
  rw [Bool.and_eq_true] at check
  obtain ⟨inside, dest⟩ := check
  have at_ : At p s .jumpdest := by
    refine ⟨Nat.le_of_ble_eq_true inside, ?_⟩
    rw [Nat.eq_of_beq_eq_true dest]
    rfl
  have hstep := sat.step_eq code at_ (run := jumpdestStep) rfl
  rw [jumpdestStep_eq, charge_next, show GasCosts.OPCODE_JUMPDEST = 1 from rfl] at hstep
  by_cases less : evm.gas < 1
  · rw [ite_eq_left less] at hstep
    refine Covers.halt sat.fix.running hstep (sent _ sat.fix.world) (.inl (.inl ⟨rfl, ?_, fun _ => ?_⟩)) <;> omega
  · rw [ite_eq_right less] at hstep
    refine Covers.next (after := afterDest evm) sat.fix.running hstep (.inl (.refl _)) (sent _ sat.fix.world) ?_
    have sat' := Head.sat code all pc sat sizes (fun e hold hw h0 hb => (goes e hold hw h0 hb).1) nb
    refine explore_sound code (fun s => pcs.any fun pc => Nat.beq pc s.pc) n h.frame
      (fun s' e' c' => (arrive pcs (some h.nw) s').holds (Back M e' (· < evm.gas) I) Q M log0 e' c' ∧
        (e'.w h.nw).toNat = evm.gas - 1) _ c _ sat' sent
      (fun s' e₁ c' evm' sat'' sent' known => ?_) fun e he => ?_
    · obtain ⟨back, value⟩ := known e₁ (.refl sat''.hold)
      have val := sat''.val e₁ (.refl sat''.hold)
      have paid' := sat''.fix.fits
      unfold arrive at back
      cases ok : ((match some h.nw with | none => true | some g => s'.gasVars.contains g) &&
          pcs.any fun pc => Nat.beq pc s'.pc) with
      | false => rw [ok] at back; exact back.elim
      | true =>
        rw [ok, Bool.cond_true] at back
        obtain ⟨ghost, place⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨pc', mem, eq⟩ := List.any_eq_true.mp place
        have less := val.gasVars _ (List.contains_iff_mem.mp ghost)
        refine ih evm'.gas (by omega) rfl (Nat.eq_of_beq_eq_true eq ▸ mem) sat'' sent' ?_
        rw [val.stack]
        exact back _ (by show _ < evm.gas; omega) _ val.mem (size_lt_of_gas (gas := M.gas) (by omega) gasP)
    · have hw : ∀ i < h.nw, e.w i = v i := fun i hi =>
        (he.w i (Nat.lt_succ_of_lt hi)).trans (ite_eq_right (Nat.ne_of_lt hi))
      have value : (e.w h.nw).toNat = evm.gas - 1 := by
        rw [he.w _ (Nat.lt_succ_self _)]
        show (if h.nw = h.nw then BitVec.ofNat 256 (evm.gas - 1) else _).toNat = _
        rw [ite_eq_left rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold P at gasP; omega)]
      have tree := (goes e he.hold hw (he.b 0 (by show 0 < h.nb; omega)) fun k h2 hk =>
        (he.b k hk).trans ((ite_eq_right (by omega)).trans (ite_eq_right (by omega)))).2
      exact ((Tree.holds_bind _ _ _ _).mp tree).mono fun s' c' hs' => ⟨hs', value⟩

/-- Every run from the start meets the goal, when the executor starts with the facts `F0` and stops at the places. -/
theorem good {entry : TransactionState} {entrySubstate : Substate}
    (code : p.Fits M) (holds : p.Holds M) (all : 2 ^ 138 ≤ p.L.reply) (big : P ≤ p.B)
    {pcs : List Nat} {n k : Nat} (dests : Head.dests p pcs = true) {I : Inv}
    (keep : ∀ pc ∈ pcs, ∀ stack memory g c, Q.At M c → memory.size < 2 ^ 138 → I pc stack memory g c →
      Goes p M Q entrySubstate.logs pcs n I pc stack memory g c)
    {F0 : Facts} (hF : ∀ e, p.L.Hold M e → F0.Hold M e) {stops : SFrame → Bool} (sent : Q.At M (.start M entry))
    (tree : ∀ e, p.L.Hold M e → ((explore p stops k { facts := F0 }).bind (arrive pcs none)).holds
      (Back M e (· ≤ M.gas) I) Q M entrySubstate.logs e (.start M entry))
    {calls : List OutCall} {last : Frame} {runChild : MessageRunner Spec.F Nat M.gas}
    (path : Path runChild (firstFrame M entry entrySubstate) calls last) (real : ∀ oc ∈ calls, RealCall p.L oc) :
    Good p M Q calls last := by
  refine explore_sound code stops k { facts := F0 } (fun s e c => (arrive pcs none s).holds
      (Back M e (· ≤ M.gas) I) Q M entrySubstate.logs e c) .start (.start M entry) _
    (sat_start holds hF) sent (fun s' e₁ c' evm' sat' sent' known => ?_)
    (fun e he => (Tree.holds_bind _ _ _ _).mp (tree e he.hold)) runChild calls last path real
  have back := known e₁ (.refl sat'.hold)
  have val := sat'.val e₁ (.refl sat'.hold)
  have paid := sat'.fix.fits
  unfold arrive at back
  cases ok : ((match (none : Option Nat) with | none => true | some g => s'.gasVars.contains g) &&
      pcs.any fun pc => Nat.beq pc s'.pc) with
  | false => rw [ok] at back; exact back.elim
  | true =>
    rw [ok, Bool.cond_true] at back
    obtain ⟨-, place⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨pc', mem, eq⟩ := List.any_eq_true.mp place
    refine covers code all big dests keep _ rfl (Nat.eq_of_beq_eq_true eq ▸ mem) sat' sent' ?_
    rw [val.stack]
    exact back _ (by show _ ≤ M.gas; omega) _ val.mem (size_lt_of_gas (gas := M.gas) (by omega) code.gas)

end Head

end AaveV3EthereumVerify.Proofs.Sym
