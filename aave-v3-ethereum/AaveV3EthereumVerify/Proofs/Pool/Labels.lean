import AaveV3EthereumVerify.Proofs.Pool.Getters
import AaveV3EthereumVerify.Proofs.Pool.Strings

/-!
# F-28: the two views of an eMode label (`AaveV3EthereumVerify.Proofs.Pool.Labels`)

Both views copy the label from the storage to memory: a short one with a single word, and a long one with a loop. Then
`getEModeCategoryLabel` encodes it alone, and `getEModeCategoryData` as the last member of a struct.
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Base (U256 Address toAddressMasked byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.AavePoolEthImpl
open AaveV3EthereumVerify.Proofs.Sym
open AaveV3EthereumVerify.Code.AavePoolEthImpl

variable {static : Prop} {M : Msg} {state : TransactionState} {substate : Substate} {whole : Script} {e : Env} {c : Cfg}
  {w : World} {text memory memory' : ByteArray} {F : Facts}

namespace Label

/-- The slot of the category, and the slot of its label. -/
abbrev category : W := .hash2 (low' (cd 4) 0xff) (.lit 0x37)
abbrev slot : W := plus 1 category

/-- The frame stops at `pc`, after these writes to memory. -/
abbrev at_ (pc : Nat) (stack : List W) (mem : Mem) : Tree := .cut { pc, stack, mem }

/-- The whole memory of the head. -/
abbrev before : W × Chunk := (.lit 0, .data (.ret 0) (.lit 0) (.rsize 0))

/-- The word that the copy of `n` bytes takes up. -/
abbrev up (n : W) : W := .bin .mul (.bin .div (plus 0x1f n) (.lit 0x20)) (.lit 0x20)

/-- The output: the bytes of the label, with zeros up to a whole number of words. -/
abbrev tail : List Piece :=
  [.src (.ret 2) (.lit 0) (.rsize 2), .zeros (.bin .sub (.bin .and (plus 0x1f (.rsize 2)) (.lit
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) (.rsize 2))]

/-! ## `getEModeCategoryLabel` -/

def places : List Nat := [0x1296, 0x53c]

/-- The writes before the copy. -/
abbrev startWrites (n : W) : Mem :=
  [(.lit 0x80, .word n), (.lit 0x40, .word (plus 0xa0 (up n))), (.lit 0x20, .word (.lit 0x37)), (.lit 0, .word (low' (cd 4) 0xff))]

def start : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) 0xff) <|
  .read (.sload slot) 0 <|
  lengthOf (.var 0) fun n =>
  .read (.sload slot) 1 <|
  lengthOf (.var 1) fun m =>
  .branch m (
    .branch (.bin .lt (.lit 0x1f) m)
      (at_ 0x1296 [.lit 0xa0, .hash1 slot, plus 0xa0 m, n, slot, .lit 0x80, .lit 0x60, cd 4, .lit 0x53c, sel]
        [(.lit 0, .word slot), (.lit 0x80, .word n), (.lit 0x40, .word (plus 0xa0 (up n))), (.lit 0x20, .word (.lit 0x37))]) <|
    .read (.sload slot) 2 <|
    at_ 0x53c [.lit 0x80, sel] ((.lit 0xa0, .word (upper (.var 2))) :: startWrites n)) <|
  at_ 0x53c [.lit 0x80, sel] (startWrites n)

/-- Variable 0 is the number of words that are copied, 1 the slot of the next word, 2 the size of the label, 3 the slot of
the label, 4 the argument, and 5 the selector. -/
def wordHead : Head where
  pc := 0x1296
  stack := [plus 0xa0 (.bin .mul (.lit 0x20) (.var 0)), .var 1, plus 0xa0 (.var 2), .var 2, .var 3, .lit 0x80, .lit 0x60,
    .var 4, .lit 0x53c, .var 5]
  facts := [notAbove (2 ^ 40) (.var 0), notAbove (2 ^ 40) (.var 2)]
  nw := 6

abbrev wordWrites : Mem := [(plus 0xa0 (.bin .mul (.lit 0x20) (.var 0)), .word (.var 7)), before]

def wordTurn : Tree :=
  .read (.sload (.var 1)) 7 <|
  .branch (.bin .gt (plus 0xa0 (.var 2)) (plus 0xc0 (.bin .mul (.lit 0x20) (.var 0))))
    (at_ 0x1296 [plus 0xc0 (.bin .mul (.lit 0x20) (.var 0)), plus 1 (.var 1), plus 0xa0 (.var 2), .var 2, .var 3, .lit 0x80,
      .lit 0x60, .var 4, .lit 0x53c, .var 5] wordWrites) <|
  at_ 0x53c [.lit 0x80, .var 5] wordWrites

/-- The label is in memory. Return data number 2 is the label, variable 0 the selector, and 1 the number of bytes from the
end of the label to the free pointer. -/
def doneHead : Head where
  pc := 0x53c
  stack := [.lit 0x80, .var 0]
  facts := [notAbove (2 ^ 40) (.rsize 2), notAbove (2 ^ 40) (.var 1)]
  cells := [(.lit 0x40, .word (plus 0xa0 (.bin .add (.rsize 2) (.var 1)))), (.lit 0x80, .word (.rsize 2)),
    (.lit 0xa0, .data (.ret 2) (.lit 0) (.rsize 2))]
  nw := 2
  nb := 3

def doneTurn : Tree := .stop (.word (.lit 0x20) :: .word (.rsize 2) :: tail)

theorem dests : Head.dests anySize places = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem start_is : (explore anySize (fun s => places.any fun pc => Nat.beq pc s.pc) STEPS { facts := known 0x2083e183 }).bind
    (Head.arrive places none) = start := Tree.eq_of_same (by decide +kernel)

set_option maxRecDepth 100000 in
theorem wordTurn_is : wordHead.tree anySize places STEPS = wordTurn := Tree.eq_of_same (by decide +kernel)

set_option maxRecDepth 100000 in
theorem doneTurn_is : doneHead.tree anySize places STEPS = doneTurn := Tree.eq_of_same (by decide +kernel)

/-! ### The words of the label -/

/-- The slot of the next word. -/
theorem next_chunk {x : W} {s : U256} {i : Nat} (h : x.eval M e = chunkSlot s i) :
    (plus 1 x).eval M e = chunkSlot s (i + 1) := by
  show BitVec.ofNat 256 1 + x.eval M e = keccak (wordBytes s) + natWord (i + 1)
  rw [h, show natWord (i + 1) = natWord i + natWord 1 from BitVec.ofNat_add ..]
  show natWord 1 + (keccak (wordBytes s) + natWord i) = _
  rw [BitVec.add_comm, BitVec.add_assoc]

/-- What a word of a long label is. -/
theorem word_of {id : BitVec 8} {i : Nat} (holds : w.HoldsString (World.labelSlot id) text) (long : 32 ≤ text.size)
    (more : 32 * i < text.size) : w.storage (chunkSlot (World.labelSlot id) i) = loadWord text (32 * i) 32 :=
  holds.body i (by unfold chunks; rw [ite_eq_right (by omega)]; omega)

/-- A turn writes one word of the label, and keeps what lies before it. -/
theorem word_written {base i : Nat} {x v : W} (at_ : (x.eval M e).toNat = base + 32 * i)
    (word : v.eval M e = loadWord text (32 * i) 32) (hb : e.b 0 = memory) (size : memory.size < 2 ^ 138)
    (kept : Holding memory base (firstWords text i)) (is : Mem.Is M e [(x, .word v), before] memory') :
    Holding memory' base (firstWords text (i + 1)) ∧
      ∀ q bs, q + bs.size ≤ base → Holding memory q bs → Holding memory' q bs := by
  have make := is.make (ws := [(base + 32 * i, wordBytes (loadWord text (32 * i) 32)), (0, memory)])
    (.cons at_ (chunk_word word) <| .cons rfl (before_bytes hb size) .nil)
  have grown : memory.size ≤ memory'.size := Make_grown make (by inside)
  refine ⟨?_, fun q bs le holds => make.holding (.skip (.inl (by omega)) (.old .base grown holds))⟩
  rw [firstWords_next]
  refine .append (make.holding (.skip (.inl (by rw [size_bufferBytes])) (.old .base grown kept))) (make.holding ?_)
  rw [size_bufferBytes]
  exact .hit (make.fits (by inside))

/-- The loop goes on while bytes are left. -/
theorem more_iff {a b : W} {p q : Nat} (ha : a.eval M e = natWord p) (hb : b.eval M e = natWord q) (hp : p < 2 ^ 256)
    (hq : q < 2 ^ 256) : (W.bin .gt a b).eval M e ≠ 0 ↔ q < p := by
  rw [← W.true_iff]
  show (b.eval M e).toNat < (a.eval M e).toNat ↔ _
  rw [ha, hb, word_toNat hp, word_toNat hq]

/-! ### The invariant -/

/-- What is left to do: to return the label. -/
abbrev answers (w : World) (text : ByteArray) : Script := .finish w #[] (encodeArgs [.bytes text])

/-- What holds at the two places. -/
inductive Inv (M : Msg) (state : TransactionState) (substate : Substate) (whole : Script) (w : World) (id : BitVec 8)
    (text : ByteArray) : Nat → List U256 → ByteArray → Nat → Cfg → Prop
  /-- `i` words are copied. -/
  | word {i g : Nat} {memory : ByteArray} {c : Cfg} {arg name : U256} (long : 32 ≤ text.size) (more : 32 * i < text.size)
      (free : Holding memory 0x40 (wordBytes (natWord (0xa0 + room text.size))))
      (length : Holding memory 0x80 (wordBytes (natWord text.size)))
      (kept : Holding memory 0xa0 (firstWords text i))
      (world : c.w = w) (logs : c.logs = #[]) (left : Left M state substate whole c.done (answers w text)) :
      Inv M state substate whole w id text 0x1296 [natWord (0xa0 + 32 * i), chunkSlot (World.labelSlot id) i,
        natWord (0xa0 + text.size), natWord text.size, World.labelSlot id, natWord 0x80, natWord 0x60, arg, natWord 0x53c, name]
        memory g c
  /-- The label is in memory. -/
  | done {g : Nat} {memory : ByteArray} {c : Cfg} {name : U256}
      (free : Holding memory 0x40 (wordBytes (natWord (0xa0 + room text.size))))
      (length : Holding memory 0x80 (wordBytes (natWord text.size)))
      (kept : Holding memory 0xa0 text)
      (world : c.w = w) (logs : c.logs = #[]) (left : Left M state substate whole c.done (answers w text)) :
      Inv M state substate whole w id text 0x53c [natWord 0x80, name] memory g c

theorem word_turn {id : BitVec 8} {i g : Nat} {arg name : U256} (holds : w.HoldsString (World.labelSlot id) text)
    (few : text.size < 2 ^ 32) (long : 32 ≤ text.size) (more : 32 * i < text.size)
    (free : Holding memory 0x40 (wordBytes (natWord (0xa0 + room text.size))))
    (length : Holding memory 0x80 (wordBytes (natWord text.size))) (kept : Holding memory 0xa0 (firstWords text i))
    (size : memory.size < 2 ^ 138) (world : c.w = w) (logs : c.logs = #[])
    (left : Left M state substate whole c.done (answers w text)) :
    Head.Goes anySize M (doing static M state substate whole) substate.logs places STEPS
      (Inv M state substate whole w id text) 0x1296 [natWord (0xa0 + 32 * i), chunkSlot (World.labelSlot id) i,
        natWord (0xa0 + text.size), natWord text.size, World.labelSlot id, natWord 0x80, natWord 0x60, arg, natWord 0x53c,
        name] memory g c := by
  refine ⟨wordHead, (fun
      | 0 => natWord i | 1 => chunkSlot (World.labelSlot id) i | 2 => natWord text.size | 3 => World.labelSlot id | 4 => arg
      | 5 => name | _ => 0),
    fun _ => .empty, ⟨rfl, by decide⟩, fun _ => Nat.zero_le _, fun e hold hw hb _ => ?_⟩
  have w0 : (W.var 0).eval M e = natWord i := hw 0 (by decide)
  have w2 : (W.var 2).eval M e = natWord text.size := hw 2 (by decide)
  have here : (plus 0xa0 (.bin .mul (.lit 0x20) (.var 0))).eval M e = natWord (0xa0 + 32 * i) := by number
  have next : (plus 0xc0 (.bin .mul (.lit 0x20) (.var 0))).eval M e = natWord (0xa0 + 32 * (i + 1)) := by number
  have last : (plus 0xa0 (.var 2)).eval M e = natWord (0xa0 + text.size) := by number
  have w1 : (W.var 1).eval M e = chunkSlot (World.labelSlot id) i := hw 1 (by decide)
  have w3 : (W.var 3).eval M e = World.labelSlot id := hw 3 (by decide)
  have w4 : (W.var 4).eval M e = arg := hw 4 (by decide)
  have w5 : (W.var 5).eval M e = name := hw 5 (by decide)
  refine ⟨⟨?_, ?_, cells_nil⟩, ?_⟩
  · exact (vals_cons here <| vals_cons w1 <| vals_cons last <| vals_cons w2 <| vals_cons w3 <| vals_cons eval_lit <|
      vals_cons eval_lit <| vals_cons w4 <| vals_cons eval_lit <| vals_cons w5 vals_nil).symm
  · exact holds_notAbove w0 (by omega) (by decide) <| holds_notAbove w2 (by omega) (by decide) holds_nil
  rw [wordTurn_is]
  have after : ∀ memory', (W.var 7).eval M e = loadWord text (32 * i) 32 → Mem.Is M e wordWrites memory' →
      Holding memory' 0x40 (wordBytes (natWord (0xa0 + room text.size))) ∧ Holding memory' 0x80 (wordBytes (natWord text.size)) ∧
        Holding memory' 0xa0 (firstWords text (i + 1)) := fun memory' word is => by
    obtain ⟨now, old⟩ := word_written (by rw [here]; exact word_toNat (by omega)) word hb size kept is
    exact ⟨old _ _ (by rw [size_wordBytes]; decide) free, old _ _ (by rw [size_wordBytes]) length, now⟩
  have word : e.w 7 = (Read.sload (.var 1)).value M e c.w → (W.var 7).eval M e = loadWord text (32 * i) 32 := fun h => by
    rw [← word_of holds long more, ← world, ← w1]
    exact h
  have more_ := more_iff last next (by omega) (by omega)
  refine (Does.read fun h => .branch (fun yes left => ?_) fun no left => ?_) left
  · intro g' _ memory' is _
    obtain ⟨free', length', kept'⟩ := after memory' (word h) is
    show Inv M state substate whole w id text 0x1296 (List.map _ _) memory' g' c
    rw [vals_cons next <| vals_cons (next_chunk w1) <| vals_cons last <| vals_cons w2 <| vals_cons w3 <| vals_cons eval_lit <|
      vals_cons eval_lit <| vals_cons w4 <| vals_cons eval_lit <| vals_cons w5 vals_nil]
    exact .word long (by have := more_.mp yes; omega) free' length' kept' world logs left
  · intro g' _ memory' is _
    obtain ⟨free', length', kept'⟩ := after memory' (word h) is
    show Inv M state substate whole w id text 0x53c (List.map _ _) memory' g' c
    rw [vals_cons eval_lit <| vals_cons w5 vals_nil]
    have all : text.size ≤ 32 * (i + 1) := by
      have : ¬0xa0 + 32 * (i + 1) < 0xa0 + text.size := fun h => more_.mpr h no
      omega
    exact .done free' length' (holding_text kept' all) world logs left

/-- The output of the view. -/
theorem output_eq (text : ByteArray) :
    encodeArgs [.bytes text] = wordBytes (natWord 0x20) ++ (wordBytes (natWord text.size) ++ padded text) := by
  simp only [encodeArgs, Abi.encode, Abi.heads, Abi.tails, List.length_cons, List.length_nil, ByteArray.append_empty]

theorem done_turn {id : BitVec 8} {g : Nat} {name : U256} (few : text.size < 2 ^ 32)
    (free : Holding memory 0x40 (wordBytes (natWord (0xa0 + room text.size))))
    (length : Holding memory 0x80 (wordBytes (natWord text.size))) (kept : Holding memory 0xa0 text)
    (world : c.w = w) (logs : c.logs = #[]) (left : Left M state substate whole c.done (answers w text)) :
    Head.Goes anySize M (doing static M state substate whole) substate.logs places STEPS
      (Inv M state substate whole w id text) 0x53c [natWord 0x80, name] memory g c := by
  refine ⟨doneHead, (fun | 0 => name | 1 => natWord (room text.size - text.size) | _ => 0), (fun | 2 => text | _ => .empty),
    ⟨rfl, by decide⟩, fun k => ?_, fun e hold hw hb hr => ?_⟩
  · match k with
    | 2 => show text.size ≤ 2 ^ 138; omega
    | 0 | 1 | _ + 3 => exact Nat.zero_le _
  have w0 : (W.var 0).eval M e = name := hw 0 (by decide)
  have w1 : (W.var 1).eval M e = natWord (room text.size - text.size) := hw 1 (by decide)
  have b2 : e.b 2 = text := hr 2 (by decide) (by decide)
  have size_ : (W.rsize 2).eval M e = natWord text.size := by rw [eval_rsize, b2]
  have range := room_range text.size
  refine ⟨⟨(vals_cons eval_lit <| vals_cons w0 vals_nil).symm, ?_, ?_⟩, ?_⟩
  · exact holds_notAbove size_ (by omega) (by decide) <| holds_notAbove w1 (by omega) (by decide) holds_nil
  · exact cells_cons free rfl (chunk_word (by number)) <| cells_cons length rfl (chunk_word size_) <|
      cells_cons kept rfl (chunk_reply (by rw [b2]; omega) b2) cells_nil
  rw [doneTurn_is]
  refine Does.finish world logs ?_ left
  rw [output_eq, ← text_tail (M := M) b2 (by omega), ← size_]
  rfl

theorem starts {id : BitVec 8} (A : Args M.calldata 0x2083e183 [numWord id])
    (holds : w.HoldsString (World.labelSlot id) text) (few : text.size < 2 ^ 32) (small : Small M e) {bound : Nat → Prop}
    (left : Left M state substate whole [] (answers w text)) :
    start.holds (Head.Back M e bound (Inv M state substate whole w id text)) (doing static M state substate whole) M
      substate.logs e ⟨w, #[], []⟩ := by
  have a0 : (cd 4).eval M e = numWord id := args_word A 0 rfl
  have f0 : (fits (cd 4) 0xff).eval M e ≠ 0 := fits_num a0
  have at_slot : slot.eval M e = World.labelSlot id :=
    slot_number_plus (holds_cons f0 holds_nil) (b := cd 4) (n := 1) (p := 0x37) (by decide +kernel) a0
  have word : ∀ k, e.w k = (Read.sload slot).value M e w → (W.var k).eval M e = stringWord text := fun k h => by
    rw [← holds.head, ← at_slot]
    exact h
  have before_ : ∀ {n : W} {memory' : ByteArray}, n.eval M e = natWord text.size → Mem.Is M e (startWrites n) memory' →
      Holding memory' 0x40 (wordBytes (natWord (0xa0 + room text.size))) ∧
        Holding memory' 0x80 (wordBytes (natWord text.size)) := by
    intro n memory' hn is
    have free : (plus 0xa0 (up n)).eval M e = natWord (0xa0 + room text.size) := eval_add eval_lit (eval_room hn (by omega))
    have make := is.make (ws := [(0x80, wordBytes (natWord text.size)), (0x40, wordBytes (natWord (0xa0 + room text.size))),
      (0x20, wordBytes (natWord 0x37)), (0, wordBytes ((low' (cd 4) 0xff).eval M e))])
      (.cons rfl (chunk_word hn) <| .cons rfl (chunk_word free) <| .cons rfl (chunk_word rfl) <| .cons rfl (chunk_word rfl) .nil)
    exact ⟨make.holding (.skip (by apart) <| .hit (make.fits (by inside))), make.holding (.hit (make.fits (by inside)))⟩
  refine (Does.no (args_long A small rfl) <| .yes f0 <| .read fun h0 => does_length (word 0 h0) (by omega) fun n hn =>
    .read fun h1 => does_length (word 1 h1) (by omega) fun m hm => .branch (fun some => .branch (fun long left => ?_) fun short =>
      .read fun h2 left => ?_) fun none left => ?_) left
  · intro g _ memory' is _
    have long : 32 ≤ text.size := by
      have : (W.bin .lt (.lit 0x1f) m).True M e := (W.true_iff _).mpr long
      have : (BitVec.ofNat 256 0x1f).toNat < (m.eval M e).toNat := this
      rw [hm, word_toNat (by omega), ofNat_toNat (by decide)] at this
      exact this
    have free : (plus 0xa0 (up n)).eval M e = natWord (0xa0 + room text.size) := eval_add eval_lit (eval_room hn (by omega))
    have make := is.make (ws := [(0, wordBytes (slot.eval M e)), (0x80, wordBytes (natWord text.size)),
      (0x40, wordBytes (natWord (0xa0 + room text.size))), (0x20, wordBytes (natWord 0x37))])
      (.cons rfl (chunk_word rfl) <| .cons rfl (chunk_word hn) <| .cons rfl (chunk_word free) <| .cons rfl (chunk_word rfl) .nil)
    show Inv M state substate whole w id text 0x1296 (List.map _ _) memory' g _
    have first : (W.hash1 slot).eval M e = chunkSlot (World.labelSlot id) 0 := by
      show keccak (wordBytes (slot.eval M e)) = keccak (wordBytes (World.labelSlot id)) + natWord 0
      rw [at_slot]
      exact (BitVec.add_zero _).symm
    have last : (plus 0xa0 m).eval M e = natWord (0xa0 + text.size) := eval_add eval_lit hm
    rw [vals_cons (eval_lit : _ = natWord (0xa0 + 32 * 0)) <| vals_cons first <| vals_cons last <| vals_cons hn <|
      vals_cons at_slot <| vals_cons eval_lit <| vals_cons eval_lit <| vals_cons rfl <| vals_cons eval_lit <|
      vals_cons rfl vals_nil]
    exact .word long (by omega) (make.holding (.skip (by apart) <| .skip (by apart) <| .hit (make.fits (by inside))))
      (make.holding (.skip (by apart) <| .hit (make.fits (by inside)))) holding_first rfl rfl left
  · intro g _ memory' is _
    have short : text.size < 32 := by
      refine Nat.lt_of_not_le fun h => (W.true_iff _).mp ?_ short
      show (BitVec.ofNat 256 0x1f).toNat < (m.eval M e).toNat
      rw [hm, word_toNat (by omega), ofNat_toNat (by decide)]
      exact h
    have free : (plus 0xa0 (up n)).eval M e = natWord (0xa0 + room text.size) := eval_add eval_lit (eval_room hn (by omega))
    have make := is.make (ws := [(0xa0, wordBytes ((upper (.var 2)).eval M e)), (0x80, wordBytes (natWord text.size)),
      (0x40, wordBytes (natWord (0xa0 + room text.size))), (0x20, wordBytes (natWord 0x37)),
      (0, wordBytes ((low' (cd 4) 0xff).eval M e))])
      (.cons rfl (chunk_word rfl) <| .cons rfl (chunk_word hn) <| .cons rfl (chunk_word free) <| .cons rfl (chunk_word rfl) <|
        .cons rfl (chunk_word rfl) .nil)
    show Inv M state substate whole w id text 0x53c (List.map _ _) memory' g _
    rw [vals_cons eval_lit <| vals_cons rfl vals_nil]
    exact .done (make.holding (.skip (by apart) <| .skip (by apart) <| .hit (make.fits (by inside))))
      (make.holding (.skip (by apart) <| .hit (make.fits (by inside))))
      (holding_short (word 2 h2) short (make.holding (.hit (make.fits (by inside))))) rfl rfl left
  · intro g _ memory' is _
    obtain ⟨free, length⟩ := before_ hn is
    have zero : text.size = 0 := by
      have := congrArg BitVec.toNat (hm.symm.trans none)
      rwa [word_toNat (by omega)] at this
    show Inv M state substate whole w id text 0x53c (List.map _ _) memory' g _
    rw [vals_cons eval_lit <| vals_cons rfl vals_nil]
    exact .done free length (ByteArray.size_eq_zero_iff.mp zero ▸ .empty) rfl rfl left

theorem keep {id : BitVec 8} (holds : w.HoldsString (World.labelSlot id) text) (few : text.size < 2 ^ 32) {pc : Nat}
    {stack : List U256} {g : Nat} (size : memory.size < 2 ^ 138)
    (inv : Inv M state substate whole w id text pc stack memory g c) :
    Head.Goes anySize M (doing static M state substate whole) substate.logs places STEPS
      (Inv M state substate whole w id text) pc stack memory g c := by
  cases inv with
  | word long more free length kept world logs left =>
    exact word_turn holds few long more free length kept size world logs left
  | done free length kept world logs left => exact done_turn few free length kept world logs left

end Label

open Label in
/-- `getEModeCategoryLabel` returns the label of the category. -/
theorem label_follows {id : BitVec 8} {M : Msg} {state entry : TransactionState} {substate entrySubstate : Substate}
    {ended : Frame} (call : CallOf CODE M) (entered : Entered Spec.F M state substate entry entrySubstate)
    (wf : WellFormed ⟨.view (.getEModeCategoryLabel id), text⟩ M (.of entry M.currentTarget))
    (completed : Completed M state substate ended) :
    ∃ calls, Runs M state substate entry calls ended ∧
      Follows M state substate ended
        (poolScript ⟨.view (.getEModeCategoryLabel id), text⟩ M (.of entry M.currentTarget)) calls := by
  obtain ⟨rfl, rfl⟩ := entry_eq entered wf.value
  have A : Args M.calldata 0x2083e183 [numWord id] := wf.decodes
  obtain ⟨holds, few⟩ : (World.of entry M.currentTarget).HoldsString (World.labelSlot id) text ∧ text.size < 2 ^ 32 := wf.assumes
  obtain ⟨calls, stopped, runs, sent, ends, why⟩ := outcome_of_good call entered completed
    (Q := doing True M entry entrySubstate (poolScript ⟨.view (.getEModeCategoryLabel id), text⟩ M (.of entry M.currentTarget)))
    fun calls last path => Head.good (n := STEPS) (k := STEPS) (stops := fun s => places.any fun pc => Nat.beq pc s.pc)
      (fits_of call) (holds_of call) (by decide) (by decide +kernel) dests
      (I := Inv M entry entrySubstate (poolScript ⟨.view (.getEModeCategoryLabel id), text⟩ M (.of entry M.currentTarget))
        (.of entry M.currentTarget) id text)
      (fun pc _ stack memory g c _ size inv => keep holds few size inv)
      (fun e _ => known_hold (by decide) call wf.value (has_of_args A)) doing_start (fun e hold => by
        rw [start_is]
        exact starts A holds few (small_of call hold (by decide) (by decide)) .all) path (by real_calls)
  exact ⟨calls, runs, follows_of_good sent ends why⟩

end AaveV3EthereumVerify.Proofs.Pool
