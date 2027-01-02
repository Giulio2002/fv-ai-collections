import AaveV3EthereumVerify.Proofs.Pool.Labels

/-!
# F-28: `getEModeCategoryData` (`AaveV3EthereumVerify.Proofs.Pool.CategoryData`)

The same as `getEModeCategoryLabel`, with four more members in front of the label: the loan-to-value ratio, the liquidation
threshold, the liquidation bonus, and a zero in the place of the old price source.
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

namespace Category

open Label (category slot at_ before up tail word_written word_of next_chunk more_iff)

def places : List Nat := [0x2333, 0x76f]

/-- The three members of the struct that are not zero, from the first word of the category. -/
abbrev ltv (a : W) : W := low' a 0xffff
abbrev threshold (a : W) : W := low 0xffff (.bin .div a (.lit 0x10000))
abbrev bonus (a : W) : W := low 0xffff (.bin .div a (.lit 0x100000000))

/-- The struct that the code clears first. -/
abbrev zeros : Mem :=
  [(.lit 0x100, .word (.lit 0x60)), (.lit 0xe0, .word (.lit 0)), (.lit 0xc0, .word (.lit 0)), (.lit 0xa0, .word (.lit 0)),
    (.lit 0x80, .word (.lit 0))]

/-- The members. -/
abbrev members : Mem :=
  [(.lit 0x180, .word (.lit 0)), (.lit 0x160, .word (bonus (.var 0))), (.lit 0x140, .word (threshold (.var 0))),
    (.lit 0x120, .word (ltv (.var 0))), (.lit 0x20, .word (.lit 0x37))]

/-- The writes before the copy of a label without a loop. -/
abbrev startWrites (n : W) : Mem :=
  (.lit 0x1c0, .word n) :: (.lit 0x40, .word (plus 0x1e0 (up n))) :: (members ++ (.lit 0, .word (low' (cd 4) 0xff)) :: zeros)

/-- The writes before the loop. -/
abbrev loopWrites (n : W) : Mem :=
  (.lit 0, .word slot) :: (.lit 0x1c0, .word n) :: (.lit 0x40, .word (plus 0x1e0 (up n))) :: (members ++ zeros)

def start : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) 0xff) <|
  .read (.sload category) 0 <|
  .read (.sload slot) 1 <|
  lengthOf (.var 1) fun n =>
  .read (.sload slot) 2 <|
  lengthOf (.var 2) fun m =>
  .branch m (
    .branch (.bin .lt (.lit 0x1f) m)
      (at_ 0x2333 [.lit 0x1e0, .hash1 slot, plus 0x1e0 m, n, slot, .lit 0x1c0, .lit 0x1a0, .lit 0x120, category, .lit 0x80,
        cd 4, .lit 0x76f, sel] (loopWrites n)) <|
    .read (.sload slot) 3 <|
    at_ 0x76f [.lit 0x120, sel] ((.lit 0x1a0, .word (.lit 0x1c0)) :: (.lit 0x1e0, .word (upper (.var 3))) :: startWrites n)) <|
  at_ 0x76f [.lit 0x120, sel] ((.lit 0x1a0, .word (.lit 0x1c0)) :: startWrites n)

/-- Variable 0 is the number of words that are copied, 1 the slot of the next word, 2 the size of the label, 3 the slot of
the label, 4 the argument, 5 the selector, and 6 the slot of the category. -/
def wordHead : Head where
  pc := 0x2333
  stack := [plus 0x1e0 (.bin .mul (.lit 0x20) (.var 0)), .var 1, plus 0x1e0 (.var 2), .var 2, .var 3, .lit 0x1c0, .lit 0x1a0,
    .lit 0x120, .var 6, .lit 0x80, .var 4, .lit 0x76f, .var 5]
  facts := [notAbove (2 ^ 40) (.var 0), notAbove (2 ^ 40) (.var 2)]
  nw := 7

abbrev wordWrites : Mem := [(plus 0x1e0 (.bin .mul (.lit 0x20) (.var 0)), .word (.var 8)), before]

def wordTurn : Tree :=
  .read (.sload (.var 1)) 8 <|
  .branch (.bin .gt (plus 0x1e0 (.var 2)) (plus 0x200 (.bin .mul (.lit 0x20) (.var 0))))
    (at_ 0x2333 [plus 0x200 (.bin .mul (.lit 0x20) (.var 0)), plus 1 (.var 1), plus 0x1e0 (.var 2), .var 2, .var 3, .lit 0x1c0,
      .lit 0x1a0, .lit 0x120, .var 6, .lit 0x80, .var 4, .lit 0x76f, .var 5] wordWrites) <|
  at_ 0x76f [.lit 0x120, .var 5] ((.lit 0x1a0, .word (.lit 0x1c0)) :: wordWrites)

/-- The struct is in memory. Return data number 2 is the label, variable 0 the selector, 1 the number of bytes from the end
of the label to the free pointer, and 2 to 4 the members. -/
def doneHead : Head where
  pc := 0x76f
  stack := [.lit 0x120, .var 0]
  facts := [notAbove (2 ^ 40) (.rsize 2), notAbove (2 ^ 40) (.var 1)]
  cells := [(.lit 0x40, .word (plus 0x1e0 (.bin .add (.rsize 2) (.var 1)))), (.lit 0x120, .word (.var 2)),
    (.lit 0x140, .word (.var 3)), (.lit 0x160, .word (.var 4)), (.lit 0x180, .word (.lit 0)), (.lit 0x1a0, .word (.lit 0x1c0)),
    (.lit 0x1c0, .word (.rsize 2)), (.lit 0x1e0, .data (.ret 2) (.lit 0) (.rsize 2))]
  nw := 5
  nb := 3

def doneTurn : Tree :=
  .stop (.word (.lit 0x20) :: .word (low' (.var 2) 0xffff) :: .word (low' (.var 3) 0xffff) :: .word (low' (.var 4) 0xffff) ::
    .word (.lit 0) :: .word (.lit 0xa0) :: .word (.rsize 2) :: tail)

theorem dests : Head.dests anySize places = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem start_is : (explore anySize (fun s => places.any fun pc => Nat.beq pc s.pc) STEPS { facts := known 0x6c6f6ae1 }).bind
    (Head.arrive places none) = start := Tree.eq_of_same (by decide +kernel)

set_option maxRecDepth 100000 in
theorem wordTurn_is : wordHead.tree anySize places STEPS = wordTurn := Tree.eq_of_same (by decide +kernel)

set_option maxRecDepth 100000 in
theorem doneTurn_is : doneHead.tree anySize places STEPS = doneTurn := Tree.eq_of_same (by decide +kernel)

/-! ### The invariant -/

/-- The first four members of the struct in memory. -/
structure Members (memory : ByteArray) (w : World) (id : BitVec 8) : Prop where
  ltv : Holding memory 0x120 (wordBytes (w.ltv id))
  threshold : Holding memory 0x140 (wordBytes (w.liquidationThreshold id))
  bonus : Holding memory 0x160 (wordBytes (w.liquidationBonus id))
  source : Holding memory 0x180 (wordBytes (natWord 0))

/-- They stay when nothing is written there. -/
theorem Members.stay {id : BitVec 8} (h : Members memory w id)
    (stay : ∀ q bs, q + bs.size ≤ 0x1a0 → Holding memory q bs → Holding memory' q bs) : Members memory' w id :=
  ⟨stay _ _ (by rw [size_wordBytes]; decide) h.ltv, stay _ _ (by rw [size_wordBytes]; decide) h.threshold,
    stay _ _ (by rw [size_wordBytes]; decide) h.bonus, stay _ _ (by rw [size_wordBytes]) h.source⟩

/-- What is left to do: to return the struct. -/
abbrev answers (w : World) (id : BitVec 8) (text : ByteArray) : Script :=
  .finish w #[] (encodeArgs [.struct [.word (w.ltv id), .word (w.liquidationThreshold id), .word (w.liquidationBonus id),
    .word 0, .bytes text]])

/-- What holds at the two places. -/
inductive Inv (M : Msg) (state : TransactionState) (substate : Substate) (whole : Script) (w : World) (id : BitVec 8)
    (text : ByteArray) : Nat → List U256 → ByteArray → Nat → Cfg → Prop
  /-- `i` words are copied. -/
  | word {i g : Nat} {memory : ByteArray} {c : Cfg} {arg name key : U256} (long : 32 ≤ text.size) (more : 32 * i < text.size)
      (free : Holding memory 0x40 (wordBytes (natWord (0x1e0 + room text.size)))) (members : Members memory w id)
      (length : Holding memory 0x1c0 (wordBytes (natWord text.size)))
      (kept : Holding memory 0x1e0 (firstWords text i))
      (world : c.w = w) (logs : c.logs = #[]) (left : Left M state substate whole c.done (answers w id text)) :
      Inv M state substate whole w id text 0x2333 [natWord (0x1e0 + 32 * i), chunkSlot (World.labelSlot id) i,
        natWord (0x1e0 + text.size), natWord text.size, World.labelSlot id, natWord 0x1c0, natWord 0x1a0, natWord 0x120, key,
        natWord 0x80, arg, natWord 0x76f, name] memory g c
  /-- The struct is in memory. -/
  | done {g : Nat} {memory : ByteArray} {c : Cfg} {name : U256}
      (free : Holding memory 0x40 (wordBytes (natWord (0x1e0 + room text.size)))) (members : Members memory w id)
      (pointer : Holding memory 0x1a0 (wordBytes (natWord 0x1c0)))
      (length : Holding memory 0x1c0 (wordBytes (natWord text.size)))
      (kept : Holding memory 0x1e0 text)
      (world : c.w = w) (logs : c.logs = #[]) (left : Left M state substate whole c.done (answers w id text)) :
      Inv M state substate whole w id text 0x76f [natWord 0x120, name] memory g c

theorem word_turn {id : BitVec 8} {i g : Nat} {arg name key : U256} (holds : w.HoldsString (World.labelSlot id) text)
    (few : text.size < 2 ^ 32) (long : 32 ≤ text.size) (more : 32 * i < text.size)
    (free : Holding memory 0x40 (wordBytes (natWord (0x1e0 + room text.size)))) (members : Members memory w id)
    (length : Holding memory 0x1c0 (wordBytes (natWord text.size))) (kept : Holding memory 0x1e0 (firstWords text i))
    (size : memory.size < 2 ^ 138) (world : c.w = w) (logs : c.logs = #[])
    (left : Left M state substate whole c.done (answers w id text)) :
    Head.Goes anySize M (doing static M state substate whole) substate.logs places STEPS
      (Inv M state substate whole w id text) 0x2333 [natWord (0x1e0 + 32 * i), chunkSlot (World.labelSlot id) i,
        natWord (0x1e0 + text.size), natWord text.size, World.labelSlot id, natWord 0x1c0, natWord 0x1a0, natWord 0x120, key,
        natWord 0x80, arg, natWord 0x76f, name] memory g c := by
  refine ⟨wordHead, (fun
      | 0 => natWord i | 1 => chunkSlot (World.labelSlot id) i | 2 => natWord text.size | 3 => World.labelSlot id | 4 => arg
      | 5 => name | 6 => key | _ => 0),
    fun _ => .empty, ⟨rfl, by decide⟩, fun _ => Nat.zero_le _, fun e hold hw hb _ => ?_⟩
  have w0 : (W.var 0).eval M e = natWord i := hw 0 (by decide)
  have w2 : (W.var 2).eval M e = natWord text.size := hw 2 (by decide)
  have here : (plus 0x1e0 (.bin .mul (.lit 0x20) (.var 0))).eval M e = natWord (0x1e0 + 32 * i) := by number
  have next : (plus 0x200 (.bin .mul (.lit 0x20) (.var 0))).eval M e = natWord (0x1e0 + 32 * (i + 1)) := by number
  have last : (plus 0x1e0 (.var 2)).eval M e = natWord (0x1e0 + text.size) := by number
  have w1 : (W.var 1).eval M e = chunkSlot (World.labelSlot id) i := hw 1 (by decide)
  have w3 : (W.var 3).eval M e = World.labelSlot id := hw 3 (by decide)
  have w4 : (W.var 4).eval M e = arg := hw 4 (by decide)
  have w5 : (W.var 5).eval M e = name := hw 5 (by decide)
  have w6 : (W.var 6).eval M e = key := hw 6 (by decide)
  refine ⟨⟨?_, ?_, cells_nil⟩, ?_⟩
  · exact (vals_cons here <| vals_cons w1 <| vals_cons last <| vals_cons w2 <| vals_cons w3 <| vals_cons eval_lit <|
      vals_cons eval_lit <| vals_cons eval_lit <| vals_cons w6 <| vals_cons eval_lit <| vals_cons w4 <| vals_cons eval_lit <|
      vals_cons w5 vals_nil).symm
  · exact holds_notAbove w0 (by omega) (by decide) <| holds_notAbove w2 (by omega) (by decide) holds_nil
  rw [wordTurn_is]
  have word : e.w 8 = (Read.sload (.var 1)).value M e c.w → (W.var 8).eval M e = loadWord text (32 * i) 32 := fun h => by
    rw [← word_of holds long more, ← world, ← w1]
    exact h
  have more_ := more_iff last next (by omega) (by omega)
  have at_ : ((plus 0x1e0 (.bin .mul (.lit 0x20) (.var 0))).eval M e).toNat = 0x1e0 + 32 * i := by
    rw [here]; exact word_toNat (by omega)
  refine (Does.read fun h => .branch (fun yes left => ?_) fun no left => ?_) left
  · intro g' _ memory' is _
    obtain ⟨now, old⟩ := word_written at_ (word h) hb size kept is
    show Inv M state substate whole w id text 0x2333 (List.map _ _) memory' g' c
    rw [vals_cons next <| vals_cons (next_chunk w1) <| vals_cons last <| vals_cons w2 <| vals_cons w3 <| vals_cons eval_lit <|
      vals_cons eval_lit <| vals_cons eval_lit <| vals_cons w6 <| vals_cons eval_lit <| vals_cons w4 <| vals_cons eval_lit <|
      vals_cons w5 vals_nil]
    exact .word long (by have := more_.mp yes; omega) (old _ _ (by rw [size_wordBytes]; decide) free)
      (members.stay fun q bs le => old q bs (by omega)) (old _ _ (by rw [size_wordBytes]) length) now world logs left
  · intro g' _ memory' is _
    have all : text.size ≤ 32 * (i + 1) := by
      have : ¬0x1e0 + 32 * (i + 1) < 0x1e0 + text.size := fun h => more_.mpr h no
      omega
    have make := is.make (ws := [(0x1a0, wordBytes (natWord 0x1c0)), (0x1e0 + 32 * i, wordBytes (loadWord text (32 * i) 32)),
      (0, memory)]) (.cons rfl (chunk_word rfl) <| .cons at_ (chunk_word (word h)) <| .cons rfl (before_bytes hb size) .nil)
    have grown : memory.size ≤ memory'.size := Make_grown make (by inside)
    have old : ∀ q bs, q + bs.size ≤ 0x1a0 ∨ 0x1c0 ≤ q ∧ q + bs.size ≤ 0x1e0 + 32 * i → Holding memory q bs →
        Holding memory' q bs := fun q bs le holds =>
      make.holding (.skip (by apart) (.skip (by omega) (.old .base grown holds)))
    show Inv M state substate whole w id text 0x76f (List.map _ _) memory' g' c
    rw [vals_cons eval_lit <| vals_cons w5 vals_nil]
    refine .done (old _ _ (.inl (by rw [size_wordBytes]; decide)) free) (members.stay fun q bs le => old q bs (.inl le))
      (make.holding (.hit (make.fits (by inside)))) (old _ _ (.inr (by rw [size_wordBytes]; omega)) length)
      (holding_text (i := i + 1) ?_ all) world logs left
    rw [firstWords_next]
    refine .append (old _ _ (.inr (by rw [size_bufferBytes]; omega)) kept) (make.holding ?_)
    rw [size_bufferBytes]
    exact .skip (by apart) (.hit (make.fits (by inside)))

/-- A member, with a mask that changes nothing. -/
theorem val_member {a : W} {x : U256} {b n m : Nat} (h : a.eval M e = field x b n) (hm : m = 2 ^ (8 * n) - 1 := by rfl) :
    (low' a m).eval M e = field x b n := by
  show a.eval M e &&& BitVec.ofNat 256 m = _
  rw [h, hm]
  show (x >>> (8 * b) &&& BitVec.ofNat 256 _) &&& BitVec.ofNat 256 _ = _
  rw [BitVec.and_assoc, BitVec.and_self]
  rfl

/-- The output of the view. -/
theorem output_eq (a b c d : U256) (text : ByteArray) :
    encodeArgs [.struct [.word a, .word b, .word c, .word d, .bytes text]] =
      wordBytes (natWord 0x20) ++ (wordBytes a ++ (wordBytes b ++ (wordBytes c ++ (wordBytes d ++ (wordBytes (natWord 0xa0) ++
        (wordBytes (natWord text.size) ++ padded text)))))) := by
  simp only [encodeArgs, Abi.encode, Abi.heads, Abi.tails, List.length_cons, List.length_nil, ByteArray.append_empty,
    ByteArray.append_assoc]

theorem done_turn {id : BitVec 8} {g : Nat} {name : U256} (few : text.size < 2 ^ 32)
    (free : Holding memory 0x40 (wordBytes (natWord (0x1e0 + room text.size)))) (members : Members memory w id)
    (pointer : Holding memory 0x1a0 (wordBytes (natWord 0x1c0)))
    (length : Holding memory 0x1c0 (wordBytes (natWord text.size))) (kept : Holding memory 0x1e0 text)
    (world : c.w = w) (logs : c.logs = #[]) (left : Left M state substate whole c.done (answers w id text)) :
    Head.Goes anySize M (doing static M state substate whole) substate.logs places STEPS
      (Inv M state substate whole w id text) 0x76f [natWord 0x120, name] memory g c := by
  refine ⟨doneHead, (fun
      | 0 => name | 1 => natWord (room text.size - text.size) | 2 => w.ltv id | 3 => w.liquidationThreshold id
      | 4 => w.liquidationBonus id | _ => 0),
    (fun | 2 => text | _ => .empty), ⟨rfl, by decide⟩, fun k => ?_, fun e hold hw hb hr => ?_⟩
  · match k with
    | 2 => show text.size ≤ 2 ^ 138; omega
    | 0 | 1 | _ + 3 => exact Nat.zero_le _
  have w1 : (W.var 1).eval M e = natWord (room text.size - text.size) := hw 1 (by decide)
  have b2 : e.b 2 = text := hr 2 (by decide) (by decide)
  have size_ : (W.rsize 2).eval M e = natWord text.size := by rw [eval_rsize, b2]
  have range := room_range text.size
  have free_ : (plus 0x1e0 (.bin .add (.rsize 2) (.var 1))).eval M e = natWord (0x1e0 + room text.size) := by number
  have w0 : (W.var 0).eval M e = name := hw 0 (by decide)
  have w2 : (W.var 2).eval M e = w.ltv id := hw 2 (by decide)
  have w3 : (W.var 3).eval M e = w.liquidationThreshold id := hw 3 (by decide)
  have w4 : (W.var 4).eval M e = w.liquidationBonus id := hw 4 (by decide)
  refine ⟨⟨(vals_cons eval_lit <| vals_cons w0 vals_nil).symm, ?_, ?_⟩, ?_⟩
  · exact holds_notAbove size_ (by omega) (by decide) <| holds_notAbove w1 (by omega) (by decide) holds_nil
  · exact cells_cons free rfl (chunk_word free_) <| cells_cons members.ltv rfl (chunk_word w2) <|
      cells_cons members.threshold rfl (chunk_word w3) <| cells_cons members.bonus rfl (chunk_word w4) <|
      cells_cons members.source rfl (chunk_word rfl) <| cells_cons pointer rfl (chunk_word rfl) <|
      cells_cons length rfl (chunk_word size_) <| cells_cons kept rfl (chunk_reply (by rw [b2]; omega) b2) cells_nil
  rw [doneTurn_is]
  refine Does.finish world logs ?_ left
  have m2 : (low' (.var 2) 0xffff).eval M e = w.ltv id := val_member (n := 2) w2
  have m3 : (low' (.var 3) 0xffff).eval M e = w.liquidationThreshold id := val_member (n := 2) w3
  have m4 : (low' (.var 4) 0xffff).eval M e = w.liquidationBonus id := val_member (n := 2) w4
  rw [output_eq, ← text_tail (M := M) b2 (by omega), ← size_, ← m2, ← m3, ← m4]
  rfl

theorem starts {id : BitVec 8} (A : Args M.calldata 0x6c6f6ae1 [numWord id])
    (holds : w.HoldsString (World.labelSlot id) text) (few : text.size < 2 ^ 32) (small : Small M e) {bound : Nat → Prop}
    (left : Left M state substate whole [] (answers w id text)) :
    start.holds (Head.Back M e bound (Inv M state substate whole w id text)) (doing static M state substate whole) M
      substate.logs e ⟨w, #[], []⟩ := by
  have a0 : (cd 4).eval M e = numWord id := args_word A 0 rfl
  have f0 : (fits (cd 4) 0xff).eval M e ≠ 0 := fits_num a0
  have at_slot : slot.eval M e = World.labelSlot id :=
    slot_number_plus (holds_cons f0 holds_nil) (b := cd 4) (n := 1) (p := 0x37) (by decide +kernel) a0
  have at_category : category.eval M e = categorySlot id :=
    slot_number (holds_cons f0 holds_nil) (b := cd 4) (p := 0x37) (by decide +kernel) a0
  have word : ∀ k, e.w k = (Read.sload slot).value M e w → (W.var k).eval M e = stringWord text := fun k h => by
    rw [← holds.head, ← at_slot]
    exact h
  refine (Does.no (args_long A small rfl) <| .yes f0 <| .read fun h => .read fun h0 => does_length (word 1 h0) (by omega) fun n hn =>
    .read fun h1 => does_length (word 2 h1) (by omega) fun m hm => .branch (fun some => .branch (fun long left => ?_) fun short =>
      .read fun h2 left => ?_) fun none left => ?_) left
  all_goals
    have h : (W.var 0).eval M e = w.storage (categorySlot id) := h.trans (congrArg w.storage at_category)
    have v1 : (ltv (.var 0)).eval M e = w.ltv id := val_low (n := 2) h
    have v2 : (threshold (.var 0)).eval M e = w.liquidationThreshold id := val_field' (b := 2) (n := 2) h
    have v3 : (bonus (.var 0)).eval M e = w.liquidationBonus id := val_field' (b := 4) (n := 2) h
    have free : (plus 0x1e0 (up n)).eval M e = natWord (0x1e0 + room text.size) := eval_add eval_lit (eval_room hn (by omega))
    intro g _ memory' is _
  · have long : 32 ≤ text.size := by
      have : (W.bin .lt (.lit 0x1f) m).True M e := (W.true_iff _).mpr long
      have : (BitVec.ofNat 256 0x1f).toNat < (m.eval M e).toNat := this
      rw [hm, word_toNat (by omega), ofNat_toNat (by decide)] at this
      exact this
    have make := is.make (ws := [(0, wordBytes (slot.eval M e)), (0x1c0, wordBytes (natWord text.size)),
      (0x40, wordBytes (natWord (0x1e0 + room text.size))), (0x180, wordBytes (natWord 0)), (0x160, wordBytes (w.liquidationBonus id)),
      (0x140, wordBytes (w.liquidationThreshold id)), (0x120, wordBytes (w.ltv id)), (0x20, wordBytes (natWord 0x37)),
      (0x100, wordBytes (natWord 0x60)), (0xe0, wordBytes (natWord 0)), (0xc0, wordBytes (natWord 0)),
      (0xa0, wordBytes (natWord 0)), (0x80, wordBytes (natWord 0))])
      (.cons rfl (chunk_word rfl) <| .cons rfl (chunk_word hn) <| .cons rfl (chunk_word free) <| .cons rfl (chunk_word rfl) <|
        .cons rfl (chunk_word v3) <| .cons rfl (chunk_word v2) <| .cons rfl (chunk_word v1) <| .cons rfl (chunk_word rfl) <|
        .cons rfl (chunk_word rfl) <| .cons rfl (chunk_word rfl) <| .cons rfl (chunk_word rfl) <| .cons rfl (chunk_word rfl) <|
        .cons rfl (chunk_word rfl) .nil)
    show Inv M state substate whole w id text 0x2333 (List.map _ _) memory' g _
    have first : (W.hash1 slot).eval M e = chunkSlot (World.labelSlot id) 0 := by
      show keccak (wordBytes (slot.eval M e)) = keccak (wordBytes (World.labelSlot id)) + natWord 0
      rw [at_slot]
      exact (BitVec.add_zero _).symm
    have last : (plus 0x1e0 m).eval M e = natWord (0x1e0 + text.size) := eval_add eval_lit hm
    rw [vals_cons (eval_lit : _ = natWord (0x1e0 + 32 * 0)) <| vals_cons first <| vals_cons last <| vals_cons hn <|
      vals_cons at_slot <| vals_cons eval_lit <| vals_cons eval_lit <| vals_cons eval_lit <| vals_cons rfl <|
      vals_cons eval_lit <| vals_cons rfl <| vals_cons eval_lit <| vals_cons rfl vals_nil]
    exact .word long (by omega) (make.holding (by lies make)) ⟨make.holding (by lies make), make.holding (by lies make),
      make.holding (by lies make), make.holding (by lies make)⟩ (make.holding (by lies make)) holding_first rfl rfl left
  · have short : text.size < 32 := by
      refine Nat.lt_of_not_le fun h => (W.true_iff _).mp ?_ short
      show (BitVec.ofNat 256 0x1f).toNat < (m.eval M e).toNat
      rw [hm, word_toNat (by omega), ofNat_toNat (by decide)]
      exact h
    have make := is.make (ws := [(0x1a0, wordBytes (natWord 0x1c0)), (0x1e0, wordBytes ((upper (.var 3)).eval M e)),
      (0x1c0, wordBytes (natWord text.size)),
      (0x40, wordBytes (natWord (0x1e0 + room text.size))), (0x180, wordBytes (natWord 0)), (0x160, wordBytes (w.liquidationBonus id)),
      (0x140, wordBytes (w.liquidationThreshold id)), (0x120, wordBytes (w.ltv id)), (0x20, wordBytes (natWord 0x37)),
      (0, wordBytes ((low' (cd 4) 0xff).eval M e)),
      (0x100, wordBytes (natWord 0x60)), (0xe0, wordBytes (natWord 0)), (0xc0, wordBytes (natWord 0)),
      (0xa0, wordBytes (natWord 0)), (0x80, wordBytes (natWord 0))])
      (.cons rfl (chunk_word rfl) <| .cons rfl (chunk_word rfl) <| .cons rfl (chunk_word hn) <| .cons rfl (chunk_word free) <|
        .cons rfl (chunk_word rfl) <|
        .cons rfl (chunk_word v3) <| .cons rfl (chunk_word v2) <| .cons rfl (chunk_word v1) <| .cons rfl (chunk_word rfl) <|
        .cons rfl (chunk_word rfl) <|
        .cons rfl (chunk_word rfl) <| .cons rfl (chunk_word rfl) <| .cons rfl (chunk_word rfl) <| .cons rfl (chunk_word rfl) <|
        .cons rfl (chunk_word rfl) .nil)
    show Inv M state substate whole w id text 0x76f (List.map _ _) memory' g _
    rw [vals_cons eval_lit <| vals_cons rfl vals_nil]
    exact .done (make.holding (by lies make)) ⟨make.holding (by lies make), make.holding (by lies make),
      make.holding (by lies make), make.holding (by lies make)⟩ (make.holding (by lies make)) (make.holding (by lies make))
      (holding_short (word 3 h2) short (make.holding (by lies make))) rfl rfl left
  · have zero : text.size = 0 := by
      have := congrArg BitVec.toNat (hm.symm.trans none)
      rwa [word_toNat (by omega)] at this
    have make := is.make (ws := [(0x1a0, wordBytes (natWord 0x1c0)), (0x1c0, wordBytes (natWord text.size)),
      (0x40, wordBytes (natWord (0x1e0 + room text.size))), (0x180, wordBytes (natWord 0)), (0x160, wordBytes (w.liquidationBonus id)),
      (0x140, wordBytes (w.liquidationThreshold id)), (0x120, wordBytes (w.ltv id)), (0x20, wordBytes (natWord 0x37)),
      (0, wordBytes ((low' (cd 4) 0xff).eval M e)),
      (0x100, wordBytes (natWord 0x60)), (0xe0, wordBytes (natWord 0)), (0xc0, wordBytes (natWord 0)),
      (0xa0, wordBytes (natWord 0)), (0x80, wordBytes (natWord 0))])
      (.cons rfl (chunk_word rfl) <| .cons rfl (chunk_word hn) <| .cons rfl (chunk_word free) <|
        .cons rfl (chunk_word rfl) <|
        .cons rfl (chunk_word v3) <| .cons rfl (chunk_word v2) <| .cons rfl (chunk_word v1) <| .cons rfl (chunk_word rfl) <|
        .cons rfl (chunk_word rfl) <|
        .cons rfl (chunk_word rfl) <| .cons rfl (chunk_word rfl) <| .cons rfl (chunk_word rfl) <| .cons rfl (chunk_word rfl) <|
        .cons rfl (chunk_word rfl) .nil)
    show Inv M state substate whole w id text 0x76f (List.map _ _) memory' g _
    rw [vals_cons eval_lit <| vals_cons rfl vals_nil]
    exact .done (make.holding (by lies make)) ⟨make.holding (by lies make), make.holding (by lies make),
      make.holding (by lies make), make.holding (by lies make)⟩ (make.holding (by lies make)) (make.holding (by lies make))
      (ByteArray.size_eq_zero_iff.mp zero ▸ .empty) rfl rfl left

theorem keep {id : BitVec 8} (holds : w.HoldsString (World.labelSlot id) text) (few : text.size < 2 ^ 32) {pc : Nat}
    {stack : List U256} {g : Nat} (size : memory.size < 2 ^ 138)
    (inv : Inv M state substate whole w id text pc stack memory g c) :
    Head.Goes anySize M (doing static M state substate whole) substate.logs places STEPS
      (Inv M state substate whole w id text) pc stack memory g c := by
  cases inv with
  | word long more free members length kept world logs left =>
    exact word_turn holds few long more free members length kept size world logs left
  | done free members pointer length kept world logs left =>
    exact done_turn few free members pointer length kept world logs left

end Category

open Category in
/-- `getEModeCategoryData` returns the members of the category, a zero, and the label. -/
theorem category_follows {id : BitVec 8} {M : Msg} {state entry : TransactionState} {substate entrySubstate : Substate}
    {ended : Frame} (call : CallOf CODE M) (entered : Entered Spec.F M state substate entry entrySubstate)
    (wf : WellFormed ⟨.view (.getEModeCategoryData id), text⟩ M (.of entry M.currentTarget))
    (completed : Completed M state substate ended) :
    ∃ calls, Runs M state substate entry calls ended ∧
      Follows M state substate ended
        (poolScript ⟨.view (.getEModeCategoryData id), text⟩ M (.of entry M.currentTarget)) calls := by
  obtain ⟨rfl, rfl⟩ := entry_eq entered wf.value
  have A : Args M.calldata 0x6c6f6ae1 [numWord id] := wf.decodes
  obtain ⟨holds, few⟩ : (World.of entry M.currentTarget).HoldsString (World.labelSlot id) text ∧ text.size < 2 ^ 32 := wf.assumes
  obtain ⟨calls, stopped, runs, sent, ends, why⟩ := outcome_of_good call entered completed
    (Q := doing True M entry entrySubstate (poolScript ⟨.view (.getEModeCategoryData id), text⟩ M (.of entry M.currentTarget)))
    fun calls last path => Head.good (n := STEPS) (k := STEPS) (stops := fun s => places.any fun pc => Nat.beq pc s.pc)
      (fits_of call) (holds_of call) (by decide) (by decide +kernel) dests
      (I := Inv M entry entrySubstate (poolScript ⟨.view (.getEModeCategoryData id), text⟩ M (.of entry M.currentTarget))
        (.of entry M.currentTarget) id text)
      (fun pc _ stack memory g c _ size inv => keep holds few size inv)
      (fun e _ => known_hold (by decide) call wf.value (has_of_args A)) doing_start (fun e hold => by
        rw [start_is]
        exact starts A holds few (small_of call hold (by decide) (by decide)) .all) path (by real_calls)
  exact ⟨calls, runs, follows_of_good sent ends why⟩

end AaveV3EthereumVerify.Proofs.Pool
