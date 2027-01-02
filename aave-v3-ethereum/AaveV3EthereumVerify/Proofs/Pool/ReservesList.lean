import AaveV3EthereumVerify.Proofs.Pool.Cells
import AaveV3EthereumVerify.Proofs.Pool.Mint
import AaveV3EthereumVerify.Proofs.Pool.ReserveData

/-!
# F-28: `getReservesList` (`AaveV3EthereumVerify.Proofs.Pool.ReservesList`)

The code makes room for `_reservesCount` addresses at `0xa0`. The first loop reads `_reservesList[i]` and writes each
address that is not zero behind the last one. Then the code overwrites the length at `0x80` with the number of addresses
that it found. The second loop copies them into the output.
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

namespace ReservesList

/-! ## The heads and the trees -/

/-- The places where the loops start: find and copy. -/
def places : List Nat := [0x3603, 0x4a04]

/-- The frame stops at `pc`, after these writes to memory. -/
abbrev at_ (pc : Nat) (stack : List W) (mem : Mem) : Tree := .cut { pc, stack, mem }

/-- The whole memory of the head. -/
abbrev before : W × Chunk := (.lit 0, .data (.ret 0) (.lit 0) (.rsize 0))

/-- `_reservesCount`. -/
abbrev count : W := low 0xffff (.bin .div (.var 0) (.lit 0x10000000000000000))

def start : Tree :=
  .read (.sload (.lit 0x3b)) 0 <|
  .branch count
    (at_ 0x3603 [.lit 0, .lit 0x80, .lit 0, count, .lit 0x60, .lit 0xb40, sel]
      [(.lit 0xa0, .data .calldata size (.bin .mul count (.lit 0x20))),
        (.lit 0x40, .word (plus 0xa0 (.bin .mul (.lit 0x20) count))), (.lit 0x80, .word count)]) <|
  at_ 0x3603 [.lit 0, .lit 0x80, .lit 0, count, .lit 0x60, .lit 0xb40, sel]
    [(.lit 0x40, .word (plus 0xa0 (.bin .mul (.lit 0x20) count))), (.lit 0x80, .word count)]

/-- Variable 0 is the number of addresses that are found, 1 the number of gaps, 2 the count, and 3 the selector. -/
def findHead : Head where
  pc := 0x3603
  stack := [.bin .add (.var 1) (.var 0), .lit 0x80, .var 1, .var 2, .lit 0x60, .lit 0xb40, .var 3]
  facts := [(.bin .lt (.bin .add (.var 1) (.var 0)) (.var 2), true), notAbove 0xffff (.var 0), notAbove 0xffff (.var 1),
    notAbove 0xffff (.var 2)]
  cells := [(.lit 0x80, .word (.var 2))]
  nw := 4

/-- The slot of the next address. -/
abbrev slot : W := .hash2 (.bin .add (.var 1) (.var 0)) (.lit 0x36)

/-- The writes of a turn that finds a gap. -/
abbrev gapWrites : Mem :=
  [(.lit 0x20, .word (.lit 0x36)), (.lit 0, .word (.bin .add (.var 1) (.var 0))), (.lit 0x80, .word (.var 2)), before]

/-- The writes of a turn that finds an address. -/
abbrev foundWrites : Mem :=
  (plus 0xa0 (.bin .mul (.lit 0x20) (.var 0)), .word (low B160 (low B160 (low B160 (.var 6))))) :: gapWrites

def findTurn : Tree :=
  .read (.sload slot) 5 <|
  .branch (low B160 (.var 5)) (
    .read (.sload slot) 6 <|
    .branch (.bin .lt (.var 0) (.var 2))
      (at_ 0x3603 [plus 1 (.bin .add (.var 1) (.var 0)), .lit 0x80, .var 1, .var 2, .lit 0x60, .lit 0xb40, .var 3] foundWrites) <|
    .revert [head 0x4e487b71, .word (.lit 0x32)]) <|
  at_ 0x3603 [plus 1 (.bin .add (.var 1) (.var 0)), .lit 0x80, plus 1 (.var 1), .var 2, .lit 0x60, .lit 0xb40, .var 3] gapWrites

/-- All entries are read. Variable 0 is the count, 1 the number of gaps, 2 the selector, and 3 the free pointer, where the
output starts. -/
def foundHead : Head where
  pc := 0x3603
  stack := [.var 0, .lit 0x80, .var 1, .var 0, .lit 0x60, .lit 0xb40, .var 2]
  facts := [notAbove 0xffff (.var 0), notAbove 0xffff (.var 1), notBelow 0xa0 (.var 3), notAbove (2 ^ 30) (.var 3)]
  cells := [(.lit 0x40, .word (.var 3))]
  nw := 4

def foundTurn : Tree :=
  at_ 0x4a04 [.lit 0, .bin .sub (.var 0) (.var 1), plus 0x40 (.var 3), .lit 0xa0, .lit 0, .var 3, .lit 0x80, .lit 0x420, .var 2]
    [(plus 0x20 (.var 3), .word (.bin .sub (.var 0) (.var 1))), (.var 3, .word (.lit 0x20)),
      (.lit 0x80, .word (.bin .sub (.var 0) (.var 1))), (.lit 0x40, .word (.var 3)), before]

/-- Variable 0 is the number of addresses that are copied, 1 the number of all, 2 the start of the output, 3 the selector,
and 4 the next address. -/
def copyHead : Head where
  pc := 0x4a04
  stack := [.var 0, .var 1, plus 0x40 (.bin .add (.var 2) (.bin .mul (.lit 0x20) (.var 0))),
    plus 0xa0 (.bin .mul (.lit 0x20) (.var 0)), .lit 0, .var 2, .lit 0x80, .lit 0x420, .var 3]
  facts := [(.bin .lt (.var 0) (.var 1), true), notAbove 0xffff (.var 0), notAbove 0xffff (.var 1), notAbove (2 ^ 30) (.var 2)]
  cells := [(plus 0xa0 (.bin .mul (.lit 0x20) (.var 0)), .word (.var 4))]
  nw := 5

abbrev copyWrites : Mem :=
  [(plus 0x40 (.bin .add (.var 2) (.bin .mul (.lit 0x20) (.var 0))), .word (low B160 (.var 4))),
    (plus 0xa0 (.bin .mul (.lit 0x20) (.var 0)), .word (.var 4)), before]

def copyTurn : Tree :=
  at_ 0x4a04 [plus 1 (.var 0), .var 1, plus 0x60 (.bin .add (.var 2) (.bin .mul (.lit 0x20) (.var 0))),
    plus 0xc0 (.bin .mul (.lit 0x20) (.var 0)), .lit 0, .var 2, .lit 0x80, .lit 0x420, .var 3] copyWrites

/-- The output is complete. It is return data number 2, and it starts at variable 1. Variable 0 is the number of the
addresses, 2 the selector, and 3 where the last address ends. -/
def copiedHead : Head where
  pc := 0x4a04
  stack := [.var 0, .var 0, .bin .add (.var 1) (.rsize 2), .var 3, .lit 0, .var 1, .lit 0x80, .lit 0x420, .var 2]
  facts := [notAbove (2 ^ 30) (.var 1), notBelow 0x60 (.var 1)]
  cells := [(.var 1, .data (.ret 2) (.lit 0) (.rsize 2)), (.lit 0x40, .word (.var 1))]
  nw := 4
  nb := 3

def copiedTurn : Tree := .stop [.src (.ret 2) (.lit 0) (.rsize 2)]

theorem dests : Head.dests anySize places = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem start_is : (explore anySize (fun s => places.any fun pc => Nat.beq pc s.pc) STEPS { facts := known 0xd1946dbc }).bind
    (Head.arrive places none) = start := Tree.eq_of_same (by decide +kernel)

set_option maxRecDepth 100000 in
theorem findTurn_is : findHead.tree anySize places STEPS = findTurn := Tree.eq_of_same (by decide +kernel)

set_option maxRecDepth 100000 in
theorem foundTurn_is : foundHead.tree anySize places STEPS = foundTurn := Tree.eq_of_same (by decide +kernel)

set_option maxRecDepth 100000 in
theorem copyTurn_is : copyHead.tree anySize places STEPS = copyTurn := Tree.eq_of_same (by decide +kernel)

set_option maxRecDepth 100000 in
theorem copiedTurn_is : copiedHead.tree anySize places STEPS = copiedTurn := Tree.eq_of_same (by decide +kernel)

/-! ## What the loops compute -/

variable {static : Prop} {M : Msg} {state : TransactionState} {substate : Substate} {whole : Script} {e : Env} {c : Cfg}
  {w : World} {memory memory' : ByteArray} {n : Nat}

/-- The addresses in the first `i` entries. -/
def found (w : World) (i : Nat) : List U256 := ((List.range i).map fun i => w.listed (natWord i)).filter (· ≠ 0)

theorem found_some {i : Nat} (h : w.listed (natWord i) ≠ 0) : found w (i + 1) = found w i ++ [w.listed (natWord i)] := by
  unfold found
  rw [List.range_succ, List.map_append, List.filter_append, List.map_singleton, List.filter_singleton,
    decide_eq_true h]
  rfl

theorem found_none {i : Nat} (h : w.listed (natWord i) = 0) : found w (i + 1) = found w i := by
  unfold found
  rw [List.range_succ, List.map_append, List.filter_append, List.map_singleton, List.filter_singleton,
    decide_eq_false (fun h' => h' h)]
  exact List.append_nil _

theorem length_found (w : World) (i : Nat) : (found w i).length ≤ i := by
  unfold found
  refine Nat.le_trans (List.length_filter_le ..) ?_
  rw [List.length_map, List.length_range]

theorem count_small (w : World) : w.reservesCount.toNat ≤ 0xffff := by
  show (w.storage COUNT_SLOT >>> (8 * 8) &&& BitVec.ofNat 256 (2 ^ (8 * 2) - 1)).toNat ≤ _
  rw [BitVec.toNat_and]
  exact Nat.and_le_right

/-- Each entry is an address. -/
theorem listed_small (w : World) (i : U256) : (w.listed i).toNat < 2 ^ 160 := by
  show (w.storage (reservesListSlot i) >>> (8 * 0) &&& BitVec.ofNat 256 (2 ^ (8 * 20) - 1)).toNat < _
  rw [BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by rw [BitVec.toNat_ofNat]; decide)

theorem found_small {i : Nat} : ∀ v ∈ found w i, v.toNat < 2 ^ 160 := by
  intro v hv
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter hv)
  exact listed_small ..

/-- The whole output. -/
theorem output_eq (values : List U256) : encodeArgs [.list (words values)] =
    wordBytes (natWord 0x20) ++ wordBytes (natWord values.length) ++ joined values := by
  have inner : Abi.heads (32 * (words values).length) (words values) ++ Abi.tails (words values) = joined values :=
    encodeArgs_words values
  show (wordBytes (natWord 0x20) ++ ByteArray.empty) ++ ((wordBytes (natWord (words values).length) ++
    (Abi.heads _ (words values) ++ Abi.tails (words values))) ++ ByteArray.empty) = _
  rw [inner, show (words values).length = values.length from List.length_map ..]
  simp only [ByteArray.append_empty, ByteArray.append_assoc]

/-! ## The invariant -/

/-- What is left to do: to return the list of all addresses. -/
abbrev answers (w : World) (n : Nat) : Script := .finish w #[] (encodeArgs [.list (words (found w n))])

/-- What holds at the start of each turn of the two loops, when `_reservesCount` is `n`. -/
inductive Inv (M : Msg) (state : TransactionState) (substate : Substate) (whole : Script) (w : World) (n : Nat) :
    Nat → List U256 → ByteArray → Nat → Cfg → Prop
  /-- `i` entries are read. -/
  | find {i g : Nat} {memory : ByteArray} {c : Cfg} {name : U256} (some : i ≤ n)
      (length : Holding memory 0x80 (wordBytes (natWord n)))
      (free : Holding memory 0x40 (wordBytes (natWord (0xa0 + 32 * n))))
      (kept : Holding memory 0xa0 (joined (found w i)))
      (world : c.w = w) (logs : c.logs = #[]) (left : Left M state substate whole c.done (answers w n)) :
      Inv M state substate whole w n 0x3603 [natWord i, natWord 0x80, natWord (i - (found w i).length), natWord n, natWord 0x60,
        natWord 0xb40, name] memory g c
  /-- `k` addresses are copied. -/
  | copy {k g : Nat} {memory : ByteArray} {c : Cfg} {name : U256} (some : k ≤ (found w n).length)
      (free : Holding memory 0x40 (wordBytes (natWord (0xa0 + 32 * n))))
      (kept : Holding memory 0xa0 (joined (found w n)))
      (copied : Holding memory (0xa0 + 32 * n) (wordBytes (natWord 0x20) ++ wordBytes (natWord (found w n).length) ++
        joined ((found w n).take k)))
      (world : c.w = w) (logs : c.logs = #[]) (left : Left M state substate whole c.done (answers w n)) :
      Inv M state substate whole w n 0x4a04 [natWord k, natWord (found w n).length, natWord (0xa0 + 32 * n + 0x40 + 32 * k),
        natWord (0xa0 + 32 * k), natWord 0, natWord (0xa0 + 32 * n), natWord 0x80, natWord 0x420, name] memory g c

/-! ## The first loop -/

theorem slot_is {i f : Nat} (w0 : (W.var 0).eval M e = natWord f) (w1 : (W.var 1).eval M e = natWord (i - f)) (le : f ≤ i) :
    slot.eval M e = reservesListSlot (natWord i) := by
  show keccak (wordBytes ((W.bin .add (.var 1) (.var 0)).eval M e) ++ _) = _
  rw [show (W.bin .add (.var 1) (.var 0)).eval M e = natWord i by number]
  rfl

/-- After a turn that finds the address `v`, it lies behind the others. -/
theorem found_one {i : Nat} {v : U256} {xs : List U256} (w0 : (W.var 0).eval M e = natWord xs.length)
    (at_i : (W.bin .add (.var 1) (.var 0)).eval M e = natWord i) (w2 : (W.var 2).eval M e = natWord n)
    (word : (low B160 (low B160 (low B160 (.var 6)))).eval M e = v) (more : xs.length < n) (short : n ≤ 0xffff)
    (hb : e.b 0 = memory) (size : memory.size < 2 ^ 138)
    (free : Holding memory 0x40 (wordBytes (natWord (0xa0 + 32 * n))))
    (kept : Holding memory 0xa0 (joined xs)) (is : Mem.Is M e foundWrites memory') :
    Holding memory' 0x80 (wordBytes (natWord n)) ∧ Holding memory' 0x40 (wordBytes (natWord (0xa0 + 32 * n))) ∧
      Holding memory' 0xa0 (joined (xs ++ [v])) := by
  have make := is.make (ws := [(0xa0 + 32 * xs.length, wordBytes v), (0x20, wordBytes (natWord 0x36)), (0, wordBytes (natWord i)),
    (0x80, wordBytes (natWord n)), (0, memory)])
    (.cons (by address) (chunk_word word) <| .cons rfl (chunk_word rfl) <| .cons rfl (chunk_word at_i) <|
      .cons rfl (chunk_word w2) <| .cons rfl (before_bytes hb size) .nil)
  have grown : memory.size ≤ memory'.size := Make_grown make (by inside)
  have all := size_joined xs
  refine ⟨make.holding ?_, make.holding ?_, ?_⟩
  · exact .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .hit (make.fits (by inside))
  · exact .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .old .base grown free
  · rw [joined_append]
    refine .append (make.holding ?_) (make.holding ?_)
    · exact .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .old .base grown kept
    · rw [all]
      show Writes.Has _ _ _ (wordBytes v ++ .empty)
      rw [ByteArray.append_empty]
      exact .hit (make.fits (by inside))

/-- A turn that finds a gap changes nothing of this. -/
theorem found_gap {i : Nat} {xs : List U256} (at_i : (W.bin .add (.var 1) (.var 0)).eval M e = natWord i)
    (w2 : (W.var 2).eval M e = natWord n) (hb : e.b 0 = memory) (size : memory.size < 2 ^ 138)
    (length : Holding memory 0x80 (wordBytes (natWord n))) (free : Holding memory 0x40 (wordBytes (natWord (0xa0 + 32 * n))))
    (kept : Holding memory 0xa0 (joined xs)) (is : Mem.Is M e gapWrites memory') :
    Holding memory' 0x80 (wordBytes (natWord n)) ∧ Holding memory' 0x40 (wordBytes (natWord (0xa0 + 32 * n))) ∧
      Holding memory' 0xa0 (joined xs) := by
  have make := is.make (ws := [(0x20, wordBytes (natWord 0x36)), (0, wordBytes (natWord i)), (0x80, wordBytes (natWord n)),
    (0, memory)]) (.cons rfl (chunk_word rfl) <| .cons rfl (chunk_word at_i) <| .cons rfl (chunk_word w2) <|
      .cons rfl (before_bytes hb size) .nil)
  have grown : memory.size ≤ memory'.size := Make_grown make (by inside)
  refine ⟨make.holding ?_, make.holding ?_, make.holding ?_⟩
  · exact .skip (by apart) <| .skip (by apart) <| .hit (make.fits (by inside))
  · exact .skip (by apart) <| .skip (by apart) <| .old (.cell length .base) grown free
  · exact .skip (by apart) <| .skip (by apart) <| .old (.cell length .base) grown kept

theorem find_turn {i g : Nat} {name : U256} (more : i < n) (short : n ≤ 0xffff)
    (length : Holding memory 0x80 (wordBytes (natWord n))) (free : Holding memory 0x40 (wordBytes (natWord (0xa0 + 32 * n))))
    (kept : Holding memory 0xa0 (joined (found w i))) (size : memory.size < 2 ^ 138)
    (world : c.w = w) (logs : c.logs = #[]) (left : Left M state substate whole c.done (answers w n)) :
    Head.Goes anySize M (doing static M state substate whole) substate.logs places STEPS
      (Inv M state substate whole w n) 0x3603 [natWord i, natWord 0x80, natWord (i - (found w i).length), natWord n,
        natWord 0x60, natWord 0xb40, name] memory g c := by
  have some := length_found w i
  refine ⟨findHead, (fun
      | 0 => natWord (found w i).length | 1 => natWord (i - (found w i).length) | 2 => natWord n | 3 => name | _ => 0),
    fun _ => .empty, ⟨rfl, by decide⟩, fun _ => Nat.zero_le _, fun e hold hw hb _ => ?_⟩
  have w0 : (W.var 0).eval M e = natWord (found w i).length := hw 0 (by decide)
  have w1 : (W.var 1).eval M e = natWord (i - (found w i).length) := hw 1 (by decide)
  have w2 : (W.var 2).eval M e = natWord n := hw 2 (by decide)
  have w3 : (W.var 3).eval M e = name := hw 3 (by decide)
  have at_i : (W.bin .add (.var 1) (.var 0)).eval M e = natWord i := by number
  have next_i : (plus 1 (.bin .add (.var 1) (.var 0))).eval M e = natWord (i + 1) := by number
  have next_gap : (plus 1 (.var 1)).eval M e = natWord (i + 1 - (found w i).length) := by number
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact (vals_cons at_i <| vals_cons eval_lit <| vals_cons w1 <| vals_cons w2 <| vals_cons eval_lit <| vals_cons eval_lit <|
      vals_cons w3 vals_nil).symm
  · exact holds_less at_i w2 more (by omega) <| holds_notAbove w0 (by omega) (by decide) <|
      holds_notAbove w1 (by omega) (by decide) <| holds_notAbove w2 (by omega) (by decide) holds_nil
  · exact cells_cons length rfl (chunk_word w2) cells_nil
  rw [findTurn_is]
  have at_slot : slot.eval M e = reservesListSlot (natWord i) := slot_is w0 w1 some
  have entry : ∀ k, e.w k = (Read.sload slot).value M e c.w → (low B160 (.var k)).eval M e = w.listed (natWord i) := by
    intro k h
    refine val_low' (n := 20) ?_
    show e.w k = _
    rw [h, ← at_slot, ← world]
    rfl
  refine (Does.read fun h5 => .branch (fun yes => .read fun h6 => .yes ?_ fun left => ?_) fun no left => ?_) left
  · refine (W.true_iff _).mp ?_
    show ((W.var 0).eval M e).toNat < ((W.var 2).eval M e).toNat
    rw [w0, w2, word_toNat (by omega), word_toNat (by omega)]
    omega
  · have here : w.listed (natWord i) ≠ 0 := by rw [← entry 5 h5]; exact yes
    have word : (low B160 (low B160 (low B160 (.var 6)))).eval M e = w.listed (natWord i) := by
      rw [low_low, low_low]
      exact entry 6 h6
    intro g' _ memory' is size'
    obtain ⟨length', free', kept'⟩ := found_one w0 at_i w2 word (by omega) short hb size free kept is
    rw [← found_some here] at kept'
    show Inv M state substate whole w n 0x3603 (List.map _ _) memory' g' c
    rw [show List.map (W.eval M e) [plus 1 (.bin .add (.var 1) (.var 0)), .lit 0x80, .var 1, .var 2, .lit 0x60, .lit 0xb40,
      .var 3] = [natWord (i + 1), natWord 0x80, natWord (i + 1 - (found w (i + 1)).length), natWord n, natWord 0x60,
        natWord 0xb40, name] from
      vals_cons next_i <| vals_cons eval_lit <| vals_cons (w1.trans (congrArg natWord (by
        rw [found_some here, List.length_append, List.length_singleton]; omega))) <| vals_cons w2 <| vals_cons eval_lit <|
        vals_cons eval_lit <| vals_cons w3 vals_nil]
    exact .find more length' free' kept' world logs left
  · have here : w.listed (natWord i) = 0 := by rw [← entry 5 h5]; exact no
    intro g' _ memory' is size'
    obtain ⟨length', free', kept'⟩ := found_gap at_i w2 hb size length free kept is
    rw [← found_none here] at kept'
    show Inv M state substate whole w n 0x3603 (List.map _ _) memory' g' c
    rw [show List.map (W.eval M e) [plus 1 (.bin .add (.var 1) (.var 0)), .lit 0x80, plus 1 (.var 1), .var 2, .lit 0x60,
      .lit 0xb40, .var 3] = [natWord (i + 1), natWord 0x80, natWord (i + 1 - (found w (i + 1)).length), natWord n,
        natWord 0x60, natWord 0xb40, name] from
      vals_cons next_i <| vals_cons eval_lit <| vals_cons (next_gap.trans (by rw [found_none here])) <| vals_cons w2 <|
        vals_cons eval_lit <| vals_cons eval_lit <| vals_cons w3 vals_nil]
    exact .find more length' free' kept' world logs left

/-- After the last entry, the code writes the head of the output. -/
theorem found_turn {g : Nat} {name : U256} (short : n ≤ 0xffff)
    (free : Holding memory 0x40 (wordBytes (natWord (0xa0 + 32 * n))))
    (kept : Holding memory 0xa0 (joined (found w n))) (size : memory.size < 2 ^ 138)
    (world : c.w = w) (logs : c.logs = #[]) (left : Left M state substate whole c.done (answers w n)) :
    Head.Goes anySize M (doing static M state substate whole) substate.logs places STEPS
      (Inv M state substate whole w n) 0x3603 [natWord n, natWord 0x80, natWord (n - (found w n).length), natWord n,
        natWord 0x60, natWord 0xb40, name] memory g c := by
  have some := length_found w n
  have all := size_joined (found w n)
  refine ⟨foundHead, (fun
      | 0 => natWord n | 1 => natWord (n - (found w n).length) | 2 => name | 3 => natWord (0xa0 + 32 * n) | _ => 0),
    fun _ => .empty, ⟨rfl, by decide⟩, fun _ => Nat.zero_le _, fun e hold hw hb _ => ?_⟩
  have w0 : (W.var 0).eval M e = natWord n := hw 0 (by decide)
  have w1 : (W.var 1).eval M e = natWord (n - (found w n).length) := hw 1 (by decide)
  have w2 : (W.var 2).eval M e = name := hw 2 (by decide)
  have w3 : (W.var 3).eval M e = natWord (0xa0 + 32 * n) := hw 3 (by decide)
  have number_ : (W.bin .sub (.var 0) (.var 1)).eval M e = natWord (found w n).length := by
    refine BitVec.eq_of_toNat_eq ?_
    show ((W.var 0).eval M e - (W.var 1).eval M e).toNat = _
    rw [w0, w1, BitVec.toNat_sub, word_toNat (by omega), word_toNat (by omega), word_toNat (by omega)]
    omega
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact (vals_cons w0 <| vals_cons eval_lit <| vals_cons w1 <| vals_cons w0 <| vals_cons eval_lit <| vals_cons eval_lit <|
      vals_cons w2 vals_nil).symm
  · exact holds_notAbove w0 (by omega) (by decide) <| holds_notAbove w1 (by omega) (by decide) <|
      holds_notBelow w3 (by omega) (by omega) <| holds_notAbove w3 (by omega) (by decide) holds_nil
  · exact cells_cons free rfl (chunk_word w3) cells_nil
  rw [foundTurn_is]
  intro g' _ memory' is size'
  have make := is.make (ws := [(0xa0 + 32 * n + 0x20, wordBytes (natWord (found w n).length)),
    (0xa0 + 32 * n, wordBytes (natWord 0x20)), (0x80, wordBytes (natWord (found w n).length)),
    (0x40, wordBytes (natWord (0xa0 + 32 * n))), (0, memory)])
    (.cons (by address) (chunk_word number_) <| .cons (by address) (chunk_word rfl) <| .cons rfl (chunk_word number_) <|
      .cons rfl (chunk_word w3) <| .cons rfl (before_bytes hb size) .nil)
  have grown : memory.size ≤ memory'.size := Make_grown make (by inside)
  show Inv M state substate whole w n 0x4a04 (List.map _ _) memory' g' c
  rw [show List.map (W.eval M e) [.lit 0, .bin .sub (.var 0) (.var 1), plus 0x40 (.var 3), .lit 0xa0, .lit 0, .var 3, .lit 0x80,
    .lit 0x420, .var 2] = [natWord 0, natWord (found w n).length, natWord (0xa0 + 32 * n + 0x40 + 32 * 0),
      natWord (0xa0 + 32 * 0), natWord 0, natWord (0xa0 + 32 * n), natWord 0x80, natWord 0x420, name] from
    vals_cons eval_lit <| vals_cons number_ <| vals_cons (by number) <| vals_cons eval_lit <| vals_cons eval_lit <|
      vals_cons w3 <| vals_cons eval_lit <| vals_cons eval_lit <| vals_cons w2 vals_nil]
  refine .copy (Nat.zero_le _) (make.holding ?_) (make.holding ?_) ?_ world logs left
  · exact .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .hit (make.fits (by inside))
  · exact .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .old .base grown kept
  · show Holding memory' _ (_ ++ ByteArray.empty)
    rw [ByteArray.append_empty]
    refine .append (make.holding ?_) (make.holding ?_)
    · exact .skip (by apart) <| .hit (make.fits (by inside))
    · rw [size_wordBytes]
      exact .hit (make.fits (by inside))

/-! ## The second loop -/

theorem copied_one {k : Nat} {xs : List U256} (w0 : (W.var 0).eval M e = natWord k)
    (w2 : (W.var 2).eval M e = natWord (0xa0 + 32 * n)) (more : k < xs.length)
    (word : (low B160 (.var 4)).eval M e = xs[k]) (w4 : (W.var 4).eval M e = xs[k]) (few : xs.length ≤ n)
    (short : n ≤ 0xffff) (hb : e.b 0 = memory) (size : memory.size < 2 ^ 138)
    (free : Holding memory 0x40 (wordBytes (natWord (0xa0 + 32 * n)))) (kept : Holding memory 0xa0 (joined xs))
    (copied : Holding memory (0xa0 + 32 * n) (wordBytes (natWord 0x20) ++ wordBytes (natWord xs.length) ++
      joined (xs.take k)))
    (here : Holding memory (0xa0 + 32 * k) (wordBytes xs[k])) (is : Mem.Is M e copyWrites memory') :
    Holding memory' 0x40 (wordBytes (natWord (0xa0 + 32 * n))) ∧ Holding memory' 0xa0 (joined xs) ∧
      Holding memory' (0xa0 + 32 * n) (wordBytes (natWord 0x20) ++ wordBytes (natWord xs.length) ++
        joined (xs.take (k + 1))) := by
  have all := size_joined xs
  have part : (wordBytes (natWord 0x20) ++ wordBytes (natWord xs.length) ++ joined (xs.take k)).size = 0x40 + 32 * k := by
    rw [ByteArray.size_append, ByteArray.size_append, size_wordBytes, size_wordBytes, size_joined, List.length_take]
    omega
  generalize hv : xs[k] = v at *
  have make := is.make (ws := [(0xa0 + 32 * n + 0x40 + 32 * k, wordBytes v), (0xa0 + 32 * k, wordBytes v), (0, memory)])
    (.cons (by address) (chunk_word word) <| .cons (by address) (chunk_word w4) <| .cons rfl (before_bytes hb size) .nil)
  have grown : memory.size ≤ memory'.size := Make_grown make (by inside)
  have old : Writes.Old memory [(0xa0 + 32 * k, wordBytes v), (0, memory)] := .cell here .base
  refine ⟨make.holding ?_, make.holding ?_, ?_⟩
  · exact .skip (by apart) <| .old old grown free
  · exact .skip (by apart) <| .old old grown kept
  · rw [joined_next more, hv, ByteArray.append_empty, ← ByteArray.append_assoc]
    refine .append (make.holding ?_) (make.holding ?_)
    · exact .skip (.inl (by rw [part]; omega)) <| .old old grown copied
    · rw [part]
      rw [show 0xa0 + 32 * n + (0x40 + 32 * k) = 0xa0 + 32 * n + 0x40 + 32 * k by omega]
      exact .hit (make.fits (by inside))

/-- The word number `k` of words that lie in memory one after the other. -/
theorem holding_word {xs : List U256} {a k : Nat} (kept : Holding memory a (joined xs)) (h : k < xs.length) :
    Holding memory (a + 32 * k) (wordBytes xs[k]) := by
  have split : joined xs = joined (xs.take k) ++ wordBytes xs[k] ++ joined (xs.drop (k + 1)) := by
    have := joined_next h
    rw [ByteArray.append_empty] at this
    rw [← this, ← joined_append, List.take_append_drop]
  rw [split] at kept
  have := kept.part
  rwa [size_joined, List.length_take_of_le (Nat.le_of_lt h)] at this

theorem copy_turn {k g : Nat} {name : U256} (more : k < (found w n).length) (short : n ≤ 0xffff)
    (free : Holding memory 0x40 (wordBytes (natWord (0xa0 + 32 * n)))) (kept : Holding memory 0xa0 (joined (found w n)))
    (copied : Holding memory (0xa0 + 32 * n) (wordBytes (natWord 0x20) ++ wordBytes (natWord (found w n).length) ++
      joined ((found w n).take k))) (size : memory.size < 2 ^ 138)
    (world : c.w = w) (logs : c.logs = #[]) (left : Left M state substate whole c.done (answers w n)) :
    Head.Goes anySize M (doing static M state substate whole) substate.logs places STEPS
      (Inv M state substate whole w n) 0x4a04 [natWord k, natWord (found w n).length,
        natWord (0xa0 + 32 * n + 0x40 + 32 * k), natWord (0xa0 + 32 * k), natWord 0, natWord (0xa0 + 32 * n), natWord 0x80,
        natWord 0x420, name] memory g c := by
  have few := length_found w n
  refine ⟨copyHead, (fun
      | 0 => natWord k | 1 => natWord (found w n).length | 2 => natWord (0xa0 + 32 * n) | 3 => name
      | 4 => (found w n)[k] | _ => 0),
    fun _ => .empty, ⟨rfl, by decide⟩, fun _ => Nat.zero_le _, fun e hold hw hb _ => ?_⟩
  have w0 : (W.var 0).eval M e = natWord k := hw 0 (by decide)
  have w1 : (W.var 1).eval M e = natWord (found w n).length := hw 1 (by decide)
  have w2 : (W.var 2).eval M e = natWord (0xa0 + 32 * n) := hw 2 (by decide)
  have w3 : (W.var 3).eval M e = name := hw 3 (by decide)
  have to_ : (plus 0x40 (.bin .add (.var 2) (.bin .mul (.lit 0x20) (.var 0)))).eval M e =
      natWord (0xa0 + 32 * n + 0x40 + 32 * k) := by number
  have from_ : (plus 0xa0 (.bin .mul (.lit 0x20) (.var 0))).eval M e = natWord (0xa0 + 32 * k) := by number
  have next : (plus 1 (.var 0)).eval M e = natWord (k + 1) := by number
  have next_to : (plus 0x60 (.bin .add (.var 2) (.bin .mul (.lit 0x20) (.var 0)))).eval M e =
      natWord (0xa0 + 32 * n + 0x40 + 32 * (k + 1)) := by number
  have next_from : (plus 0xc0 (.bin .mul (.lit 0x20) (.var 0))).eval M e = natWord (0xa0 + 32 * (k + 1)) := by number
  have w4 : (W.var 4).eval M e = (found w n)[k] := hw 4 (by decide)
  have here := holding_word kept more
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact (vals_cons w0 <| vals_cons w1 <| vals_cons to_ <| vals_cons from_ <| vals_cons eval_lit <| vals_cons w2 <|
      vals_cons eval_lit <| vals_cons eval_lit <| vals_cons w3 vals_nil).symm
  · exact holds_less w0 w1 more (by omega) <| holds_notAbove w0 (by omega) (by decide) <|
      holds_notAbove w1 (by omega) (by decide) <| holds_notAbove w2 (by omega) (by decide) holds_nil
  · exact cells_cons here (by rw [from_]; exact word_toNat (by omega)) (chunk_word w4) cells_nil
  rw [copyTurn_is]
  have word : (low B160 (.var 4)).eval M e = (found w n)[k] := by
    have fit := (W.true_iff _).mpr (fits_iff.mpr (w4 ▸ found_small _ (List.getElem_mem more) :
      ((W.var 4).eval M e).toNat < 2 ^ 160))
    have same : (W.var 4).eval M e = (W.var 4).eval M e &&& BitVec.ofNat 256 B160 := fit
    show BitVec.ofNat 256 B160 &&& (W.var 4).eval M e = _
    rw [BitVec.and_comm, ← same, w4]
  intro g' _ memory' is size'
  obtain ⟨free', kept', copied'⟩ := copied_one w0 w2 more word w4 few short hb size free kept copied here is
  show Inv M state substate whole w n 0x4a04 (List.map _ _) memory' g' c
  rw [show List.map (W.eval M e) [plus 1 (.var 0), .var 1, plus 0x60 (.bin .add (.var 2) (.bin .mul (.lit 0x20) (.var 0))),
    plus 0xc0 (.bin .mul (.lit 0x20) (.var 0)), .lit 0, .var 2, .lit 0x80, .lit 0x420, .var 3] = [natWord (k + 1),
      natWord (found w n).length, natWord (0xa0 + 32 * n + 0x40 + 32 * (k + 1)), natWord (0xa0 + 32 * (k + 1)), natWord 0,
      natWord (0xa0 + 32 * n), natWord 0x80, natWord 0x420, name] from
    vals_cons next <| vals_cons w1 <| vals_cons next_to <| vals_cons next_from <| vals_cons eval_lit <| vals_cons w2 <|
      vals_cons eval_lit <| vals_cons eval_lit <| vals_cons w3 vals_nil]
  exact .copy more free' kept' copied' world logs left

/-- All addresses are copied: the code returns the output. -/
theorem copied_turn {g : Nat} {name : U256} (short : n ≤ 0xffff)
    (free : Holding memory 0x40 (wordBytes (natWord (0xa0 + 32 * n))))
    (copied : Holding memory (0xa0 + 32 * n) (wordBytes (natWord 0x20) ++ wordBytes (natWord (found w n).length) ++
      joined (found w n)))
    (world : c.w = w) (logs : c.logs = #[]) (left : Left M state substate whole c.done (answers w n)) :
    Head.Goes anySize M (doing static M state substate whole) substate.logs places STEPS
      (Inv M state substate whole w n) 0x4a04 [natWord (found w n).length, natWord (found w n).length,
        natWord (0xa0 + 32 * n + 0x40 + 32 * (found w n).length), natWord (0xa0 + 32 * (found w n).length), natWord 0,
        natWord (0xa0 + 32 * n), natWord 0x80, natWord 0x420, name] memory g c := by
  have few := length_found w n
  have all : (encodeArgs [.list (words (found w n))]).size = 0x40 + 32 * (found w n).length := by
    rw [output_eq, ByteArray.size_append, ByteArray.size_append, size_wordBytes, size_wordBytes, size_joined]
  rw [← output_eq] at copied
  generalize hout : encodeArgs [.list (words (found w n))] = out at *
  refine ⟨copiedHead, (fun
      | 0 => natWord (found w n).length | 1 => natWord (0xa0 + 32 * n) | 2 => name
      | 3 => natWord (0xa0 + 32 * (found w n).length) | _ => 0),
    (fun | 2 => out | _ => .empty), ⟨rfl, by decide⟩, fun k => ?_, fun e hold hw hb hr => ?_⟩
  · match k with
    | 2 => show out.size ≤ 2 ^ 138; omega
    | 0 | 1 | _ + 3 => exact Nat.zero_le _
  have w0 : (W.var 0).eval M e = natWord (found w n).length := hw 0 (by decide)
  have w1 : (W.var 1).eval M e = natWord (0xa0 + 32 * n) := hw 1 (by decide)
  have w2 : (W.var 2).eval M e = name := hw 2 (by decide)
  have w3 : (W.var 3).eval M e = natWord (0xa0 + 32 * (found w n).length) := hw 3 (by decide)
  have b2 : e.b 2 = out := hr 2 (by decide) (by decide)
  have size_ : (W.rsize 2).eval M e = natWord (0x40 + 32 * (found w n).length) := by rw [eval_rsize, b2, all]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact (vals_cons w0 <| vals_cons w0 <| vals_cons (by number) <| vals_cons w3 <| vals_cons eval_lit <| vals_cons w1 <|
      vals_cons eval_lit <| vals_cons eval_lit <| vals_cons w2 vals_nil).symm
  · exact holds_notAbove w1 (by omega) (by decide) <| holds_notBelow w1 (by omega) (by omega) holds_nil
  · exact cells_cons copied (by rw [w1]; exact word_toNat (by omega)) (chunk_reply (by rw [b2]; omega) b2) <|
      cells_cons free rfl (chunk_word w1) cells_nil
  rw [copiedTurn_is]
  refine Does.finish (output := encodeArgs [.list (words (found w n))]) world logs ?_ left
  show bufferBytes (e.b 2) 0 (natWord (e.b 2).size).toNat ++ ByteArray.empty = _
  rw [ByteArray.append_empty, b2, word_toNat (by omega), hout]
  exact bufferBytes_whole _

/-! ## F-28 for this view -/

/-- From each place where the invariant holds, the code gets to the next one, or to the end. -/
theorem keep (short : n ≤ 0xffff) {pc : Nat} {stack : List U256} {g : Nat} (size : memory.size < 2 ^ 138)
    (inv : Inv M state substate whole w n pc stack memory g c) :
    Head.Goes anySize M (doing static M state substate whole) substate.logs places STEPS
      (Inv M state substate whole w n) pc stack memory g c := by
  cases inv with
  | @find i g memory c name some length free kept world logs left =>
    rcases Nat.lt_or_eq_of_le some with more | rfl
    · exact find_turn more short length free kept size world logs left
    · exact found_turn short free kept size world logs left
  | @copy k g memory c name some free kept copied world logs left =>
    rcases Nat.lt_or_eq_of_le some with more | rfl
    · exact copy_turn more short free kept copied size world logs left
    · rw [List.take_length] at copied
      exact copied_turn short free copied world logs left

/-- From the start of the message to the first loop. -/
theorem starts {bound : Nat → Prop}
    (left : Left M state substate whole [] (answers w w.reservesCount.toNat)) :
    start.holds (Head.Back M e bound (Inv M state substate whole w w.reservesCount.toNat)) (doing static M state substate whole) M
      substate.logs e ⟨w, #[], []⟩ := by
  refine (Does.read fun h => .branch (fun _ => ?_) fun _ => ?_) left
  all_goals
    have n : count.eval M e = natWord w.reservesCount.toNat :=
      (val_field' (a := .var 0) (b := 8) (n := 2) (h.trans (congrArg w.storage (rfl : _ = COUNT_SLOT)))).trans (natWord_toNat _).symm
    have short := count_small w
    generalize w.reservesCount.toNat = k at *
    intro left g _ memory' is size'
    show Inv M state substate whole w k 0x3603 (List.map _ _) memory' g _
    rw [show List.map (W.eval M e) [.lit 0, .lit 0x80, .lit 0, count, .lit 0x60, .lit 0xb40, sel] =
      [natWord 0, natWord 0x80, natWord (0 - (found w 0).length), natWord k, natWord 0x60, natWord 0xb40, sel.eval M e] from
      vals_cons eval_lit <| vals_cons eval_lit <| vals_cons eval_lit <| vals_cons n <| vals_cons eval_lit <|
        vals_cons eval_lit <| vals_cons rfl vals_nil]
  · have bytes : (W.bin .mul count (.lit 0x20)).eval M e = natWord (32 * k) := by number
    have zeros : ((Chunk.data .calldata size (.bin .mul count (.lit 0x20))).all M e).size = 32 * k := by
      show (bufferBytes _ _ ((W.bin .mul count (.lit 0x20)).eval M e).toNat).size = _
      rw [size_bufferBytes, bytes, word_toNat (by omega)]
    generalize hz : (Chunk.data .calldata size (.bin .mul count (.lit 0x20))).all M e = z at zeros
    have make := is.make (ws := [(0xa0, z), (0x40, wordBytes (natWord (0xa0 + 32 * k))), (0x80, wordBytes (natWord k))])
      (.cons rfl hz <| .cons rfl (chunk_word (by number)) <| .cons rfl (chunk_word n) .nil)
    exact .find (Nat.zero_le _) (make.holding (.skip (by apart) <| .skip (by apart) <| .hit (make.fits (by inside))))
      (make.holding (.skip (by apart) <| .hit (make.fits (by inside)))) .empty rfl rfl left
  · have make := is.make (ws := [(0x40, wordBytes (natWord (0xa0 + 32 * k))), (0x80, wordBytes (natWord k))])
      (.cons rfl (chunk_word (by number)) <| .cons rfl (chunk_word n) .nil)
    exact .find (Nat.zero_le _) (make.holding (.skip (by apart) <| .hit (make.fits (by inside))))
      (make.holding (.hit (make.fits (by inside)))) .empty rfl rfl left

end ReservesList

open ReservesList in
/-- `getReservesList` returns the addresses of `_reservesList`, in order and without the gaps. -/
theorem reserves_list_follows {label : ByteArray} {M : Msg} {state entry : TransactionState} {substate entrySubstate : Substate}
    {ended : Frame} (call : CallOf CODE M) (entered : Entered Spec.F M state substate entry entrySubstate)
    (wf : WellFormed ⟨.view .getReservesList, label⟩ M (.of entry M.currentTarget))
    (completed : Completed M state substate ended) :
    ∃ calls, Runs M state substate entry calls ended ∧
      Follows M state substate ended (poolScript ⟨.view .getReservesList, label⟩ M (.of entry M.currentTarget)) calls := by
  obtain ⟨rfl, rfl⟩ := entry_eq entered wf.value
  have has : HasSelector M.calldata 0xd1946dbc := has_of_args wf.decodes
  obtain ⟨calls, stopped, runs, sent, ends, why⟩ := outcome_of_good call entered completed
    (Q := doing True M entry entrySubstate (poolScript ⟨.view .getReservesList, label⟩ M (.of entry M.currentTarget)))
    fun calls last path => Head.good (n := STEPS) (k := STEPS) (stops := fun s => places.any fun pc => Nat.beq pc s.pc)
      (fits_of call) (holds_of call) (by decide) (by decide +kernel) dests
      (I := Inv M entry entrySubstate (poolScript ⟨.view .getReservesList, label⟩ M (.of entry M.currentTarget))
        (.of entry M.currentTarget) (World.of entry M.currentTarget).reservesCount.toNat)
      (fun pc _ stack memory g c _ size inv => keep (count_small _) size inv)
      (fun e _ => known_hold (by decide) call wf.value has) doing_start (fun e _ => by
        rw [start_is]
        exact starts .all) path (by real_calls)
  exact ⟨calls, runs, follows_of_good sent ends why⟩

end AaveV3EthereumVerify.Proofs.Pool
