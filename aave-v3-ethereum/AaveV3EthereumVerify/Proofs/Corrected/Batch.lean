import AaveV3EthereumVerify.Proofs.Pool.Enough
import AaveV3EthereumVerify.Proofs.Pool.Points
import AaveV3EthereumVerify.Proofs.Sym.Ways
import AaveV3EthereumVerify.Proofs.Sym.Writes

/-!
# What `multicall` does between the heads of its loops (`AaveV3EthereumVerify.Proofs.Corrected.Batch`)

`multicall` keeps its results in memory: an array of pointers from `0xc0` on, and behind it the replies. Three loops work
on them. The first one fills the array, the second one sends the calls, and the last one encodes the results.

Each `Head` describes a frame at the start of such a turn, with variables for its numbers. All addresses are sums of
them, so that the executor sees which ranges of memory are apart. Each turn ends with the list of its writes to memory.

The executor looks at the loops in two ways. One is for any gas and for data of any size. The other one counts the gas, and
knows that the calls and the replies are small.
-/

namespace AaveV3EthereumVerify.Proofs.Pool.Batch

open EthLib.Execution.Evm
open AaveV3EthereumVerify.Proofs.Sym

/-- The places where the loops start: fill, call and encode. -/
def places : List Nat := [0x2f33, 0x2f4d, 0x4921]

/-- The frame stops at `pc`, after these writes to memory. -/
abbrev at_ (pc : Nat) (stack : List W) (mem : Mem) : Tree := .cut { pc, stack, mem }

/-- The words at the start of the memory: the number of results, an empty context, a zero, and the free pointer. -/
abbrev lowCells (free n : W) : Mem :=
  [(.lit 0xa0, .word n), (.lit 0x80, .word (.lit 0)), (.lit 0x60, .word (.lit 0)), (.lit 0x40, .word free)]

/-- The whole memory of the head. -/
abbrev before : W × Chunk := (.lit 0, .data (.ret 0) (.lit 0) (.rsize 0))

/-- `a` rounded down to a multiple of 32. -/
abbrev down (a : W) : W := .bin .and a (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)

/-! ## The start -/

/-- The length of the array of elements. -/
abbrev number : W := .cdload (plus 4 (cd 4))

/-- The writes before the first loop. -/
abbrev startWrites : Mem :=
  [(.lit 0x40, .word (plus 0xc0 (.bin .mul (.lit 0x20) number))), (.lit 0xa0, .word number), (.lit 0x80, .word (.lit 0))]

def start : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  refuse (.bin .gt (cd 4) (.lit 0xffffffffffffffff)) <|
  need (.bin .slt (plus 0x23 (cd 4)) size) <|
  refuse (.bin .gt number (.lit 0xffffffffffffffff)) <|
  refuse (.bin .gt (plus 0x24 (.bin .add (cd 4) (.bin .shl (.lit 5) number))) size) <|
  .branch number
    (at_ 0x2f33 [.lit 0xc0, number, .lit 0xa0, .lit 0x80, .lit 0x60, number, plus 0x24 (cd 4), .lit 0x90f, sel] startWrites) <|
  at_ 0x2f4d [.lit 0, .lit 0x80, .lit 0xa0, number, plus 0x24 (cd 4), .lit 0x90f, sel] startWrites

/-! ## The first loop: an array of pointers -/

/-- Variable 0 is the size of the array up to here, 1 the number of elements that are left, 2 the number of all, 3 the
place of the first offset in the calldata, 4 the selector, and 5 the free pointer. -/
def fillHead : Head where
  pc := 0x2f33
  stack := [plus 0xc0 (.var 0), .var 1, .lit 0xa0, .lit 0x80, .lit 0x60, .var 2, .var 3, .lit 0x90f, .var 4]
  facts := [notAbove (2 ^ 140) (.var 0)]
  cells := lowCells (.var 5) (.var 2)
  nw := 6

abbrev fillWrites : Mem :=
  [(plus 0xc0 (.var 0), .word (.lit 0x60)), (.lit 0xa0, .word (.var 2)), (.lit 0x80, .word (.lit 0)),
    (.lit 0x60, .word (.lit 0)), (.lit 0x40, .word (.var 5)), before]

def fillTurn : Tree :=
  .branch (plus 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (.var 1))
    (at_ 0x2f33 [plus 0xe0 (.var 0), plus 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (.var 1),
      .lit 0xa0, .lit 0x80, .lit 0x60, .var 2, .var 3, .lit 0x90f, .var 4] fillWrites) <|
  at_ 0x2f4d [.lit 0, .lit 0x80, .lit 0xa0, .var 2, .var 3, .lit 0x90f, .var 4] fillWrites

/-! ## The second loop: the calls -/

/-- Variable 0 is the number of the element, 1 the number of all, 2 the place of the first offset in the calldata, and 3
the selector. The free pointer is `0xe0 + 32 * v0 + v4`. -/
def callHead : Head where
  pc := 0x2f4d
  stack := [.var 0, .lit 0x80, .lit 0xa0, .var 1, .var 2, .lit 0x90f, .var 3]
  facts := [(.bin .lt (.var 0) (.var 1), true), notAbove (2 ^ 64) (.var 0), notAbove (2 ^ 64) (.var 1),
    notAbove (2 ^ 140) (.var 4)]
  cells := lowCells (plus 0xe0 (.bin .add (.bin .mul (.lit 0x20) (.var 0)) (.var 4))) (.var 1)
  nw := 5

/-- The offset of the element. -/
abbrev offset : W := .cdload (.bin .add (.var 2) (.bin .mul (.lit 0x20) (.var 0)))

/-- Where its length is in the calldata. -/
abbrev position : W := .bin .add (.var 2) offset

/-- Its length. -/
abbrev length : W := .cdload position

/-- The bytes of the element. -/
abbrev element : Chunk := .data .calldata (plus 0x20 position) length

/-- The free pointer is `0xe0 + used`. -/
abbrev used : W := .bin .add (.bin .mul (.lit 0x20) (.var 0)) (.var 4)

/-- After the first copy of the element, it is `0x100 + taken`. -/
abbrev taken : W := .bin .add used length

/-- The pointer of this result. -/
abbrev slot : W := plus 0xc0 (.bin .mul (.lit 0x20) (.var 0))

/-- The reply was empty. -/
abbrev emptyWrites : Mem :=
  [(slot, .word (.lit 0x60)), (plus 0x100 (.bin .add taken length), .word (.lit 0)), (plus 0x100 taken, element),
    (.lit 0x40, .word (plus 0x100 taken)), (plus 0xe0 used, .word length), (plus 0x100 taken, .word (.lit 0)),
    (plus 0x100 used, element), (.lit 0xa0, .word (.var 1)), (.lit 0x80, .word (.lit 0)), (.lit 0x60, .word (.lit 0)), before]

/-- The reply was not empty. -/
abbrev fullWrites : Mem :=
  [(slot, .word (plus 0x100 taken)), (plus 0x120 taken, .data (.ret 3) (.lit 0) (.rsize 3)),
    (plus 0x100 taken, .word (.rsize 3)),
    (.lit 0x40, .word (plus 0x100 (.bin .add taken (down (plus 0x3f (.rsize 3)))))),
    (plus 0x100 (.bin .add taken length), .word (.lit 0)), (plus 0x100 taken, element), (plus 0xe0 used, .word length),
    (plus 0x100 used, element), (.lit 0xa0, .word (.var 1)), (.lit 0x80, .word (.lit 0)), (.lit 0x60, .word (.lit 0)), before]

/-- The next turn. -/
abbrev nextFrame (mem : Mem) : SFrame where
  pc := 0x2f4d
  stack := [plus 1 (.var 0), .lit 0x80, .lit 0xa0, .var 1, .var 2, .lit 0x90f, .var 3]
  mem := mem

abbrev nextCall (mem : Mem) : Tree := .cut (nextFrame mem)

/-- What the code does with the reply. -/
def answer : Tree :=
  .branch (.bin .eq (.rsize 3) (.lit 0)) (
    .branch (.var 7) (
      .read (.codesize (low' this B160)) 8 <|
      .branch (.var 8) (nextCall emptyWrites) <|
      .revert [head 0x9996b315, .word (low' this B160)]) <|
    error 0xd6bda275) <|
  .branch (.var 7) (
    .branch (.rsize 3) (nextCall fullWrites) <|
    .read (.codesize (low' this B160)) 8 <|
    .branch (.var 8) (nextCall fullWrites) <|
    .revert [head 0x9996b315, .word (low' this B160)]) <|
  .branch (.rsize 3) (passOn 3) <|
  error 0xd6bda275

/-- With `sure`, the executor knows that the length is small. -/
def callTurn (sure : Bool) : Tree :=
  need (.bin .slt offset (plus 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1 (.bin .sub size (.var 2)))) <|
  (fun next => bif sure then next else refuse (.bin .gt length (.lit 0xffffffffffffffff)) next) <|
  refuse (.bin .sgt (plus 0x20 position) (.bin .sub size length)) <|
  .call .delegatecall (low B160 this) [.src .calldata (plus 0x20 position) length] 7 3 answer

/-- All calls are done. Variable 0 is the number of results, 1 the place in the calldata, 2 the selector, and 3 the free
pointer, where the output starts. -/
def calledHead : Head where
  pc := 0x2f4d
  stack := [.var 0, .lit 0x80, .lit 0xa0, .var 0, .var 1, .lit 0x90f, .var 2]
  facts := [notAbove (2 ^ 64) (.var 0), notBelow 0xc0 (.var 3), notAbove (2 ^ 140) (.var 3)]
  cells := lowCells (.var 3) (.var 0)
  nw := 4

def calledTurn : Tree :=
  at_ 0x4921 [.lit 0, .lit 0xc0, .var 0, plus 0x40 (.var 3), plus 0x40 (.bin .add (.var 3) (.bin .shl (.lit 5) (.var 0))), .lit 0,
      .var 3, .lit 0xa0, .lit 0x420, .var 2]
    [(plus 0x20 (.var 3), .word (.var 0)), (.var 3, .word (.lit 0x20)), (.lit 0xa0, .word (.var 0)), (.lit 0x80, .word (.lit 0)),
      (.lit 0x60, .word (.lit 0)), (.lit 0x40, .word (.var 3)), before]

/-! ## The third loop: the output -/

/-- The next result is not empty, and it is return data number 2. Variable 0 is its number, 1 the number of all, and 5 the
selector. It lies at `0xe0 + 32 * v0 + v2`, the output starts `v3` bytes behind it, and there are `v4` bytes between its
head and its tail. -/
def resultHead : Head where
  pc := 0x4921
  stack := [.var 0, slot, .var 1,
    plus 0x140 (.bin .add (.bin .add (.bin .add (.bin .add (.bin .mul (.lit 0x20) (.var 0)) (.var 2)) (.rsize 2)) (.var 3))
      (.bin .mul (.lit 0x20) (.var 0))),
    plus 0x160 (.bin .add (.bin .add (.bin .add (.bin .add (.bin .add (.bin .mul (.lit 0x20) (.var 0)) (.var 2)) (.rsize 2))
      (.var 3)) (.bin .mul (.lit 0x20) (.var 0))) (.var 4)),
    .lit 0, plus 0x100 (.bin .add (.bin .add (.bin .add (.bin .mul (.lit 0x20) (.var 0)) (.var 2)) (.rsize 2)) (.var 3)),
    .lit 0xa0, .lit 0x420, .var 5]
  facts := [(.bin .lt (.var 0) (.var 1), true), notAbove (2 ^ 64) (.var 0), notAbove (2 ^ 64) (.var 1),
    notAbove (2 ^ 140) (.var 2), notAbove (2 ^ 140) (.var 3), notAbove (2 ^ 140) (.var 4)]
  cells := [(slot, .word (plus 0xe0 (.bin .add (.bin .mul (.lit 0x20) (.var 0)) (.var 2)))),
    (plus 0xe0 (.bin .add (.bin .mul (.lit 0x20) (.var 0)) (.var 2)), .word (.rsize 2)),
    (plus 0x100 (.bin .add (.bin .mul (.lit 0x20) (.var 0)) (.var 2)), .data (.ret 2) (.lit 0) (.rsize 2))]
  nw := 6
  nb := 3

/-- The start of the output, without `0x100`. -/
abbrev output : W :=
  .bin .add (.bin .add (.bin .add (.bin .mul (.lit 0x20) (.var 0)) (.var 2)) (.rsize 2)) (.var 3)

abbrev resultTail : W := .bin .add (.bin .add output (.bin .mul (.lit 0x20) (.var 0))) (.var 4)

def resultTurn : Tree :=
  at_ 0x4921 [plus 1 (.var 0), plus 0xe0 (.bin .mul (.lit 0x20) (.var 0)), .var 1,
      plus 0x160 (.bin .add output (.bin .mul (.lit 0x20) (.var 0))),
      plus 0x180 (.bin .add resultTail (down (plus 0x1f (.rsize 2)))), .lit 0, plus 0x100 output, .lit 0xa0, .lit 0x420, .var 5]
    [(plus 0x180 (.bin .add resultTail (.rsize 2)), .word (.lit 0)),
      (plus 0x180 resultTail, .data (.ret 2) (.lit 0) (.rsize 2)), (plus 0x160 resultTail, .word (.rsize 2)),
      (plus 0x140 (.bin .add output (.bin .mul (.lit 0x20) (.var 0))),
        .word (plus 0x20 (.bin .add (.bin .mul (.lit 0x20) (.var 0)) (.var 4)))),
      (slot, .word (plus 0xe0 (.bin .add (.bin .mul (.lit 0x20) (.var 0)) (.var 2)))),
      (plus 0xe0 (.bin .add (.bin .mul (.lit 0x20) (.var 0)) (.var 2)), .word (.rsize 2)),
      (plus 0x100 (.bin .add (.bin .mul (.lit 0x20) (.var 0)) (.var 2)), .data (.ret 2) (.lit 0) (.rsize 2)), before]

/-- The next result is empty. Variable 0 is its number, 1 the number of all, and 4 the selector. The output starts at
`0xe0 + 32 * v0 + v2`, and there are `v3` bytes between the head of the result and its tail. -/
def nothingHead : Head where
  pc := 0x4921
  stack := [.var 0, slot, .var 1,
    plus 0x120 (.bin .add (.bin .add (.bin .mul (.lit 0x20) (.var 0)) (.var 2)) (.bin .mul (.lit 0x20) (.var 0))),
    plus 0x140 (.bin .add (.bin .add (.bin .add (.bin .mul (.lit 0x20) (.var 0)) (.var 2)) (.bin .mul (.lit 0x20) (.var 0)))
      (.var 3)),
    .lit 0, plus 0xe0 (.bin .add (.bin .mul (.lit 0x20) (.var 0)) (.var 2)), .lit 0xa0, .lit 0x420, .var 4]
  facts := [(.bin .lt (.var 0) (.var 1), true), notAbove (2 ^ 64) (.var 0), notAbove (2 ^ 64) (.var 1),
    notAbove (2 ^ 140) (.var 2), notAbove (2 ^ 140) (.var 3)]
  cells := [(slot, .word (.lit 0x60)), (.lit 0x60, .word (.lit 0))]
  nw := 5

abbrev nothingHeadAt : W := .bin .add (.bin .add (.bin .mul (.lit 0x20) (.var 0)) (.var 2)) (.bin .mul (.lit 0x20) (.var 0))

def nothingTurn : Tree :=
  at_ 0x4921 [plus 1 (.var 0), plus 0xe0 (.bin .mul (.lit 0x20) (.var 0)), .var 1, plus 0x140 nothingHeadAt,
      plus 0x160 (.bin .add nothingHeadAt (.var 3)), .lit 0, plus 0xe0 (.bin .add (.bin .mul (.lit 0x20) (.var 0)) (.var 2)),
      .lit 0xa0, .lit 0x420, .var 4]
    [(plus 0x160 (.bin .add nothingHeadAt (.var 3)), .word (.lit 0)),
      (plus 0x140 (.bin .add nothingHeadAt (.var 3)), .word (.lit 0)),
      (plus 0x120 nothingHeadAt, .word (plus 0x20 (.bin .add (.bin .mul (.lit 0x20) (.var 0)) (.var 3)))),
      (slot, .word (.lit 0x60)), (.lit 0x60, .word (.lit 0)), before]

/-- All results are encoded. The output is return data number 2, and it starts at `0x60 + v3`. Variable 0 is the number of
results, and 4 the selector. -/
def encodedHead : Head where
  pc := 0x4921
  stack := [.var 0, .var 1, .var 0, .var 2, plus 0x60 (.bin .add (.var 3) (.rsize 2)), .lit 0, plus 0x60 (.var 3), .lit 0xa0,
    .lit 0x420, .var 4]
  facts := [notAbove (2 ^ 140) (.var 3)]
  cells := [(plus 0x60 (.var 3), .data (.ret 2) (.lit 0) (.rsize 2)), (.lit 0x40, .word (plus 0x60 (.var 3)))]
  nw := 5
  nb := 3

def encodedTurn : Tree := .stop [.src (.ret 2) (.lit 0) (.rsize 2)]

/-! ## Two ways to look at the loops -/

/-- What the executor may use when the calls and the replies are small. -/
abbrev fillFacts : Facts := [notAbove 8192 (.var 0)]

abbrev callFacts : Facts := [notAbove 256 (.var 0), notAbove 171712 (.var 4), notAbove 65536 length]

abbrev calledFacts : Facts := [notAbove 256 (.var 0), notAbove 171712 (.var 3)]

abbrev resultFacts : Facts :=
  [notAbove 256 (.var 0), notAbove 65536 (.rsize 2), notAbove 171712 (.var 2), notAbove 171712 output,
    notAbove 262000 resultTail]

abbrev nothingFacts : Facts :=
  [notAbove 256 (.var 0), notAbove 171712 (.bin .add (.bin .mul (.lit 0x20) (.var 0)) (.var 2)),
    notAbove 262000 (.bin .add nothingHeadAt (.var 3))]

abbrev encodedFacts : Facts := [notAbove 171712 (.var 3), notAbove 90000 (.rsize 2)]

def bounds (h : Head) : Facts :=
  bif Nat.beq h.pc 0x2f33 then fillFacts else
  bif Nat.beq h.pc 0x2f4d then (bif Nat.beq h.nw 5 then callFacts else calledFacts) else
  bif Nat.beq h.nb 2 then nothingFacts else
  bif Nat.beq h.nw 6 then resultFacts else encodedFacts

/-- The way that counts the gas. A turn costs at most 100 gas in the first loop, 28,000 in the second one, and 6,500 in the
last one. -/
def counting : Way where
  p := paced (2 ^ 19) (2 ^ 19)
  more := bounds
  since := 1
  top := 380000
  counts := true
  price pc := bif Nat.beq pc 0x2f33 then 100 else bif Nat.beq pc 0x2f4d then 28000 else 6500

/-- With `b`, the gas is counted. Else the gas and the sizes may be any. -/
def way (b : Bool) : Way := bif b then counting else .any anySize

theorem way_reply : ∀ b, 2 ^ 138 ≤ (way b).p.L.reply
  | true => Nat.le_refl _
  | false => Nat.le_refl _

theorem way_more {M : Spec.Msg} {e : Env} {h : Head} : ∀ {b}, (b = true → (bounds h).Hold M e) → ((way b).more h).Hold M e
  | true, hold => hold rfl
  | false, _ => fun _ h => nomatch h

/-! ## The executor finds these trees -/

theorem dests : ∀ b, Head.dests (way b).p places = true
  | true => by decide +kernel
  | false => by decide +kernel

set_option maxRecDepth 100000 in
theorem start_is : ∀ b, (explore (way b).p (fun s => places.any fun pc => Nat.beq pc s.pc) STEPS
    { facts := known 0xac9650d8 }).bind (Head.arrive places none) = start
  | true => Tree.eq_of_same (by decide +kernel)
  | false => Tree.eq_of_same (by decide +kernel)

set_option maxRecDepth 100000 in
theorem fillTurn_is : ∀ b, (way b).tree places STEPS fillHead = fillTurn
  | true => Tree.eq_of_same (by decide +kernel)
  | false => Tree.eq_of_same (by decide +kernel)

set_option maxRecDepth 100000 in
theorem callTurn_is : ∀ b, (way b).tree places STEPS callHead = callTurn b
  | true => Tree.eq_of_same (by decide +kernel)
  | false => Tree.eq_of_same (by decide +kernel)

set_option maxRecDepth 100000 in
theorem calledTurn_is : ∀ b, (way b).tree places STEPS calledHead = calledTurn
  | true => Tree.eq_of_same (by decide +kernel)
  | false => Tree.eq_of_same (by decide +kernel)

set_option maxRecDepth 100000 in
theorem resultTurn_is : ∀ b, (way b).tree places STEPS resultHead = resultTurn
  | true => Tree.eq_of_same (by decide +kernel)
  | false => Tree.eq_of_same (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nothingTurn_is : ∀ b, (way b).tree places STEPS nothingHead = nothingTurn
  | true => Tree.eq_of_same (by decide +kernel)
  | false => Tree.eq_of_same (by decide +kernel)

set_option maxRecDepth 100000 in
theorem encodedTurn_is : ∀ b, (way b).tree places STEPS encodedHead = encodedTurn
  | true => Tree.eq_of_same (by decide +kernel)
  | false => Tree.eq_of_same (by decide +kernel)

/-! ## The gas of the turns -/

/-- Up to the first head, the code uses less than 1,000 gas. -/
theorem start_cheap : (explore counting.p (fun s => places.any fun pc => Nat.beq pc s.pc) STEPS
    { facts := known 0xac9650d8 }).cuts (Way.within 1000 counting.top) = true := by decide +kernel

/-- Each of these heads costs no more than the price of its place. -/
def Cheap (b : Bool) (h : Head) : Prop := (way b).counts = true → (way b).cheap places STEPS h = true

theorem fill_cheap : ∀ b, Cheap b fillHead
  | true => fun _ => by decide +kernel
  | false => fun h => nomatch h

theorem call_cheap : ∀ b, Cheap b callHead
  | true => fun _ => by decide +kernel
  | false => fun h => nomatch h

theorem called_cheap : ∀ b, Cheap b calledHead
  | true => fun _ => by decide +kernel
  | false => fun h => nomatch h

theorem result_cheap : ∀ b, Cheap b resultHead
  | true => fun _ => by decide +kernel
  | false => fun h => nomatch h

theorem nothing_cheap : ∀ b, Cheap b nothingHead
  | true => fun _ => by decide +kernel
  | false => fun h => nomatch h

theorem encoded_cheap : ∀ b, Cheap b encodedHead
  | true => fun _ => by decide +kernel
  | false => fun h => nomatch h

end AaveV3EthereumVerify.Proofs.Pool.Batch
