import AaveV3EthereumVerify.Proofs.Pool.Points

/-!
# What the loops of `flashLoan` do (`AaveV3EthereumVerify.Proofs.Pool.Trees.Loans`)

Before the loops, the code copies the three arrays and the `bytes` of its caller from the calldata to memory. The loops
then copy the arrays into the input of the library, word by word. The points here know where all of this lies, and name
it as ranges, so the trees give the whole input of the library.

A word of the stack is a variable. The stack of the second and the third loop has one word more than that of the first
one: this is `i`, which is 0 for the first loop and 1 for the others.
-/

namespace AaveV3EthereumVerify.Proofs.Pool.Loan

open EthLib.Execution.Evm.Logic
open AaveV3EthereumVerify.Proofs.Sym

/-! ## Words -/

abbrev times32 (a : W) : W := .bin .mul (.lit 0x20) a

/-- The bytes of the elements of the three arrays: the assets, the amounts, and the modes. -/
abbrev n1 (i : Nat) : W := times32 (.var (27 + i))
abbrev n2 (i : Nat) : W := times32 (.var (25 + i))
abbrev n3 (i : Nat) : W := times32 (.var (23 + i))

/-- And their sums, with the `bytes` at last. -/
abbrev s2 (i : Nat) : W := .bin .add (n2 i) (n1 i)
abbrev s3 (i : Nat) : W := .bin .add (n3 i) (s2 i)
abbrev s4 (i : Nat) : W := .bin .add (s3 i) (times32 (.bin .div (plus 0x1f (.var (20 + i))) (.lit 0x20)))

/-- The address `n` bytes after the start of the input. -/
abbrev input (i n : Nat) : W := plus (0x2a0 + n) (.bin .add (s4 i) (.var (32 + i)))

/-- The address `n` bytes after the last word of the array that the loop writes. -/
abbrev written (i n : Nat) : W := plus (0x4e4 + n) (.bin .add (.bin .add (s4 i) (.var (32 + i))) (.var (33 + i)))

/-! ## Points -/

/-- The copies that the decoder made, each one after the word with its length. -/
abbrev assets (i : Nat) : W × W := (.lit 0x240, n1 i)
abbrev amounts (i : Nat) : W × W := (plus 0x260 (n1 i), n2 i)
abbrev modes (i : Nat) : W × W := (plus 0x280 (s2 i), n3 i)
abbrev params (i : Nat) : W × W := (plus 0x2a0 (s3 i), .var (20 + i))

/-- The premium, the answer of the `ACLManager`, and what the loops have written. -/
abbrev others (i : Nat) : List (W × W) :=
  [(.lit 0x1a0, .lit 0x20), (.lit 0x200, .lit 0x20), (input i 0x244, plus 0x20 (.var (33 + i)))]

/-- The start of the input, and the struct at `0xe0` that the code keeps its arguments in. -/
def cells (i : Nat) : Mem :=
  [(input i 0xe4, .word (.lit 0x1a0)), (input i 0xc4, .word (low B160 (low B160 (cd 4)))),
    (input i 0xa4, .word (low B160 (low B160 caller))), (input i 0x84, .word (.lit 0xa0)),
    (input i 0x64, .word (.var (11 + i))), (input i 0x44, .word (.lit 0x37)), (input i 0x24, .word (.lit 0x36)),
    (input i 4, .word (.lit 0x34)), (input i 0, selectorWord 0x2e7263ea), (.lit 0x40, .word (input i 0)),
    (.lit 0x1e0, .word this), (.lit 0x1c0, .word (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e)),
    (.lit 0x180, .word (low' (cd 0xc4) 0xffff)), (.lit 0x160, .word (plus 0x280 (s3 i))),
    (plus 0x280 (s3 i), .word (.var (20 + i))), (.lit 0x140, .word (low' (cd 0x84) B160)),
    (.lit 0x120, .word (.lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb)), (.lit 0x100, .word (plus 0x260 (s2 i))),
    (plus 0x260 (s2 i), .word (.var (23 + i))), (.lit 0xe0, .word (plus 0x240 (n1 i))),
    (plus 0x240 (n1 i), .word (.var (25 + i)))]

/-- The lengths are below `2 ^ 64`, as the decoder checks. The free memory starts less than `2 ^ 140` bytes after the
copies, and the loops have written less than `2 ^ 140` bytes, or the gas would not do. -/
def facts (i : Nat) : Facts :=
  [notAbove (2 ^ 64 - 1) (.var (20 + i)), notAbove (2 ^ 64 - 1) (.var (23 + i)), notAbove (2 ^ 64 - 1) (.var (25 + i)),
    notAbove (2 ^ 64 - 1) (.var (27 + i)), notAbove (2 ^ 140) (.var (32 + i)), notAbove (2 ^ 140) (.var (33 + i))]

/-- The next element lies in the array `r`, whose length is variable `n`, if the loop goes on. -/
def inArray (n : Nat) (r : W × W) : Facts :=
  [(.bin .lt (.var 1) r.1, false),
    (.bin .and (.bin .lt (.var 0) (.var n)) (.bin .gt (plus 0x20 (.var 1)) (W.add' r.1 r.2)), false)]

/-- What is below the variable of the slot on the stack. -/
abbrev below (i : Nat) : List W := [.lit 0x80, .var (11 + i)] ++ flashRest (19 + i)

/-- The two variables that are not on the stack: from the copies to the free memory, and what the loops have written. -/
def more (i : Nat) : List W :=
  [.bin .sub (.bin .sub (.var (9 + i)) (.lit 0x2a4)) (s4 i), .bin .sub (.bin .sub (.var 5) (.var (9 + i))) (.lit 0x260)]

/-- The loop at `0x525c`, which copies the assets. Variable 0 counts the elements, and variable 1 is the address of the
next one. -/
def point1 : Point where
  pc := 0x525c
  stack := [.var 0, .var 1, .var 27, .lit 0, .lit 0x220, written 0 0x20, .lit 0x5326, .lit 0x220, .lit 0, input 0 4] ++ below 0
  more := more 0
  facts := facts 0
  given := inArray 27 (assets 0)
  ranges := [assets 0, amounts 0, modes 0, params 0] ++ others 0
  cells := cells 0

/-- The loop at `0x529f`, when it copies the amounts. -/
def point2 : Point where
  pc := 0x529f
  stack := [.var 0, .var 1, .var 26, .lit 0, plus 0x240 (n1 1), written 1 0x20, .lit 0x5344, plus 0x240 (n1 1), .var 8,
    .lit 0, input 1 4] ++ below 1
  more := more 1
  facts := facts 1
  given := inArray 26 (amounts 1)
  ranges := [amounts 1, assets 1, modes 1, params 1, (input 1 0x104, .lit 0x20)] ++ others 1
  cells := cells 1

/-- The same loop, when it copies the modes. -/
def point3 : Point where
  pc := 0x529f
  stack := [.var 0, .var 1, .var 24, .lit 0, plus 0x260 (s2 1), written 1 0x20, .lit 0x5363, plus 0x260 (s2 1), .var 8,
    .lit 0, input 1 4] ++ below 1
  more := more 1
  facts := facts 1
  given := inArray 24 (modes 1)
  ranges := [modes 1, assets 1, amounts 1, params 1, (input 1 0x104, .lit 0x20), (input 1 0x124, .lit 0x20)] ++ others 1
  cells := cells 1

def points : List Point := [point1, point2, point3]

/-! ## Trees -/

/-- All of the range `j` of the point, which has `n` bytes. -/
abbrev whole (j : Nat) (n : W) : Piece := .src (.ret j) (.lit 0) n

/-- What the stack keeps at the end, with the two variables of `more`, when one more word is written. -/
abbrev same (i : Nat) : List W := below i ++ [.var (32 + i), plus 0x20 (.var (33 + i))]

/-- From the first loop: the next asset, or the length of the amounts. -/
def turn1 : Tree :=
  .branch (.bin .lt (.var 0) (.var 27)) (
    .cut {
      pc := 0
      stack := [plus 1 (.var 0), plus 0x20 (.var 1), .var 27, .lit 0, .lit 0x220, written 0 0x40, .lit 0x5326,
        .lit 0x220, .lit 0, input 0 4] ++ same 0
      out := [[whole 2 (n1 0)], [whole 3 (n2 0)], [whole 4 (n3 0)], [whole 5 (.var 20)], [whole 6 (.lit 0x20)],
        [whole 7 (.lit 0x20)], [whole 8 (plus 0x20 (.var 33)),
          .word (low B160 (.rload 2 (plus (2 ^ 256 - 0x240) (.var 1))))]] }) <|
  .cut {
    pc := 1
    stack := [.lit 0, plus 0x260 (n1 0), .var 25, .lit 0, plus 0x240 (n1 0), written 0 0x40, .lit 0x5344,
      plus 0x240 (n1 0), written 0 0x20, .lit 0, input 0 4] ++ same 0
    out := [[whole 3 (n2 0)], [whole 2 (n1 0)], [whole 4 (n3 0)], [whole 5 (.var 20)], [.word (plus 0x1c0 (.var 33))],
      [whole 6 (.lit 0x20)], [whole 7 (.lit 0x20)], [whole 8 (plus 0x20 (.var 33)), .word (.var 25)]] }

/-- From the second loop: the next amount, or the length of the modes. -/
def turn2 : Tree :=
  .branch (.bin .lt (.var 0) (.var 26)) (
    .cut {
      pc := 1
      stack := [plus 1 (.var 0), plus 0x20 (.var 1), .var 26, .lit 0, plus 0x240 (n1 1), written 1 0x40, .lit 0x5344,
        plus 0x240 (n1 1), .var 8, .lit 0, input 1 4] ++ same 1
      out := [[whole 2 (n2 1)], [whole 3 (n1 1)], [whole 4 (n3 1)], [whole 5 (.var 21)], [whole 6 (.lit 0x20)],
        [whole 7 (.lit 0x20)], [whole 8 (.lit 0x20)], [whole 9 (plus 0x20 (.var 34)),
          .word (.rload 2 (.bin .sub (.var 1) (plus 0x260 (n1 1))))]] }) <|
  .cut {
    pc := 2
    stack := [.lit 0, plus 0x280 (s2 1), .var 24, .lit 0, plus 0x260 (s2 1), written 1 0x40, .lit 0x5363,
      plus 0x260 (s2 1), written 1 0x20, .lit 0, input 1 4] ++ same 1
    out := [[whole 4 (n3 1)], [whole 3 (n1 1)], [whole 2 (n2 1)], [whole 5 (.var 21)], [whole 6 (.lit 0x20)],
      [.word (plus 0x1c0 (.var 34))], [whole 7 (.lit 0x20)], [whole 8 (.lit 0x20)], [whole 9 (plus 0x20 (.var 34)),
        .word (.var 24)]] }

/-- The input of the library, when all three arrays are copied. -/
def loanInput : List Piece :=
  [head 0x2e7263ea, .word (.lit 0x34), .word (.lit 0x36), .word (.lit 0x37), .word (.var 12), .word (.lit 0xa0),
    .word (low B160 (low B160 caller)), .word (low B160 (low B160 (cd 4))), .word (.lit 0x1a0), whole 6 (.lit 0x20),
    whole 7 (.lit 0x20), .word (.lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb), .word (low B160 (low' (cd 0x84) B160)),
    .word (plus 0x1c0 (.var 34)), .word (low 0xffff (low' (cd 0xc4) 0xffff)), .word (.rload 8 (.lit 0)),
    .word (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e), .word (low' this B160), .word (flag (.rload 9 (.lit 0))),
    whole 10 (plus 0x20 (.var 34)), .word (.var 21), whole 5 (.var 21), .zeros (.bin .sub (.bin .and (plus 0x1f (.var 21))
      (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) (.var 21))]

/-- From the third loop: the next mode, or the library and the end. -/
def turn3 : Tree :=
  .branch (.bin .lt (.var 0) (.var 24)) (
    .cut {
      pc := 2
      stack := [plus 1 (.var 0), plus 0x20 (.var 1), .var 24, .lit 0, plus 0x260 (s2 1), written 1 0x40, .lit 0x5363,
        plus 0x260 (s2 1), .var 8, .lit 0, input 1 4] ++ same 1
      out := [[whole 2 (n3 1)], [whole 3 (n1 1)], [whole 4 (n2 1)], [whole 5 (.var 21)], [whole 6 (.lit 0x20)],
        [whole 7 (.lit 0x20)], [whole 8 (.lit 0x20)], [whole 9 (.lit 0x20)], [whole 10 (plus 0x20 (.var 34)),
          .word (.rload 2 (.bin .sub (.var 1) (plus 0x280 (s2 1))))]] }) <|
  .read (.codesize (.lit 0xc27a4d7ac0623b129919786d88714ef16132beae)) 36 <|
  need (.var 36) <|
  .call .delegatecall (.lit 0xc27a4d7ac0623b129919786d88714ef16132beae) loanInput 38 11 <|
  .branch (.var 38) (.stop []) <|
  passOn 11

/-- The length of the dynamic argument whose head is at `n`, and the address of its content. -/
abbrev count (n : Nat) : W := .cdload (plus 4 (cd n))
abbrev content (n : Nat) : W := plus 0x24 (cd n)

/-- The size of the return data number `k`, rounded up to whole words. -/
abbrev room (k : Nat) : W :=
  .bin .and (plus 0x1f (.rsize k)) (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)

/-- The free memory after the two questions. -/
abbrev free : W :=
  .bin .add (.bin .add (.bin .add (.bin .add (times32 (count 0x64)) (.bin .add (times32 (count 0x44)) (times32 (count 0x24))))
    (times32 (.bin .div (plus 0x1f (count 0xa4)) (.lit 0x20)))) (room 0)) (room 1)

/-- From the start to the first loop. -/
def start : Tree :=
  refuse (.bin .slt argBytes (.lit 0xe0)) <|
  need (fits (cd 4) B160) <|
  refuse (.bin .gt (cd 0x24) (.lit 0xffffffffffffffff)) <|
  need (.bin .slt (plus 0x23 (cd 0x24)) size) <|
  refuse (.bin .gt (count 0x24) (.lit 0xffffffffffffffff)) <|
  refuse (.bin .gt (plus 0x24 (.bin .add (cd 0x24) (.bin .shl (.lit 5) (count 0x24)))) size) <|
  refuse (.bin .gt (cd 0x44) (.lit 0xffffffffffffffff)) <|
  need (.bin .slt (plus 0x23 (cd 0x44)) size) <|
  refuse (.bin .gt (count 0x44) (.lit 0xffffffffffffffff)) <|
  refuse (.bin .gt (plus 0x24 (.bin .add (cd 0x44) (.bin .shl (.lit 5) (count 0x44)))) size) <|
  refuse (.bin .gt (cd 0x64) (.lit 0xffffffffffffffff)) <|
  need (.bin .slt (plus 0x23 (cd 0x64)) size) <|
  refuse (.bin .gt (count 0x64) (.lit 0xffffffffffffffff)) <|
  refuse (.bin .gt (plus 0x24 (.bin .add (cd 0x64) (.bin .shl (.lit 5) (count 0x64)))) size) <|
  need (fits (cd 0x84) B160) <|
  refuse (.bin .gt (cd 0xa4) (.lit 0xffffffffffffffff)) <|
  need (.bin .slt (plus 0x23 (cd 0xa4)) size) <|
  refuse (.bin .gt (count 0xa4) (.lit 0xffffffffffffffff)) <|
  refuse (.bin .gt (plus 0x24 (.bin .add (cd 0xa4) (count 0xa4))) size) <|
  need (fits (cd 0xc4) 0xffff) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .read (.sload (.lit 0x3a)) 1 <|
  .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0x707cd716] 3 0 <|
  .branch (.var 3) (
    refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
    need (fits (.rload 0 (.lit 0)) B160) <|
    .call .staticcall (low B160 (.rload 0 (.lit 0))) [head 0xfa50f297, .word (low' caller B160)] 5 1 <|
    .branch (.var 5) (
      refuse (.bin .slt (.rsize 1) (.lit 0x20)) <|
      need (isBool (.rload 1 (.lit 0))) <|
      .cut {
        pc := 0
        stack := [.lit 0, .lit 0x240, count 0x24, .lit 0, .lit 0x220, plus 0x504 free, .lit 0x5326, .lit 0x220, .lit 0,
          plus 0x2a4 free, .lit 0x80, .hash2 (low' (cd 0x84) B160) (.lit 0x35), .lit 0x37, .lit 0x36, .lit 0x34,
          .lit 0x2eb2, .lit 0x2e7263ea, .lit 0xc27a4d7ac0623b129919786d88714ef16132beae, .lit 0x80, cd 0xc4, count 0xa4,
          content 0xa4, cd 0x84, count 0x64, content 0x64, count 0x44, content 0x44, count 0x24, content 0x24, cd 4,
          .lit 0x40c, .bin .shr (.lit 0xe0) (cd 0), .bin .add (room 0) (room 1), .lit 0]
        out := [[.src .calldata (content 0x24) (times32 (count 0x24))],
          [.src .calldata (content 0x44) (times32 (count 0x44))], [.src .calldata (content 0x64) (times32 (count 0x64))],
          [.src .calldata (content 0xa4) (count 0xa4)], [.word (low 0xffffffffffffffffffffffffffffffff (.var 1))],
          [.word (flag (.rload 1 (.lit 0)))], [.word (count 0x24)]] }) <|
    passOn 1) <|
  passOn 0

/-! ## The bytecode -/

theorem dests : Point.dests anySize points = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem start_is : (explore anySize (fun s => points.any fun h => Nat.beq h.pc s.pc) STEPS
    { facts := known 0xab9c4b5d }).bind (Point.arrive anySize.L points none) = start :=
  Tree.eq_of_same (by decide +kernel)

set_option maxRecDepth 100000 in
theorem turn1_is : Point.tree anySize points STEPS point1 = turn1 := Tree.eq_of_same (by decide +kernel)

set_option maxRecDepth 100000 in
theorem turn2_is : Point.tree anySize points STEPS point2 = turn2 := Tree.eq_of_same (by decide +kernel)

set_option maxRecDepth 100000 in
theorem turn3_is : Point.tree anySize points STEPS point3 = turn3 := Tree.eq_of_same (by decide +kernel)

end AaveV3EthereumVerify.Proofs.Pool.Loan
