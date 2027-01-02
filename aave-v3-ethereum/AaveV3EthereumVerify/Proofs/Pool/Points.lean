import AaveV3EthereumVerify.Proofs.Pool.Cases
import AaveV3EthereumVerify.Proofs.Sym.Kept

/-!
# The loops that build an input (`AaveV3EthereumVerify.Proofs.Pool.Points`)

`mintToTreasury` and `flashLoan` write the input of their library piece by piece, and copy arrays into it in loops. The
trees in `Trees/` forget the memory at the head of each loop, so they do not know this input. The points here keep the
words that come before the arrays, and in `mintToTreasury` also the elements that are already copied.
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

variable {M : Msg}

/-- The fact that the word is at most `n`. -/
abbrev notAbove (n : Nat) (a : W) : W × Bool := (.bin .gt a (.lit n), false)

/-- The fact that the word is at least `n`. -/
abbrev notBelow (n : Nat) (a : W) : W × Bool := (.bin .lt a (.lit n), false)

/-- The word of memory that starts with the selector `n`. -/
abbrev selectorWord (n : Nat) : Chunk := .word (.lit (n * 2 ^ 224))

/-! ## `mintToTreasury(address[])` -/

/-- The loop at `0x5149`. Variable 1 is the address of the next element in the input, which starts at `0x80`, and
variable 5 is the number of elements. The elements before it are from `0xe4` on. -/
def mintPoints : List Point := [{
  pc := 0x5149
  stack := [.var 0, .var 1, .var 2, .lit 0, .lit 0x84, .var 5, .var 6, .lit 0x34, .lit 0x1de1, .lit 0x48c2ca8c,
    .lit 0xd70593841c57cbaa04957cc3eace95708e48853b, .var 11, .var 12, .lit 0x40c, .var 14]
  facts := [notBelow 0xe4 (.var 1), notAbove (2 ^ 140) (.var 1)]
  ranges := [(.lit 0xe4, plus (2 ^ 256 - 0xe4) (.var 1))]
  cells := [(.lit 0xc4, .word (.var 5)), (.lit 0xa4, .word (.lit 0x40)), (.lit 0x84, .word (.lit 0x34)),
    (.lit 0x80, selectorWord 0x48c2ca8c), (.lit 0x40, .word (.lit 0x80))] }]

/-! ## `flashLoan(address,address[],uint256[],uint256[],address,bytes,uint16)` -/

/-- The start of the input of `executeFlashLoan` at the address `b`, with the slot of the configuration of the user. -/
def flashCells (b slot : W) : Mem :=
  [(plus 0xa4 b, .word (low B160 (low B160 caller))), (plus 0x84 b, .word (.lit 0xa0)), (plus 0x64 b, .word slot),
    (plus 0x44 b, .word (.lit 0x37)), (plus 0x24 b, .word (.lit 0x36)), (plus 4 b, .word (.lit 0x34)),
    (b, selectorWord 0x2e7263ea), (.lit 0x40, .word b)]

/-- The input starts at `b`, and its arrays are filled up to `0x264 + b + g`. Neither is so large that a sum of them
overflows. -/
def flashFacts (b g : W) : Facts := [notBelow 0x2a0 b, notAbove (2 ^ 140) b, notAbove (2 ^ 140) g]

/-- The rest of the stack: the library, the return address, and the arguments, from variable `i` on. -/
def flashRest (i : Nat) : List W :=
  [.lit 0x37, .lit 0x36, .lit 0x34, .lit 0x2eb2, .lit 0x2e7263ea, .lit 0xc27a4d7ac0623b129919786d88714ef16132beae,
    .lit 0x80] ++ (List.range 11).map (fun j => .var (i + j)) ++ [.lit 0x40c, .var (i + 12)]

/-- The loop at `0x529f`, which copies the amounts and then the modes. `back` is its return address. Variable 33 is the
address `b` of the input, and variable 34 is `g`. -/
def flashPoint (back : Nat) : Point where
  pc := 0x529f
  stack := [.var 0, .var 1, .var 2, .lit 0, .var 4, plus 0x264 (.bin .add (.var 33) (.var 34)), .lit back, .var 7, .var 8,
    .lit 0, plus 4 (.var 33), .lit 0x80, .var 12] ++ flashRest 20
  more := [.bin .sub (.var 10) (.lit 4), .bin .sub (.bin .sub (.var 5) (.var 10)) (.lit 0x260)]
  facts := flashFacts (.var 33) (.var 34)
  cells := flashCells (.var 33) (.var 12)

/-- The loop at `0x525c`, which copies the assets, and the two that come after it. In the first one variable 32 is `b`, and
variable 33 is `g`. -/
def flashPoints : List Point := [{
  pc := 0x525c
  stack := [.var 0, .var 1, .var 2, .lit 0, .lit 0x220, plus 0x264 (.bin .add (.var 32) (.var 33)), .lit 0x5326, .lit 0x220,
    .lit 0, plus 4 (.var 32), .lit 0x80, .var 11] ++ flashRest 19
  more := [.bin .sub (.var 9) (.lit 4), .bin .sub (.bin .sub (.var 5) (.var 9)) (.lit 0x260)]
  facts := flashFacts (.var 32) (.var 33)
  cells := flashCells (.var 32) (.var 11) }, flashPoint 0x5344, flashPoint 0x5363]

/-! ## Statements about one function with such loops -/

/-- The tests of a plan on the function with the selector `k`, when its loops keep what these points say. -/
def pointTest (k : Nat) (hs : List Point) (plan : Plan) : Bool :=
  (Point.dests anySize hs && Point.plain hs) &&
    (((explore anySize (fun s => hs.any fun h => Nat.beq h.pc s.pc) STEPS { facts := known k }).bind
        (Point.arrive anySize.L hs none)).follow anySize.L plan (fun _ _ => true) (.start (known k) none) &&
      hs.all fun h => (Point.tree anySize hs STEPS h).follow anySize.L plan (fun _ _ => true) { facts := known k })

/-- Every run of a message with this selector meets the goal, if the tests pass. -/
theorem good_of_points {S : Setting} {Q : Goal} {plan : Plan} {entry : TransactionState} {entrySubstate : Substate}
    {k : Nat} {hs : List Point} (small : k < 2 ^ 256) (call : CallOf CODE M) (free : M.value = 0)
    (has : HasSelector M.calldata k) (fits : plan.Fits S Q M entrySubstate.logs)
    (start : S.start = .of entry M.currentTarget) (inv : S.inv [])
    (sent : ∀ s, (World.of entry M.currentTarget).Is M.currentTarget s → Q.sent [] s) (test : pointTest k hs plan = true)
    {calls : List OutCall} {last : Frame} {runChild : MessageRunner F Nat M.gas}
    (path : Path runChild (firstFrame M entry entrySubstate) calls last)
    (real : ∀ oc ∈ calls, RealCall anySize.L oc := by real_calls) :
    Good anySize M Q calls last := by
  unfold pointTest at test
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at test
  exact Point.good_of_check (fits_of call) (holds_of call) (by decide) (by decide +kernel) test.1.1 test.1.2
    (fun e _ => known_hold small call free has) fits start inv sent test.2.1 test.2.2 path real

end AaveV3EthereumVerify.Proofs.Pool
