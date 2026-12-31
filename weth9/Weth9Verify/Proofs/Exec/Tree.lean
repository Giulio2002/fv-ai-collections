import Weth9Verify.Proofs.Exec.Machine

/-!
# The effect tree of WETH9 (`Weth9Verify.Proofs.Exec.Tree`)

All that the pinned code can do, on one page. `exec_eq_tree` has the kernel compute this tree from
the pinned bytes, so the tree is a fact about the bytecode and not a reading of it.

The unknowns are numbered along each path. `v0` is the first word that the path reads.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open Weth9Verify.Spec.Weth9

/-- The selector, as the code computes it. -/
def eSel : E := .bin .and (.lit 0xffffffff) (.bin .div (.cdload 0) (.lit (2 ^ 224)))

/-- Argument `i`. -/
def eWord (i : Nat) : E := .cdload (4 + 32 * i)

/-- Argument `i`, masked to an address. -/
def eAddr (i : Nat) : E := .bin .and (.lit MASK160) (eWord i)

/-- The slot of `balanceOf[a]`. -/
def eBal (a : E) : E := .hash a (.lit 3)

/-- The slot of `allowance[o][s]`. -/
def eAllow (o s : E) : E := .hash s (.hash o (.lit 4))

/-- `balanceOf[caller] += CALLVALUE`, the event `Deposit`, and `STOP`. -/
def depositT : T :=
  .sload 2219 0 (eBal .caller) <|
  .sstore 22116 (eBal .caller) (.bin .add (.var 0) .callvalue) <|
  .log 1448 [.lit TOPIC_DEPOSIT.toNat, .caller] [.callvalue] <|
  .stop 9

/-- A function that is not payable reverts at once if the call brings ether. -/
def noValueT (k : T) : T := .branch 19 .callvalue (.revert 6) k

/-- `approve(guy, wad)` -/
def approveT : T :=
  .sstore 22374 (eAllow .caller (eAddr 0)) (eWord 1) <|
  .log 1833 [.lit TOPIC_APPROVAL.toNat, .caller, eAddr 0] [eWord 1] <|
  .ret 88 [.lit 1]

/-- `totalSupply()` -/
def totalSupplyT : T := .balance 2627 0 (.ret 69 [.var 0])

/-- The debit of `src`, the credit of `dst`, and the event `Transfer`, from unknown `n` on. -/
def moveT (c n : Nat) (src dst wad : E) (out : Nat) : T :=
  .sload c n (eBal src) <|
  .sstore 22116 (eBal src) (.bin .sub (.var n) wad) <|
  .sload 2207 (n + 1) (eBal dst) <|
  .sstore 22116 (eBal dst) (.bin .add (.var (n + 1)) wad) <|
  .log 1834 [.lit TOPIC_TRANSFER.toNat, src, dst] [wad] <|
  .ret out [.lit 1]

/-- The body that `transferFrom` and `transfer` share. -/
def transferT (c : Nat) (src dst wad : E) (out : Nat) : T :=
  .sload c 0 (eBal src) <|
  .branch 25 (.bin .lt (.var 0) wad) (.revert 6) <|
  .branch 43 (.bin .eq src .caller) (moveT 2223 1 src dst wad out) <|
  .sload 2287 1 (eAllow src .caller) <|
  .branch 23 (.bin .eq (.var 1) (.lit (2 ^ 256 - 1))) (moveT 2206 2 src dst wad out) <|
  .sload 2285 2 (eAllow src .caller) <|
  .branch 25 (.bin .lt (.var 2) wad) (.revert 6) <|
  .sload 2295 3 (eAllow src .caller) <|
  .sstore 22116 (eAllow src .caller) (.bin .sub (.var 3) wad) <|
  moveT 2208 4 src dst wad out

/-- `withdraw(wad)` -/
def withdrawT : T :=
  .sload 2245 0 (eBal .caller) <|
  .branch 25 (.bin .lt (.var 0) (eWord 0)) (.revert 6) <|
  .sload 2205 1 (eBal .caller) <|
  .sstore 22116 (eBal .caller) (.bin .sub (.var 1) (eWord 0)) <|
  .call 50069 2 .caller (eWord 0) <|
  .branch 30 (.var 2)
    (.log 1448 [.lit TOPIC_WITHDRAWAL.toNat, .caller] [eWord 0] (.stop 11))
    (.revert 6)

/-- The length of a string whose slot holds the word `w`, as the code decodes it. -/
def eLen (w : E) : E :=
  .bin .div (.bin .and (.bin .sub (.bin .mul (.lit 256) (.un .iszero (.bin .and (.lit 1) w)))
    (.lit 1)) w) (.lit 2)

/-- `name()` and `symbol()`, for a slot with any content. The executor stops at the loops that depend
on the length, at two program points. `Weth9Verify.Proofs.Exec.Quiet` shows that the code only reads
from there on. -/
def stringT (slot long copied ret : Nat) : T :=
  .sload 2122 0 (.lit slot) <|
  .sload 2231 1 (.lit slot) <|
  .branch 59 (eLen (.var 1))
    (.branch 22 (.bin .lt (.lit 31) (eLen (.var 1)))
      (.goto 25 ⟨long, [some 0, some 32, some 128, none, none, some slot, some 96, some ret, none]⟩)
      (.sload 2109 2 (.lit slot)
        (.goto 95 ⟨copied, [none, none, none, none, none, some 96, some ret, none]⟩)))
    (.goto 53 ⟨copied, [none, none, none, none, none, some 96, some ret, none]⟩)

/-- `decimals()` -/
def decimalsT : T := .sload 2125 0 (.lit 2) (.ret 106 [.bin .and (.lit 0xff) (.var 0)])

/-- `balanceOf(owner)` -/
def balanceOfT : T := .sload 2235 0 (eBal (eAddr 0)) (.ret 64 [.var 0])

/-- `allowance(owner, spender)` -/
def allowanceT : T := .sload 2330 0 (eAllow (eAddr 0) (eAddr 1)) (.ret 64 [.var 0])

/-- The dispatcher over the selectors: the first match runs, and no match is a deposit. -/
def dispatchT : Nat → List (Nat × T) → T
  | _, [] => depositT
  | c, (sel, k) :: rest => .branch c (.bin .eq (.lit sel) eSel) k (dispatchT 22 rest)

/-- The eleven functions, in the order in which the dispatcher tries them. -/
def functionsT : List (Nat × T) :=
  [(SEL_NAME.toNat, noValueT (stringT 0 0x0554 0x00d9 0x00cc)),
   (SEL_APPROVE.toNat, noValueT approveT),
   (SEL_TOTAL_SUPPLY.toNat, noValueT totalSupplyT),
   (SEL_TRANSFER_FROM.toNat, noValueT (transferT 2309 (eAddr 0) (eAddr 1) (eWord 2) 90)),
   (SEL_WITHDRAW.toNat, noValueT withdrawT),
   (SEL_DECIMALS.toNat, noValueT decimalsT),
   (SEL_BALANCE_OF.toNat, noValueT balanceOfT),
   (SEL_SYMBOL.toNat, noValueT (stringT 1 0x0ba7 0x0302 0x02f5)),
   (SEL_TRANSFER.toNat, noValueT (transferT 2305 .caller (eAddr 0) (eWord 1) 114)),
   (SEL_DEPOSIT.toNat, depositT),
   (SEL_ALLOWANCE.toNat, noValueT allowanceT)]

/-- All that a call to WETH9 can do. Less than 4 bytes of calldata is a deposit. -/
def TREE : T := .branch 39 (.bin .lt .cdsize (.lit 4)) depositT (dispatchT 45 functionsT)

/-- The kernel computes the tree from the pinned bytes. -/
theorem exec_eq_tree : exec [] 3000 A.start = TREE := by
  decide +kernel

theorem gas_TREE : TREE.gas = 82278 := by
  decide +kernel

end Weth9Verify.Proofs.Exec
