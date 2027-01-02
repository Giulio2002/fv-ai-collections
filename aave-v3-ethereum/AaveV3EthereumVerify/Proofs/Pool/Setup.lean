import AaveV3EthereumVerify.Proofs.Pool.Program
import AaveV3EthereumVerify.Proofs.Sym.Same
import AaveV3EthereumVerify.Spec.AavePoolEthImpl

/-!
# The functions of the implementation, for the executor (`AaveV3EthereumVerify.Proofs.Pool.Setup`)

`Fn` holds all that one function of the implementation does: a tree from the start of the message, and one more
tree for each of its loops. `Fn.Is` says that this is what the executor finds. The files `Trees*.lean` write the
trees down, in the words that this file defines.
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Proofs.Sym

/-! ## Words -/

/-- The word of the calldata at byte `i`. -/
abbrev cd (i : Nat) : W := .cdload (.lit i)

/-- The selector. -/
abbrev sel : W := .bin .shr (.lit 224) (cd 0)

abbrev caller : W := .env .caller

/-- The account that the code runs on. -/
abbrev this : W := .env .address

/-- The size of the calldata. -/
abbrev size : W := .env .calldatasize

/-- The size of the calldata without the selector. -/
abbrev argBytes : W := .bin .add (.lit 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc) size

abbrev plus (n : Nat) (a : W) : W := .bin .add (.lit n) a

/-- The low bits of a word, with the mask on the left. -/
abbrev low (mask : Nat) (a : W) : W := .bin .and (.lit mask) a

/-- The low bits of a word, with the mask on the right. -/
abbrev low' (a : W) (mask : Nat) : W := .bin .and a (.lit mask)

/-- 160 bits, for an address. -/
abbrev B160 : Nat := 0xffffffffffffffffffffffffffffffffffffffff

/-- The word is no larger than the mask. -/
abbrev fits (a : W) (mask : Nat) : W := .bin .eq a (.bin .and a (.lit mask))

/-- 0 for 0, and 1 for any other word. -/
abbrev flag (a : W) : W := .un .iszero (.un .iszero a)

/-- The word is 0 or 1. -/
abbrev isBool (a : W) : W := .bin .eq a (flag a)

/-- The slot of the reentrancy flag `G`. -/
abbrev G : W := .lit 0x9b779b17422d0df92223018b32b4d1fa46e071723d6817e2486d003becc55f00

/-! ## Trees -/

/-- The run reverts without data. -/
abbrev nothing : Tree := .revert []

/-- The run reverts with the data of the last call. -/
abbrev passOn (k : Nat) : Tree := .revert [.src (.ret k) (.lit 0) (.rsize k)]

/-- The first 4 bytes of a word: a selector, or the name of an error. -/
abbrev head (n : Nat) : Piece := .part (.lit (n * 2 ^ 224)) 0 4

/-- The run reverts with an error without arguments. -/
abbrev error (n : Nat) : Tree := .revert [head n]

/-- The run goes on only if the condition is met. -/
abbrev need (cond : W) (next : Tree) : Tree := .branch cond next nothing

/-- The run goes on only if the condition is not met. -/
abbrev refuse (cond : W) (next : Tree) : Tree := .branch cond nothing next

/-! ## Functions -/

/-- The limits for the statements about messages of any size. -/
def anySize : Par := { pr := prog, L := ⟨2 ^ 255 - 1, 2 ^ 138, none⟩, A := 2 ^ 600, B := 2 ^ 600, loose := true }

/-- More steps than any path of the code has between two loops. -/
@[irreducible] def STEPS : Nat := 6000

/-- What one function does. -/
structure Fn where
  selector : Nat
  /-- All that it does from the start of the message, up to its loops. -/
  tree : Tree
  /-- The heads of its loops, and all that it does from there up to the next head. -/
  loops : List (Place × Tree) := []

def Fn.places (f : Fn) : List Place := f.loops.map (·.1)

/-- The facts of a message without ether that has the selector `k`. -/
def known (k : Nat) : Facts :=
  [(.bin .eq (.lit k) sel, true), (.bin .lt size (.lit 4), false), (.env .callvalue, false)]

/-- The executor stops at the heads of the loops. -/
def Fn.stops (f : Fn) (s : SFrame) : Bool := f.places.any fun h => Nat.beq h.pc s.pc

/-- The executor finds this. -/
structure Fn.Is (f : Fn) : Prop where
  dests : Place.dests anySize f.places = true
  tree : (explore anySize f.stops STEPS { facts := known f.selector }).bind (Place.arrive f.places none) = f.tree
  loops : ∀ x ∈ f.loops, Place.tree anySize f.places STEPS x.1 = x.2

/-- Runs the executor, and compares. -/
def Fn.test (f : Fn) : Bool :=
  Place.dests anySize f.places &&
    (((explore anySize f.stops STEPS { facts := known f.selector }).bind (Place.arrive f.places none)).same f.tree &&
      f.loops.all fun x => (Place.tree anySize f.places STEPS x.1).same x.2)

theorem Fn.is_of_test {f : Fn} (h : f.test = true) : f.Is := by
  unfold Fn.test at h
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1, Tree.eq_of_same h.2.1, fun x hx => Tree.eq_of_same (h.2.2 x hx)⟩

end AaveV3EthereumVerify.Proofs.Pool
