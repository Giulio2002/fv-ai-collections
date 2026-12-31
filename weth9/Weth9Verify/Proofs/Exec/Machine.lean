import Weth9Verify.Proofs.Exec.Expr
import Weth9Verify.Proofs.Exec.Memory

/-!
# A symbolic executor for the pinned code (`Weth9Verify.Proofs.Exec.Machine`)

`astep` is one opcode on a symbolic frame. `exec` runs it, and records only what matters: each read
and write of storage, each log, each call, each open branch, and each halt. The result is an effect
tree `T`, which the kernel can compute from the pinned bytes.

Nothing in this file is trusted. `Weth9Verify.Proofs.Exec.Sound` proves that every real run of the
code follows the tree, whatever its gas is.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open Weth9Verify.Evm
open Weth9Verify.Code.Weth9
open Weth9Verify.Spec.Weth9

/-- A symbolic frame. -/
structure A where
  /-- The program counter. -/
  pc : Nat
  /-- The stack, top first. -/
  stack : List E
  /-- The words of memory. -/
  mem : List E
  /-- The number of unknowns so far. -/
  n : Nat
  /-- The conditions of the branches taken so far: whether each expression is not zero. -/
  facts : List (E × Bool)
  deriving Repr

/-- The result of one opcode. A cost is an upper bound of the gas that the opcode takes. -/
inductive R where
  /-- The executor gives up. -/
  | stuck
  | next (cost : Nat) (a : A)
  /-- An open branch: `yes` if the condition is not zero. -/
  | branch (cost : Nat) (c : E) (yes no : A)
  /-- `SLOAD`. The word becomes the next unknown. -/
  | sload (cost : Nat) (slot : E) (a : A)
  /-- `BALANCE` of the account itself. The word becomes the next unknown. -/
  | balance (cost : Nat) (a : A)
  | sstore (cost : Nat) (slot value : E) (a : A)
  | log (cost : Nat) (topics data : List E) (a : A)
  /-- A payment: `CALL` with empty input and output, and with the gas that Solidity's `transfer`
  passes on. The success flag becomes the next unknown. -/
  | call (cost : Nat) (dst value : E) (a : A)
  | stop
  | ret (cost : Nat) (data : List E)
  | revert (cost : Nat)
  deriving Repr

/-- The jump destinations of the code. `Sound` proves that they are valid. -/
def DESTS : List Nat :=
  [0x00af, 0x00b7, 0x00b9, 0x00c4, 0x00cc, 0x00f1, 0x010c, 0x0139, 0x0147, 0x0152, 0x0187, 0x01a1,
   0x01ac, 0x01b4, 0x01ca, 0x01d5, 0x0229, 0x0243, 0x024e, 0x0264, 0x0266, 0x0271, 0x0279, 0x0295,
   0x02a0, 0x02cc, 0x02e2, 0x02ed, 0x02f5, 0x031a, 0x0335, 0x0362, 0x0370, 0x037b, 0x03b0, 0x03ca,
   0x03d2, 0x03d4, 0x03df, 0x042a, 0x0440, 0x04dd, 0x0548, 0x0556, 0x0573, 0x057b, 0x066d, 0x068c,
   0x06dc, 0x07b4, 0x0844, 0x08cf, 0x09d9, 0x0a27, 0x0ab4, 0x0b05, 0x0b18, 0x0b30, 0x0b9b, 0x0ba9,
   0x0bc6, 0x0bce, 0x0bdb, 0x0be3]

/-- The immediate of the `PUSHk` at `pc`. -/
def pushLit (pc k : Nat) : Nat := CODE_NAT >>> (8 * (CODE_SIZE - 1 - (pc + k))) % 256 ^ k

/-- The operations on two words, with their price. -/
def binOf : Op → Option (BinOp × Nat)
  | .add => some (.add, 3)
  | .mul => some (.mul, 5)
  | .sub => some (.sub, 3)
  | .div => some (.div, 5)
  | .lt => some (.lt, 3)
  | .gt => some (.gt, 3)
  | .eq => some (.eq, 3)
  | .and => some (.and, 3)
  | .or => some (.or, 3)
  | _ => none

/-- The operations on one word, which all cost 3. -/
def unOf : Op → Option UnOp
  | .iszero => some .iszero
  | .not => some .not
  | _ => none

/-- The opcodes that read a word of the message, which all cost 2. -/
def readOf : Op → Option E
  | .caller => some .caller
  | .address => some .self
  | .callvalue => some .callvalue
  | .calldatasize => some .cdsize
  | _ => none

/-- A range of memory in whole words: its first word and its number of words. -/
def wordsOf (start size : Nat) : Option (Nat × Nat) :=
  if start % 32 = 0 ∧ size % 32 = 0 ∧ start < 2 ^ 32 ∧ size < 2 ^ 32 then
    some (start / 32, size / 32)
  else none

/-- One opcode at `a.pc`. `K` lists slots whose content is known, for code that never writes. -/
def aop (K : List (Nat × Nat)) (a : A) (op : Op) : R :=
  match binOf op with
  | some (f, cost) =>
    match a.stack with
    | x :: y :: s => .next cost { a with pc := a.pc + 1, stack := mkBin f x y :: s }
    | _ => .stuck
  | none =>
  match unOf op with
  | some f =>
    match a.stack with
    | x :: s => .next 3 { a with pc := a.pc + 1, stack := mkUn f x :: s }
    | _ => .stuck
  | none =>
  match readOf op with
  | some e => .next 2 { a with pc := a.pc + 1, stack := e :: a.stack }
  | none =>
  match op with
  | .stop => .stop
  | .jumpdest => .next 1 { a with pc := a.pc + 1 }
  | .pop =>
    match a.stack with
    | _ :: s => .next 2 { a with pc := a.pc + 1, stack := s }
    | _ => .stuck
  | .push k =>
    if k.val = 0 ∨ CODE_SIZE ≤ a.pc + k.val then .stuck
    else .next 3 { a with pc := a.pc + (1 + k.val), stack := .lit (pushLit a.pc k.val) :: a.stack }
  | .dup k =>
    match a.stack[k.val]? with
    | some x => .next 3 { a with pc := a.pc + 1, stack := x :: a.stack }
    | none => .stuck
  | .swap k =>
    match a.stack with
    | top :: rest =>
      match rest[k.val]? with
      | some x => .next 3 { a with pc := a.pc + 1, stack := x :: rest.set k.val top }
      | none => .stuck
    | _ => .stuck
  | .exp =>
    match a.stack with
    | .lit x :: .lit y :: s =>
      .next (10 + 50 * exponentBytes (BitVec.ofNat 256 y))
        { a with pc := a.pc + 1, stack := mkBin .exp (.lit x) (.lit y) :: s }
    | _ => .stuck
  | .calldataload =>
    match a.stack with
    | .lit o :: s => .next 3 { a with pc := a.pc + 1, stack := .cdload o :: s }
    | _ => .stuck
  | .mload =>
    match a.stack with
    | .lit o :: s =>
      match wordsOf o 32 with
      | some (i, _) =>
        match (grow (.lit 0) a.mem i 1)[i]? with
        | some x =>
          .next (3 + growCost a.mem.length i 1)
            { a with pc := a.pc + 1, stack := x :: s, mem := grow (.lit 0) a.mem i 1 }
        | none => .stuck
      | none => .stuck
    | _ => .stuck
  | .mstore =>
    match a.stack with
    | .lit o :: v :: s =>
      match wordsOf o 32 with
      | some (i, _) =>
        .next (3 + growCost a.mem.length i 1)
          { a with pc := a.pc + 1, stack := s, mem := (grow (.lit 0) a.mem i 1).set i v }
      | none => .stuck
    | _ => .stuck
  | .keccak256 =>
    match a.stack with
    | .lit 0 :: .lit 64 :: s =>
      match a.mem with
      | x :: y :: _ => .next 42 { a with pc := a.pc + 1, stack := .hash x y :: s }
      | _ => .stuck
    | _ => .stuck
  | .jump =>
    match a.stack with
    | .lit d :: s => if DESTS.elem d then .next 8 { a with pc := d, stack := s } else .stuck
    | _ => .stuck
  | .jumpi =>
    match a.stack with
    | .lit d :: c :: s =>
      if DESTS.elem d then
        let jump : A := { a with pc := d, stack := s }
        let fall : A := { a with pc := a.pc + 1, stack := s }
        match c with
        | .lit k => if k % 2 ^ 256 = 0 then .next 10 fall else .next 10 jump
        | c =>
          let e := (strip c true).1
          let p := (strip c true).2
          match a.facts.lookup e with
          | some b => if b = p then .next 10 jump else .next 10 fall
          | none =>
            let yes : A := if p then jump else fall
            let no : A := if p then fall else jump
            .branch 10 e { yes with facts := (e, true) :: a.facts }
              { no with facts := (e, false) :: a.facts }
      else .stuck
    | _ => .stuck
  | .sload =>
    match a.stack with
    | slot :: s =>
      match slot with
      | .lit k =>
        match K.lookup k with
        | some v => .sload 2100 slot { a with pc := a.pc + 1, stack := .lit v :: s, n := a.n + 1 }
        | none => .sload 2100 slot { a with pc := a.pc + 1, stack := .var a.n :: s, n := a.n + 1 }
      | slot => .sload 2100 slot { a with pc := a.pc + 1, stack := .var a.n :: s, n := a.n + 1 }
    | _ => .stuck
  | .balance =>
    match a.stack with
    | .self :: s => .balance 2600 { a with pc := a.pc + 1, stack := .var a.n :: s, n := a.n + 1 }
    | _ => .stuck
  | .sstore =>
    match K, a.stack with
    | [], slot :: value :: s => .sstore 22100 slot value { a with pc := a.pc + 1, stack := s }
    | _, _ => .stuck
  | .log k =>
    match K, a.stack with
    | [], .lit o :: .lit z :: s =>
      match wordsOf o z with
      | some (i, m) =>
        if i + m ≤ a.mem.length ∧ k.val ≤ s.length then
          .log (375 + 8 * z + 375 * k.val) (s.take k.val) ((a.mem.drop i).take m)
            { a with pc := a.pc + 1, stack := s.drop k.val }
        else .stuck
      | none => .stuck
    | _, _ => .stuck
  | .call =>
    match K, a.stack with
    | [], gas :: dst :: value :: .lit _ :: .lit 0 :: .lit _ :: .lit 0 :: s =>
      if gas = .bin .mul (.un .iszero value) (.lit 2300) then
        .call 50000 dst value { a with pc := a.pc + 1, stack := .var a.n :: s, n := a.n + 1 }
      else .stuck
    | _, _ => .stuck
  | .«return» =>
    match a.stack with
    | .lit o :: .lit z :: _ =>
      match wordsOf o z with
      | some (i, m) =>
        if i + m ≤ a.mem.length then .ret 0 ((a.mem.drop i).take m) else .stuck
      | none => .stuck
    | _ => .stuck
  | .revert =>
    match a.stack with
    | .lit _ :: .lit 0 :: _ => .revert 0
    | _ => .stuck
  | _ => .stuck

/-- One opcode, with the checks that every opcode shares: the program counter is inside the code,
the stack has room, and no unknown is used before it is bound. -/
def astep (K : List (Nat × Nat)) (a : A) : R :=
  if a.pc < CODE_SIZE ∧ a.stack.length < 1000 then
    match Op.ofByte TARGET_FORK (codeByte a.pc) with
    | some op => aop K a op
    | none => .stuck
  else .stuck

/-- A program point: the program counter, and what is known of the stack. -/
structure Point where
  pc : Nat
  stack : List (Option Nat)
  deriving DecidableEq, Repr

/-- The number of a constant. -/
def E.known : E → Option Nat
  | .lit n => some n
  | _ => none

/-- The program point of a symbolic frame. -/
def A.point (a : A) : Point := ⟨a.pc, a.stack.map E.known⟩

/-- An effect tree. Each node has the cost up to its effect, since the effect before it. -/
inductive T where
  /-- The executor stops at this program point. -/
  | goto (cost : Nat) (point : Point)
  | stop (cost : Nat)
  | ret (cost : Nat) (data : List E)
  | revert (cost : Nat)
  | branch (cost : Nat) (c : E) (yes no : T)
  /-- Reads a slot. The word is unknown number `n`. -/
  | sload (cost : Nat) (n : Nat) (slot : E) (k : T)
  | balance (cost : Nat) (n : Nat) (k : T)
  | sstore (cost : Nat) (slot value : E) (k : T)
  | log (cost : Nat) (topics data : List E) (k : T)
  /-- A payment. The success flag is unknown number `n`. -/
  | call (cost : Nat) (n : Nat) (dst value : E) (k : T)
  deriving DecidableEq, Repr

/-- The tree with a higher cost at its root. -/
def T.add (c : Nat) : T → T
  | .goto g p => .goto (c + g) p
  | .stop g => .stop (c + g)
  | .ret g d => .ret (c + g) d
  | .revert g => .revert (c + g)
  | .branch g e y n => .branch (c + g) e y n
  | .sload g i s k => .sload (c + g) i s k
  | .balance g i k => .balance (c + g) i k
  | .sstore g s v k => .sstore (c + g) s v k
  | .log g t d k => .log (c + g) t d k
  | .call g i d v k => .call (c + g) i d v k

/-- The symbolic frame uses only the unknowns that are bound. -/
def A.ok (a : A) : Bool :=
  a.stack.all (E.scoped a.n) && a.mem.all (E.scoped a.n) && a.facts.all fun f => f.1.scoped a.n

/-- The effect tree of the code from a symbolic frame, in at most `fuel` opcodes. -/
def exec (K : List (Nat × Nat)) : Nat → A → T
  | 0, a => .goto 0 a.point
  | fuel + 1, a =>
    match astep K a with
    | .stuck => .goto 0 a.point
    | .next c a' => (exec K fuel a').add c
    | .branch c e yes no => .branch c e (exec K fuel yes) (exec K fuel no)
    | .sload c slot a' => if a.ok then .sload c a.n slot (exec K fuel a') else .goto 0 a.point
    | .balance c a' => if a.ok then .balance c a.n (exec K fuel a') else .goto 0 a.point
    | .sstore c slot value a' =>
      if K.isEmpty then .sstore c slot value (exec K fuel a') else .goto 0 a.point
    | .log c topics data a' => .log c topics data (exec K fuel a')
    | .call c dst value a' =>
      if a.ok && K.isEmpty then .call c a.n dst value (exec K fuel a') else .goto 0 a.point
    | .stop => .stop 0
    | .ret c data => .ret c data
    | .revert c => .revert c

/-- The symbolic frame at the start of a call. -/
def A.start : A := { pc := 0, stack := [], mem := [], n := 0, facts := [] }

/-- A bound of the gas that a run takes along the tree. -/
def T.gas : T → Nat
  | .goto c _ | .stop c | .ret c _ | .revert c => c
  | .branch c _ y n => c + max y.gas n.gas
  | .sload c _ _ k | .balance c _ k | .sstore c _ _ k | .log c _ _ k | .call c _ _ _ k => c + k.gas

/-- The tree contains an `SSTORE`. -/
def T.writes : T → Bool
  | .goto _ _ | .stop _ | .ret _ _ | .revert _ => false
  | .branch _ _ y n => y.writes || n.writes
  | .sload _ _ _ k | .balance _ _ k | .log _ _ _ k | .call _ _ _ _ k => k.writes
  | .sstore _ _ _ _ => true

end Weth9Verify.Proofs.Exec
