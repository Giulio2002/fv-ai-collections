import AaveV3EthereumVerify.Proofs.Sym.Blob

/-!
# One run, replayed by the kernel (`AaveV3EthereumVerify.Proofs.Sym.Replay`)

`Scene.run` plays one run of a contract with all the calls below it. It steps through the code like the executor, but
puts a number in place of each word as soon as its value is known, so it follows one path and never branches. What it
finds is the end of the run: success or REVERT, the reply, the storage of one account, and a bound of the gas.

`Scene.run_sound` in `Both/Replay.lean` says that this is how the real run ends. Lean's kernel evaluates `Scene.run`
in seconds, which it cannot do with the interpreter of EthLib.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic

/-- The first entry of a list under the number `i`. -/
def look {α : Type} (i : Nat) : List (Nat × α) → Option α
  | [] => none
  | (j, x) :: l => bif Nat.beq i j then some x else look i l

/-- The word of a list under the word `a`, which is 0 where the list has none. -/
def wordIn (a : Nat) (l : List (Nat × Nat)) : Nat :=
  match look (a % P) l with
  | some v => v
  | none => 0

/-- What a run knows: the values of its variables, and the replies to its calls. -/
structure Lore where
  vars : List (Nat × Nat) := []
  rets : List (Nat × Blob) := []

/-- All the storage and all the transient storage of one account. A slot that is not in the lists holds 0. -/
structure Notes where
  cells : List (Nat × Nat) := []
  flags : List (Nat × Nat) := []
  deriving Repr

/-- The message of a frame, as its code sees it: addresses as numbers, no value, and `live` if it may write. -/
structure Query where
  self : Nat
  caller : Nat
  data : Blob
  live : Bool := true
  deriving Repr

/-- An account with code: its address, its code, and the hash of this code. -/
structure Host where
  place : Nat
  pr : Prog
  hash : Nat

/-- What all frames of a run share: the account whose storage the notes are about, the accounts that they call, and the
hashes of pairs of words that they need. -/
structure Scene where
  home : Nat
  hosts : List Host
  hashes : List ((Nat × Nat) × Nat) := []

/-- How a frame ends: with success or with REVERT, what it gives back, the notes after it, and a bound of the gas that
it used. -/
structure Outcome where
  ok : Bool
  out : Blob
  notes : Notes
  uses : Nat
  deriving Repr

def Scene.host (S : Scene) (a : Nat) : Option Host := S.hosts.find? fun h => Nat.beq h.place a

/-- The value of a word whose parts are numbers. -/
def Scene.value (S : Scene) (q : Query) (T : Lore) : W → Option Nat
  | .lit n => some n
  | .var i => look i T.vars
  | .env .address => some q.self
  | .env .caller => some q.caller
  | .env .callvalue => some 0
  | .env .calldatasize => some q.data.size
  | .env .timestamp => none
  | .un _ _ => none
  | .bin f (.lit a) (.lit b) => some (f.num a b)
  | .bin _ _ _ => none
  | .cdload (.lit a) => some (q.data.cut (a % P) 32).n
  | .cdload _ => none
  | .rsize k => (look k T.rets).map (·.size)
  | .rload k (.lit a) => (look k T.rets).map fun b => (b.cut (a % P) 32).n
  | .rload _ _ => none
  | .hash1 _ => none
  | .hash2 (.lit a) (.lit b) =>
    (S.hashes.find? fun x => Nat.beq x.1.1 a && Nat.beq x.1.2 b).map (·.2)
  | .hash2 _ _ => none

/-- The bytes of a piece whose words are numbers. -/
def Query.piece (q : Query) (pr : Prog) (T : Lore) : Piece → Option Blob
  | .word (.lit v) => some (.word (v % P))
  | .part (.lit v) s n => some ((Blob.word v).cut s n)
  | .src .calldata (.lit a) (.lit n) => some (q.data.cut (a % P) (n % P))
  | .src (.ret k) (.lit a) (.lit n) => (look k T.rets).map (·.cut (a % P) (n % P))
  | .src .code (.lit a) (.lit n) => some (Blob.cut ⟨pr.n, pr.size⟩ (a % P) (n % P))
  | .zeros (.lit n) => some ⟨0, n % P⟩
  | _ => none

def Query.pieces (q : Query) (pr : Prog) (T : Lore) : List Piece → Option Blob
  | [] => some .empty
  | x :: l => match q.piece pr T x with
    | some a => (q.pieces pr T l).map a.append
    | none => none

/-- Puts the value of the word on top of the stack in its place. -/
def Scene.settle (S : Scene) (q : Query) (T : Lore) (s : SFrame) : SFrame :=
  match s.stack with
  | w :: st => match S.value q T w with
    | some v => { s with stack := .lit v :: st }
    | none => s
  | [] => s

/-- Goes along the reads and the writes of one step, up to the frame after it. -/
def Scene.walk (S : Scene) (q : Query) : Tree → Lore → Notes → Option (SFrame × Lore × Notes)
  | .cut s, T, k => some (s, T, k)
  | .read (.sload (.lit a)) i next, T, k =>
    bif Nat.beq q.self S.home then S.walk q next { T with vars := (i, wordIn a k.cells) :: T.vars } k else none
  | .read (.tload (.lit a)) i next, T, k =>
    bif Nat.beq q.self S.home then S.walk q next { T with vars := (i, wordIn a k.flags) :: T.vars } k else none
  | .read (.codesize (.lit a)) i next, T, k => match S.host (a % 2 ^ 160) with
    | some h => S.walk q next { T with vars := (i, h.pr.size) :: T.vars } k
    | none => none
  | .read (.codehash (.lit a)) i next, T, k => match S.host (a % 2 ^ 160) with
    | some h => S.walk q next { T with vars := (i, h.hash) :: T.vars } k
    | none => none
  | .sstore (.lit a) (.lit v) next, T, k =>
    bif q.live && Nat.beq q.self S.home then S.walk q next T { k with cells := (a % P, v) :: k.cells } else none
  | .tstore (.lit a) (.lit v) next, T, k =>
    bif q.live && Nat.beq q.self S.home then S.walk q next T { k with flags := (a % P, v) :: k.flags } else none
  | .log _ _ next, T, k => bif q.live then S.walk q next T k else none
  | _, _, _ => none

/-- The operands of a call without value, to an address that is a number. -/
structure Dial where
  gas : W
  dest : Nat
  a : W
  n : W
  o : W
  m : W
  rest : List W

def dial : CallKind → List W → Option Dial
  | .call, g :: .lit d :: .lit 0 :: a :: n :: o :: m :: st => some ⟨g, d, a, n, o, m, st⟩
  | .staticcall, g :: .lit d :: a :: n :: o :: m :: st => some ⟨g, d, a, n, o, m, st⟩
  | .delegatecall, g :: .lit d :: a :: n :: o :: m :: st => some ⟨g, d, a, n, o, m, st⟩
  | _, _ => none

/-- MCOPY of no bytes. -/
def SFrame.mcopyNone (p : Par) (s : SFrame) (d o : W) (st : List W) : Tree :=
  s.pay p 3 [(o, .lit 0), (d, .lit 0)] fun s' => .cut { s' with pc := s.pc + 1, stack := st }

/-- What an opcode does. In contrast to `Act.run`, this also copies no bytes within the memory. -/
def Act.plays (p : Par) (s : SFrame) (act : Act) : Tree :=
  match act, s.stack with
  | .mcopy, d :: o :: .lit 0 :: st => s.mcopyNone p d o st
  | act, _ => act.run p s

/-- What a step of the code does. -/
inductive Move where
  /-- It goes on by itself. -/
  | on (s : SFrame) (T : Lore) (k : Notes)
  /-- It sends a call. -/
  | asks (kind : CallKind) (x : Dial) (input : Blob)
  | ends (ok : Bool) (out : Blob)
  | lost

/-- The message of a call. -/
def Query.child (q : Query) (kind : CallKind) (d : Nat) (input : Blob) : Query :=
  match kind with
  | .delegatecall => { q with data := input }
  | .staticcall => ⟨d % 2 ^ 160, q.self, input, false⟩
  | _ => ⟨d % 2 ^ 160, q.self, input, q.live⟩

/-- The frame after a call that replied with `size` bytes. -/
def SFrame.after (p : Par) (s : SFrame) (x : Dial) (ok : Bool) (size : Nat) : SFrame := { s with
  pc := s.pc + 1, stack := .lit (bif ok then 1 else 0) :: x.rest
  mem := bif x.m.same (.lit 0) then s.mem else (x.o, .out s.nb x.m) :: s.mem
  nw := s.nw + 1, nb := s.nb + 1, ret := some s.nb
  facts := (.bin .eq (.rsize s.nb) (.lit size), true) :: s.facts
  before := s.before + (s.since + 5200), since := 0
  top := topAfter p.L s.facts [(x.a, x.n), (x.o, x.m)] s.top }

/-- The books of the frame have room for a step that costs `cost` and touches these ranges of memory. -/
def SFrame.within (p : Par) (s : SFrame) (cost : Nat) (ranges : List (W × W)) : Bool :=
  Nat.ble s.before p.A && Nat.ble (s.since + cost + memoryGasCost (topAfter p.L s.facts ranges s.top)) p.B

/-- The step of a call. -/
def Scene.asks (p : Par) (q : Query) (s : SFrame) (T : Lore) (kind : CallKind) : Move :=
  match dial kind s.stack with
  | some x => bif s.isGas x.gas && s.within p 5200 [(x.a, x.n), (x.o, x.m)] then
      match Mem.slice p.L s.facts s.mem sliceFuel x.a x.n with
      | some input => match q.pieces p.pr T input with
        | some b => .asks kind x b
        | none => .lost
      | none => .lost
    else .lost
  | none => .lost

/-- RETURN and REVERT. -/
def Scene.ends (p : Par) (q : Query) (s : SFrame) (T : Lore) (ok : Bool) : Move :=
  match s.stack with
  | a :: n :: _ => bif s.within p 0 [(a, n)] then
      match s.output p a n with
      | some out => match q.pieces p.pr T out with
        | some b => .ends ok b
        | none => .lost
      | none => .lost
    else .lost
  | _ => .lost

def Scene.move (S : Scene) (p : Par) (q : Query) (s : SFrame) (T : Lore) (k : Notes) : Move :=
  bif Nat.blt s.pc p.pr.size then match actOf (p.pr.byte s.pc) with
    | some (.call kind) => Scene.asks p q s T kind
    | some (.ends ok) => Scene.ends p q s T ok
    | some .stop => bif s.within p 0 [] then .ends true .empty else .lost
    | some act => match S.walk q (act.plays p s) T k with
      | some (s', T', k') => .on s' T' k'
      | none => .lost
    | none => .lost
  else .lost

/-- All calls of a frame together may use at most this much gas. -/
def CALLS : Nat := 2 ^ 20

/-- Runs one frame. `child` runs its calls. -/
def Scene.replay (S : Scene) (child : Host → Query → Notes → Option Outcome) (p : Par) (q : Query) (k0 : Notes) :
    Nat → SFrame → Lore → Notes → Nat → Option Outcome
  | 0, _, _, _, _ => none
  | fuel + 1, s, T, k, used => match S.move p q s T k with
    | .on s' T' k' => (S.settle q T' s').force fun s' => S.replay child p q k0 fuel s' T' k' used
    | .ends ok out => forceNat out.n fun n => forceNat out.size fun size =>
        some ⟨ok, ⟨n, size⟩, bif ok then k else k0, p.A + p.B + used⟩
    | .asks kind x input => forceNat input.n fun n => forceNat input.size fun size =>
      match S.host (x.dest % 2 ^ 160) with
      | some h => match child h (q.child kind x.dest ⟨n, size⟩) k with
        | some r => bif Nat.ble (used + r.uses) CALLS then
            (s.after p x r.ok r.out.size).force fun s' => forceNat (used + r.uses) fun used =>
              S.replay child p q k0 fuel s' { T with rets := (s.nb, r.out) :: T.rets }
                (bif kind == .staticcall then k else r.notes) used
          else none
        | none => none
      | none => none
    | .lost => none

def Host.par (h : Host) : Par where
  pr := h.pr
  L := ⟨2 ^ 16, 2 ^ 138, none⟩
  A := 2 ^ 16
  B := 2 ^ 16

/-- Runs a frame of `h` and all its calls, at most `depth` of them one within the other. -/
def Scene.run (S : Scene) : Nat → Host → Query → Notes → Option Outcome
  | 0, _, _, _ => none
  | depth + 1, h, q, k => bif Nat.ble q.data.size (2 ^ 16) then
      S.replay (S.run depth) h.par q k 4096 {} {} k 0 else none

end AaveV3EthereumVerify.Proofs.Sym
