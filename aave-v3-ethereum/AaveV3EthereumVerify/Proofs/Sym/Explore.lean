import AaveV3EthereumVerify.Proofs.Sym.Flow
import AaveV3EthereumVerify.Proofs.Sym.Call
import AaveV3EthereumVerify.Proofs.Sym.Mcopy

/-!
# The symbolic executor (`AaveV3EthereumVerify.Proofs.Sym.Explore`)

`explore p stops n s` runs the code of `p` from the symbolic frame `s`, and gives the tree of all that it can do.
`explore_sound` says that the tree tells all that a real run can do.

`explore` stops at the frames that `stops` picks, and gives up after `n` steps on one path.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Spec

variable {p : Par} {M : Msg} {bound : Nat} {Q : Goal} {log0 : Array Log} {s s' : SFrame}

/-! ## The opcodes -/

/-- What the executor does with a byte of the code. -/
inductive Act where
  | un (f : Un) | bin (f : Bin) | env (x : Env0)
  | push (n : Fin 33) | dup (n : Fin 16) | swap (n : Fin 16) | log (n : Fin 5)
  | pop | jumpdest | cdload | rsize | jump | jumpi | gas | stop | invalid
  | mload | mstore | cdcopy | codecopy | rcopy | mcopy | keccak | ends (ok : Bool)
  | sload | tload | codehash | codesize | sstore | tstore
  | call (kind : CallKind)
  deriving DecidableEq

/-- The opcode, or nothing for a byte that is no opcode. -/
def Act.op : Act → Option Op
  | .un f => some f.op
  | .bin f => some f.op
  | .env x => some x.op
  | .push n => some (.push n)
  | .dup n => some (.dup n)
  | .swap n => some (.swap n)
  | .log n => some (.log n)
  | .pop => some .pop
  | .jumpdest => some .jumpdest
  | .cdload => some .calldataload
  | .rsize => some .returndatasize
  | .jump => some .jump
  | .jumpi => some .jumpi
  | .gas => some .gas
  | .stop => some .stop
  | .invalid => none
  | .mload => some .mload
  | .mstore => some .mstore
  | .cdcopy => some .calldatacopy
  | .codecopy => some .codecopy
  | .rcopy => some .returndatacopy
  | .mcopy => some .mcopy
  | .keccak => some .keccak256
  | .ends true => some .«return»
  | .ends false => some .revert
  | .sload => some .sload
  | .tload => some .tload
  | .codehash => some .extcodehash
  | .codesize => some .extcodesize
  | .sstore => some .sstore
  | .tstore => some .tstore
  | .call .call => some .call
  | .call .staticcall => some .staticcall
  | .call .delegatecall => some .delegatecall
  | .call .callcode => some .callcode

/-- The act of the opcodes from `0x00` to `0x5e`. -/
def actLow : Nat → Option Act
  | 0x00 => some .stop
  | 0x01 => some (.bin .add) | 0x02 => some (.bin .mul) | 0x03 => some (.bin .sub)
  | 0x04 => some (.bin .div) | 0x06 => some (.bin .mod) | 0x0a => some (.bin .exp)
  | 0x10 => some (.bin .lt) | 0x11 => some (.bin .gt) | 0x12 => some (.bin .slt)
  | 0x13 => some (.bin .sgt) | 0x14 => some (.bin .eq) | 0x15 => some (.un .iszero)
  | 0x16 => some (.bin .and) | 0x17 => some (.bin .or) | 0x18 => some (.bin .xor)
  | 0x19 => some (.un .not) | 0x1a => some (.bin .byte) | 0x1b => some (.bin .shl)
  | 0x1c => some (.bin .shr) | 0x1d => some (.bin .sar)
  | 0x20 => some .keccak
  | 0x30 => some (.env .address) | 0x33 => some (.env .caller) | 0x34 => some (.env .callvalue)
  | 0x35 => some .cdload | 0x36 => some (.env .calldatasize) | 0x37 => some .cdcopy
  | 0x39 => some .codecopy | 0x3b => some .codesize | 0x3d => some .rsize | 0x3e => some .rcopy
  | 0x3f => some .codehash
  | 0x42 => some (.env .timestamp)
  | 0x50 => some .pop | 0x51 => some .mload | 0x52 => some .mstore
  | 0x54 => some .sload | 0x55 => some .sstore | 0x56 => some .jump | 0x57 => some .jumpi
  | 0x5a => some .gas | 0x5b => some .jumpdest | 0x5c => some .tload | 0x5d => some .tstore
  | 0x5e => some .mcopy
  | _ => none

/-- The act of the opcodes from `0xf1`. -/
def actHigh : Nat → Option Act
  | 0xf1 => some (.call .call) | 0xf3 => some (.ends true) | 0xf4 => some (.call .delegatecall)
  | 0xfa => some (.call .staticcall) | 0xfd => some (.ends false) | 0xfe => some .invalid
  | _ => none

/-- The act of a byte. It is `none` for the opcodes that the executor does not know. -/
def actOf (b : Nat) : Option Act :=
  bif Nat.blt b 0x5f then actLow b
  else bif Nat.blt b 0x80 then some (.push (Fin.ofNat 33 (b - 0x5f)))
  else bif Nat.blt b 0x90 then some (.dup (Fin.ofNat 16 (b - 0x80)))
  else bif Nat.blt b 0xa0 then some (.swap (Fin.ofNat 16 (b - 0x90)))
  else bif Nat.blt b 0xa5 then some (.log (Fin.ofNat 5 (b - 0xa0)))
  else actHigh b

theorem actOf_all : ∀ b : Fin 256, ∀ a ∈ actOf b.val, Op.ofByte Spec.F (UInt8.ofNat b.val) = a.op := by
  decide +kernel

theorem actOf_sound {b : Nat} (hb : b < 256) {a : Act} (h : actOf b = some a) :
    Op.ofByte Spec.F (UInt8.ofNat b) = a.op := actOf_all ⟨b, hb⟩ a h

/-! ## One step -/

/-- What an opcode does in the symbolic frame `s`. -/
def Act.run (p : Par) (s : SFrame) : Act → Tree
  | .un f => match s.stack with
    | a :: st => s.pay p 3 [] fun s' => .cut { s' with pc := s.pc + 1, stack := .un' f a :: st }
    | _ => .stuck s.pc
  | .bin f => match s.stack with
    | a :: b :: st =>
      s.pay p f.cost [] fun s' => .cut { s' with pc := s.pc + 1, stack := .bin' f a b :: st }
    | _ => .stuck s.pc
  | .env x => s.push p 2 (s.pc + 1) (.env x)
  | .push n => bif Nat.blt (s.pc + n.val) p.pr.size then
      s.push p 3 (s.pc + 1 + n.val) (.lit (p.pr.read (s.pc + 1) n.val)) else .stuck s.pc
  | .dup n => match s.stack[n.val]? with
    | some a => s.push p 3 (s.pc + 1) a
    | none => .stuck s.pc
  | .swap n => match s.stack with
    | a :: st => match st[n.val]? with
      | some b => s.pay p 3 [] fun s' => .cut { s' with pc := s.pc + 1, stack := b :: st.set n.val a }
      | none => .stuck s.pc
    | _ => .stuck s.pc
  | .log k => match s.stack with
    | a :: n :: st => s.log p k.val a n st
    | _ => .stuck s.pc
  | .pop => match s.stack with
    | _ :: st => s.pay p 2 [] fun s' => .cut { s' with pc := s.pc + 1, stack := st }
    | _ => .stuck s.pc
  | .jumpdest => s.pay p 1 [] fun s' => .cut { s' with pc := s.pc + 1, stack := s.stack }
  | .cdload => match s.stack with
    | a :: st => s.pay p 3 [] fun s' => .cut { s' with pc := s.pc + 1, stack := .cdload a :: st }
    | _ => .stuck s.pc
  | .rsize => s.push p 2 (s.pc + 1) (match s.ret with
      | none => .lit 0
      | some k => .rsize k)
  | .jump => match s.stack with
    | .lit n :: st => s.jump p n st
    | _ => .stuck s.pc
  | .jumpi => match s.stack with
    | .lit n :: cond :: st => s.jumpi p n cond st
    | _ => .stuck s.pc
  | .gas => s.pushGas p
  | .stop => .stop []
  | .invalid => .bad (.invalidOpcode (UInt8.ofNat (p.pr.byte s.pc)))
  | .mload => match s.stack with
    | a :: st => s.mload p a st
    | _ => .stuck s.pc
  | .mstore => match s.stack with
    | a :: v :: st => s.pay p 3 [(a, .lit 32)] fun s' =>
        .cut { s' with pc := s.pc + 1, stack := st, mem := (a, .word v) :: Mem.forget a s.mem }
    | _ => .stuck s.pc
  | .cdcopy => match s.stack with
    | d :: o :: n :: st => s.copy p .calldata d o n st
    | _ => .stuck s.pc
  | .codecopy => match s.stack with
    | d :: o :: n :: st => s.copy p .code d o n st
    | _ => .stuck s.pc
  | .rcopy => match s.stack with
    | d :: o :: n :: st => s.rcopy p d o n st
    | _ => .stuck s.pc
  | .mcopy => match s.stack with
    | d :: o :: n :: st => s.mcopy p d o n st
    | _ => .stuck s.pc
  | .keccak => match s.stack with
    | a :: n :: st => s.keccak p a n st
    | _ => .stuck s.pc
  | .ends ok => match s.stack with
    | a :: n :: _ => s.ends p ok a n
    | _ => .stuck s.pc
  | .sload => match s.stack with
    | k :: st => s.read p 2100 (.sload k) st
    | _ => .stuck s.pc
  | .tload => match s.stack with
    | k :: st => s.read p 100 (.tload k) st
    | _ => .stuck s.pc
  | .codehash => match s.stack with
    | a :: st => s.read p 2600 (.codehash a) st
    | _ => .stuck s.pc
  | .codesize => match s.stack with
    | a :: st => s.read p 2600 (.codesize a) st
    | _ => .stuck s.pc
  | .sstore => match s.stack with
    | k :: v :: st => s.sstore p k v st
    | _ => .stuck s.pc
  | .tstore => match s.stack with
    | k :: v :: st => s.tstore p k v st
    | _ => .stuck s.pc
  | .call .call => match s.stack with
    | g :: dest :: v :: a :: n :: o :: m :: st =>
      bif v.same (.lit 0) then s.call p .call g dest a n o m st else .stuck s.pc
    | _ => .stuck s.pc
  | .call .staticcall => match s.stack with
    | g :: dest :: a :: n :: o :: m :: st => s.call p .staticcall g dest a n o m st
    | _ => .stuck s.pc
  | .call .delegatecall => match s.stack with
    | g :: dest :: a :: n :: o :: m :: st => s.call p .delegatecall g dest a n o m st
    | _ => .stuck s.pc
  | .call .callcode => .stuck s.pc

theorem sound_run (fits : p.Fits M) (inside : s.pc < p.pr.size) {a : Act}
    (h : Op.ofByte Spec.F (UInt8.ofNat (p.pr.byte s.pc)) = a.op) :
    Sound p M log0 bound Q s (a.run p s) := by
  have at_ : ∀ {op}, a.op = some op → At p s op := fun ho => ⟨inside, h.trans ho⟩
  cases a with
  | un f =>
    simp only [Act.run]; split
    · exact sound_un fits f ‹_› (at_ rfl)
    · exact sound_stuck _
  | bin f =>
    simp only [Act.run]; split
    · exact sound_bin fits f ‹_› (at_ rfl)
    · exact sound_stuck _
  | env x => exact sound_env fits x (at_ rfl)
  | push n =>
    simp only [Act.run]
    cases hin : Nat.blt (s.pc + n.val) p.pr.size with
    | false => exact sound_stuck _
    | true => exact sound_pushN fits n (Nat.le_of_ble_eq_true hin) (at_ rfl)
  | dup n =>
    simp only [Act.run]; split
    · exact sound_dup fits n ‹_› (at_ rfl)
    · exact sound_stuck _
  | swap n =>
    simp only [Act.run]; split
    · split
      · exact sound_swap fits n ‹_› ‹_› (at_ rfl)
      · exact sound_stuck _
    · exact sound_stuck _
  | log k =>
    simp only [Act.run]; split
    · exact sound_log fits k ‹_› (at_ rfl)
    · exact sound_stuck _
  | pop =>
    simp only [Act.run]; split
    · exact sound_pop fits ‹_› (at_ rfl)
    · exact sound_stuck _
  | jumpdest => exact sound_jumpdest fits (at_ rfl)
  | cdload =>
    simp only [Act.run]; split
    · exact sound_cdload fits ‹_› (at_ rfl)
    · exact sound_stuck _
  | rsize => exact sound_rsize fits (at_ rfl)
  | jump =>
    simp only [Act.run]; split
    · exact sound_jump fits ‹_› (at_ rfl)
    · exact sound_stuck _
  | jumpi =>
    simp only [Act.run]; split
    · exact sound_jumpi fits ‹_› (at_ rfl)
    · exact sound_stuck _
  | gas => exact sound_gas fits (at_ rfl)
  | stop => exact sound_stop fits (at_ rfl)
  | invalid => exact sound_invalid fits inside rfl h
  | mload =>
    simp only [Act.run]; split
    · exact sound_mload fits ‹_› (at_ rfl)
    · exact sound_stuck _
  | mstore =>
    simp only [Act.run]; split
    · exact sound_mstore fits ‹_› (at_ rfl)
    · exact sound_stuck _
  | cdcopy =>
    simp only [Act.run]; split
    · exact sound_copy fits ‹_› (at_ rfl) rfl rfl (.inl rfl)
    · exact sound_stuck _
  | codecopy =>
    simp only [Act.run]; split
    · exact sound_copy fits ‹_› (at_ rfl) rfl rfl (.inr rfl)
    · exact sound_stuck _
  | rcopy =>
    simp only [Act.run]; split
    · exact sound_rcopy fits ‹_› (at_ rfl)
    · exact sound_stuck _
  | mcopy =>
    simp only [Act.run]; split
    · exact sound_mcopy fits ‹_› (at_ rfl)
    · exact sound_stuck _
  | keccak =>
    simp only [Act.run]; split
    · exact sound_keccak fits ‹_› (at_ rfl)
    · exact sound_stuck _
  | ends ok =>
    simp only [Act.run]; split
    · cases ok with
      | true => exact sound_return fits ‹_› (at_ rfl)
      | false => exact sound_revert fits ‹_› (at_ rfl)
    · exact sound_stuck _
  | sload =>
    simp only [Act.run]; split
    · exact sound_sload fits ‹_› (at_ rfl)
    · exact sound_stuck _
  | tload =>
    simp only [Act.run]; split
    · exact sound_tload fits ‹_› (at_ rfl)
    · exact sound_stuck _
  | codehash =>
    simp only [Act.run]; split
    · exact sound_codehash fits ‹_› (at_ rfl)
    · exact sound_stuck _
  | codesize =>
    simp only [Act.run]; split
    · exact sound_codesize fits ‹_› (at_ rfl)
    · exact sound_stuck _
  | sstore =>
    simp only [Act.run]; split
    · exact sound_sstore fits ‹_› (at_ rfl)
    · exact sound_stuck _
  | tstore =>
    simp only [Act.run]; split
    · exact sound_tstore fits ‹_› (at_ rfl)
    · exact sound_stuck _
  | call kind =>
    cases kind with
    | call =>
      simp only [Act.run]; split
      · rename_i g dest v a n o m st hs
        cases hv : v.same (.lit 0) with
        | false => exact sound_stuck _
        | true =>
          rw [W.eq_of_same hv] at hs
          exact sound_call fits (by decide) (at_ rfl) instruction_call messageInstruction_call hs
      · exact sound_stuck _
    | callcode => exact sound_stuck _
    | delegatecall =>
      simp only [Act.run]; split
      · exact sound_call fits (by decide) (at_ rfl) instruction_delegatecall
          (messageInstruction_delegatecall (by decide)) ‹_›
      · exact sound_stuck _
    | staticcall =>
      simp only [Act.run]; split
      · exact sound_call fits (by decide) (at_ rfl) instruction_staticcall
          (messageInstruction_staticcall (by decide)) ‹_›
      · exact sound_stuck _

/-- One step of the code from the symbolic frame `s`. -/
def stepTree (p : Par) (s : SFrame) : Tree :=
  bif Nat.blt s.pc p.pr.size then
    match actOf (p.pr.byte s.pc) with
    | some a => a.run p s
    | none => .stuck s.pc
  else .stuck s.pc

theorem Prog.byte_lt (pr : Prog) (pc : Nat) : pr.byte pc < 256 := Nat.mod_lt _ (by decide)

theorem sound_step (fits : p.Fits M) : Sound p M log0 bound Q s (stepTree p s) := by
  unfold stepTree
  cases hin : Nat.blt s.pc p.pr.size with
  | false => exact sound_stuck _
  | true =>
    rw [Bool.cond_true]
    split
    · exact sound_run fits (Nat.le_of_ble_eq_true hin) (actOf_sound (p.pr.byte_lt _) ‹_›)
    · exact sound_stuck _

/-! ## All steps -/

theorem Sound.bind {t : Tree} {f : SFrame → Tree} (h : Sound p M log0 bound Q s t)
    (hf : ∀ s', Sound p M log0 bound Q s' (f s')) : Sound p M log0 bound Q s (t.bind f) :=
  fun K e₀ c evm sat sent cont tree =>
    h (fun s' e c' => (f s').holds (fun s'' c'' => K s'' e c'') Q M log0 e c') e₀ c evm sat sent
      (fun s' e₁ c' evm' sat' sent' hK => hf s' K e₁ c' evm' sat' sent' cont hK)
      fun e he => (Tree.holds_bind f _ t c).mp (tree e he)

/-! ### Values that the kernel has computed

The kernel of Lean leaves the parts of a value as they are until it needs them. Over many steps, such parts
grow without bound. The functions below compute a value and only then go on with it. -/

/-- Computes `n`, and goes on. -/
def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem forceNat_eq {α : Type} (n : Nat) (k : Nat → α) : forceNat n k = k n := by cases n <;> rfl

/-- Computes all of a word, and goes on. -/
def W.force {α : Type} : W → (W → α) → α
  | .lit n, k => forceNat n fun n => k (.lit n)
  | .var i, k => forceNat i fun i => k (.var i)
  | .env x, k => k (.env x)
  | .un f a, k => a.force fun a => k (.un f a)
  | .bin f a b, k => a.force fun a => b.force fun b => k (.bin f a b)
  | .cdload a, k => a.force fun a => k (.cdload a)
  | .rsize i, k => forceNat i fun i => k (.rsize i)
  | .rload i a, k => forceNat i fun i => a.force fun a => k (.rload i a)
  | .hash1 a, k => a.force fun a => k (.hash1 a)
  | .hash2 a b, k => a.force fun a => b.force fun b => k (.hash2 a b)

theorem W.force_eq {α : Type} : ∀ (w : W) (k : W → α), w.force k = k w
  | .lit _, _ => forceNat_eq ..
  | .var _, _ => forceNat_eq ..
  | .env _, _ => rfl
  | .un _ a, _ => W.force_eq a _
  | .bin _ a b, _ => (W.force_eq a _).trans (W.force_eq b _)
  | .cdload a, _ => W.force_eq a _
  | .rsize _, _ => forceNat_eq ..
  | .rload _ a, _ => (forceNat_eq ..).trans (W.force_eq a _)
  | .hash1 a, _ => W.force_eq a _
  | .hash2 a b, _ => (W.force_eq a _).trans (W.force_eq b _)

/-- Computes the shape of a list, and goes on. Its elements stay as they are. -/
def forceList {α β : Type} : List β → (List β → α) → α
  | [], k => k []
  | x :: l, k => forceList l fun l => k (x :: l)

theorem forceList_eq {α β : Type} : ∀ (l : List β) (k : List β → α), forceList l k = k l
  | [], _ => rfl
  | _ :: l, _ => forceList_eq l _

/-- Computes a symbolic frame after one step, and goes on.

A step makes one new word, on top of the stack. All other words were computed before. -/
def SFrame.force {α : Type} (s : SFrame) (k : SFrame → α) : α :=
  match s with
  | ⟨pc, stack, mem, nw, nb, ret, facts, gasVars, before, since, top, out⟩ =>
    forceNat pc fun pc => forceNat nw fun nw => forceNat nb fun nb =>
    forceNat before fun before => forceNat since fun since => forceNat top fun top =>
    forceList mem fun mem => forceList facts fun facts =>
      match stack with
      | [] => k ⟨pc, [], mem, nw, nb, ret, facts, gasVars, before, since, top, out⟩
      | w :: st => w.force fun w => forceList st fun st =>
        k ⟨pc, w :: st, mem, nw, nb, ret, facts, gasVars, before, since, top, out⟩

theorem SFrame.force_eq {α : Type} (s : SFrame) (k : SFrame → α) : s.force k = k s := by
  rcases s with ⟨pc, stack, mem, nw, nb, ret, facts, gasVars, before, since, top, out⟩
  unfold SFrame.force
  simp only [forceNat_eq, forceList_eq]
  cases stack with
  | nil => rfl
  | cons w st => simp only [W.force_eq]

/-- Runs the code from `s`, at most `n` steps on each path, up to the frames that `stops` picks. -/
def explore (p : Par) (stops : SFrame → Bool) : Nat → SFrame → Tree
  | 0, s => .stuck s.pc
  | n + 1, s => (stepTree p s).bind fun s' => s'.force fun s' =>
    bif stops s' then .cut s' else explore p stops n s'

theorem sound_cut_here : Sound p M log0 bound Q s (.cut s) :=
  fun _ e₀ c evm sat sent cont tree => cont s e₀ c evm sat sent tree

theorem explore_sound (fits : p.Fits M) (stops : SFrame → Bool) :
    ∀ (n : Nat) (s : SFrame), Sound p M log0 bound Q s (explore p stops n s)
  | 0, _ => sound_stuck _
  | n + 1, s => by
    refine (sound_step fits).bind fun s' => ?_
    rw [SFrame.force_eq]
    cases stops s' with
    | true => exact sound_cut_here
    | false => exact explore_sound fits stops n s'

end AaveV3EthereumVerify.Proofs.Sym
