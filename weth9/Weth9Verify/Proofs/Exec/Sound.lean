import Weth9Verify.Proofs.Exec.Call
import Weth9Verify.Proofs.Exec.Quiet

/-!
# Every real run follows the effect tree (`Weth9Verify.Proofs.Exec.Sound`)

`T.run` reads an effect tree as a pure function: from the message, the storage and the balance of
WETH9 to an outcome `Act`. `Follows` says what an outcome means for a real frame of EthLib's EVM.

`exec_sound` connects the two. It holds for any gas, any state and any callee.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (Address U256 toAddressMasked)
open EthLib.Execution.Blocks (Log)
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.Evm.Logic
open Weth9Verify.Evm
open Weth9Verify.Code.Weth9
open Weth9Verify.Spec.Weth9

/-! ## One opcode -/

/-- What the result of `astep` says about the step of the real frame `evm`. -/
def Means (ρ : Env) (a : A) (evm : Frame) : R → Prop
  | .stuck => True
  | .next c a' => Steps c evm (Moves ρ a' false (storeOf evm.state) [] evm)
  | .branch c e yes no => Steps c evm fun after =>
      Moves ρ (if e.den ρ = 0 then no else yes) false (storeOf evm.state) [] evm after
  | .sload c slot a' => a.ok = true →
      Steps c evm (Moves (ρ.bind a.n (storeOf evm.state (slot.den ρ))) a' false
        (storeOf evm.state) [] evm)
  | .balance c a' => a.ok = true →
      Steps c evm (Moves (ρ.bind a.n (evm.state.getAccount WETH).balance) a' false
        (storeOf evm.state) [] evm)
  | .sstore c slot value a' =>
      (StepFails (step TARGET_FORK evm) ∧ (evm.gas < c ∨ evm.message.isStatic = true ∨
        evm.state.getAccountOptional WETH = none)) ∨
      (evm.message.isStatic = false ∧ ∃ after, step TARGET_FORK evm = .ok (.next after) ∧
        after.gas ≤ evm.gas ∧ evm.gas ≤ after.gas + c ∧
        Moves ρ a' true ((storeOf evm.state).set (slot.den ρ) (value.den ρ)) [] evm after)
  | .log c topics data a' =>
      (StepFails (step TARGET_FORK evm) ∧ (evm.gas < c ∨ evm.message.isStatic = true)) ∨
      (evm.message.isStatic = false ∧ ∃ after, step TARGET_FORK evm = .ok (.next after) ∧
        after.gas ≤ evm.gas ∧ evm.gas ≤ after.gas + c ∧
        Moves ρ a' false (storeOf evm.state) [logOf ρ topics data] evm after)
  | .call c dst value a' => a.ok = true → c = 50000 ∧
      ((StepFails (step TARGET_FORK evm) ∧ (evm.gas < 50000 ∨
        (evm.message.isStatic = true ∧ value.den ρ ≠ 0) ∨
        ¬∃ receiver, Receives evm.message.txEnv evm.state (toAddressMasked (dst.den ρ)) receiver)) ∨
      (¬(evm.message.isStatic = true ∧ value.den ρ ≠ 0) ∧
        (etherHeld evm.state < (value.den ρ).toNat ∨ STACK_DEPTH_LIMIT ≤ evm.message.depth) ∧
        ∃ after, step TARGET_FORK evm = .ok (.next after) ∧
          evm.gas ≤ after.gas + 50000 ∧
          Moves (ρ.bind a.n 0) a' false (storeOf evm.state) [] evm after) ∨
      (¬(evm.message.isStatic = true ∧ value.den ρ ≠ 0) ∧
        (value.den ρ).toNat ≤ etherHeld evm.state ∧ evm.message.depth < STACK_DEPTH_LIMIT ∧
        ∃ sender receiver sent resume, step TARGET_FORK evm = .ok (.child sender
            (paymentTo evm.message (toAddressMasked (dst.den ρ)) (value.den ρ) sent receiver)
            resume) ∧
          Receives evm.message.txEnv evm.state (toAddressMasked (dst.den ρ)) receiver ∧
          IsPaymentGas (value.den ρ) sent ∧ (50000 ≤ evm.gas → sent = PAYMENT_GAS) ∧
          sender.gas + sent ≤ evm.gas ∧ evm.gas ≤ sender.gas + 50000 ∧
          SetsStorage (storeOf evm.state) evm.state sender.state ∧
          Adds false [] evm.substate sender.substate ∧
          ∀ child, ∃ after, resume child = .ok after ∧
            Rel (ρ.bind a.n (if child.error.isNone then 1 else 0)) a' after ∧
            after.state = child.state ∧
            after.substate = (incorporateChild TARGET_FORK sender child).substate ∧
            after.gas = sender.gas + child.gas))
  | .stop => Steps 0 evm (Halts none .empty evm)
  | .ret c data => Steps c evm (Halts none (bytesOf (data.map (E.den ρ))) evm)
  | .revert c => Steps c evm (Halts (some .revert) .empty evm)

/-- The slots that the executor takes as known hold what it assumes. -/
def Knows (K : List (Nat × Nat)) (store : Store) : Prop :=
  ∀ k v, K.lookup k = some v → store (BitVec.ofNat 256 k) = BitVec.ofNat 256 v

section

variable {K : List (Nat × Nat)} {ρ : Env} {a : A} {evm : Frame}

/-- With a new unknown, the frame past the `CALL` matches the symbolic one. -/
theorem Rel.past_call (h : Rel ρ a evm) (ok : a.ok = true) {before s : List E}
    (hs : a.stack = before ++ s) (v : U256) {after : Frame}
    (pc : after.pc = evm.pc + 1) (stack : after.stack.val = v :: s.map (E.den ρ))
    (memory : after.memory = evm.memory) (code : after.code = evm.code)
    (dests : after.validJumpDestinations = evm.validJumpDestinations)
    (running : after.running = evm.running) (message : after.message = evm.message)
    (output : after.output = evm.output) (error : after.error = evm.error) :
    Rel (ρ.bind a.n v) { a with pc := a.pc + 1, stack := .var a.n :: s, n := a.n + 1 } after := by
  have h' := h.bind ok v
  have tail : s.map (E.den ρ) = s.map (E.den (ρ.bind a.n v)) := by
    have e := h.stack.symm.trans h'.stack
    rw [hs, List.map_append, List.map_append] at e
    exact (List.append_inj e (by simp only [List.length_map])).2
  exact {
    running := running.trans h.running
    error := error.trans h.error
    output := output.trans h.output
    code := code.trans h.code
    dests := dests.trans h.dests
    message := message.trans h'.message
    pc := by rw [pc, h.pc]
    stack := by rw [stack, List.map_cons, E.den_bind_self, tail]
    memory := memory.trans h'.memory
    facts := h'.facts }

theorem step_payment (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE)
    (target : ρ.msg.currentTarget = WETH)
    (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some .call)
    {gas dst value : E} {i o : Nat} {s : List E}
    (hs : a.stack = gas :: dst :: value :: .lit i :: .lit 0 :: .lit o :: .lit 0 :: s)
    (hgas : gas = .bin .mul (.un .iszero value) (.lit 2300)) :
    Means ρ a evm
      (.call 50000 dst value { a with pc := a.pc + 1, stack := .var a.n :: s, n := a.n + 1 }) := by
  intro ok
  refine ⟨rfl, ?_⟩
  have st : evm.stack.val = askedGas (value.den ρ) :: dst.den ρ :: value.den ρ ::
      BitVec.ofNat 256 i :: 0 :: BitVec.ofNat 256 o :: 0 :: s.map (E.den ρ) := by
    rw [h.stack, hs, hgas]; rfl
  have who : evm.message.currentTarget = WETH := by rw [h.message]; exact target
  have same : step TARGET_FORK evm = callStep .call evm := by
    obtain ⟨lt, byte⟩ := h.byte inside
    exact step_of_messageInstruction lt (by rw [byte]; exact decoded) rfl rfl
  have split7 : a.stack = [gas, dst, value, .lit i, .lit 0, .lit o, .lit 0] ++ s := by
    rw [hs]; rfl
  rw [same]
  rcases callStep_payment st who with fails | ⟨dynamic, why, after, eq, -, paid, like⟩ |
    ⟨dynamic, rich, shallow, sender, receiver, sent, resume, eq, receives, payment, full, spent,
      paid, like, resumes⟩
  · exact .inl fails
  · exact .inr (.inl ⟨dynamic, why, after, eq, paid,
      h.past_call ok split7 0 like.pc like.stack like.memory like.code like.dests like.running
        like.message like.output like.error, like.state, like.sub⟩)
  · refine .inr (.inr ⟨dynamic, rich, shallow, sender, receiver, sent, resume, eq, receives,
      payment, full, spent, paid, like.state, like.sub, fun child => ?_⟩)
    obtain ⟨after, eq', r⟩ := resumes child
    exact ⟨after, eq', h.past_call ok split7 _ (by rw [r.pc, like.pc]) (by rw [r.stack, like.stack])
      (r.memory.trans like.memory) (r.code.trans like.code) (r.dests.trans like.dests)
      (r.running.trans like.running) (r.message.trans like.message) (r.output.trans like.output)
      (r.error.trans like.error), r.state, r.sub, r.gas⟩

/-- An open branch, after the outer `ISZERO`s of the condition are gone. -/
theorem step_branch (h : Rel ρ a evm) (inside : a.pc < CODE_SIZE)
    (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some .jumpi)
    {d : Nat} {c : E} {s : List E} (hs : a.stack = .lit d :: c :: s) (hd : DESTS.elem d = true) :
    let jump : A := { a with pc := d, stack := s }
    let fall : A := { a with pc := a.pc + 1, stack := s }
    let e := (strip c true).1
    let p := (strip c true).2
    (∀ b, a.facts.lookup e = some b →
      Means ρ a evm (if b = p then .next 10 jump else .next 10 fall)) ∧
    Means ρ a evm (.branch 10 e
      { (if p then jump else fall) with facts := (e, true) :: a.facts }
      { (if p then fall else jump) with facts := (e, false) :: a.facts }) := by
  intro jump fall e p
  have core := den_strip ρ c true
  have step := step_jumpi h inside decoded hs hd
  constructor
  · intro b known
    have fact : e.den ρ = 0 ↔ b = false := by
      have mem : (e, b) ∈ a.facts := by
        clear core step
        revert known
        induction a.facts with
        | nil => intro known; cases known
        | cons f fs ih =>
          intro known
          rw [List.lookup_cons] at known
          split at known
          · rename_i same
            simp only [beq_iff_eq] at same
            cases known
            rw [same]
            exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (ih known)
      exact h.facts _ mem
    have side : c.den ρ = 0 ↔ b ≠ p := by
      show c.den ρ = 0 ↔ b ≠ (strip c true).2
      change ((strip c true).1.den ρ = 0 ↔ b = false) at fact
      revert core fact
      cases (strip c true).2 <;> cases b <;> simp
      all_goals tauto
    by_cases same : b = p
    · rw [ite_eq_left same]
      refine step.imp fun after moved => ?_
      rw [ite_eq_right (fun zero => side.mp zero same)] at moved
      exact moved
    · rw [ite_eq_right same]
      refine step.imp fun after moved => ?_
      rw [ite_eq_left (side.mpr same)] at moved
      exact moved
  · refine step.imp fun after moved => ?_
    refine ⟨?_, moved.state, moved.sub⟩
    have rel := moved.rel
    by_cases zero : e.den ρ = 0
    · rw [ite_eq_left zero]
      have facts : ∀ f ∈ (e, false) :: a.facts, (f.1.den ρ = 0 ↔ f.2 = false) := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact ⟨fun _ => rfl, fun _ => zero⟩
        · exact h.facts f hf
      have side : c.den ρ = 0 ↔ p = true := by
        show c.den ρ = 0 ↔ (strip c true).2 = true
        change (strip c true).1.den ρ = 0 at zero
        revert core
        rw [zero]
        cases (strip c true).2 <;> simp
      by_cases hp : p = true
      · rw [ite_eq_left (side.mpr hp)] at rel
        rw [ite_eq_left hp]
        exact { rel with facts := facts }
      · rw [ite_eq_right (fun z => hp (side.mp z))] at rel
        rw [ite_eq_right hp]
        exact { rel with facts := facts }
    · rw [ite_eq_right zero]
      have facts : ∀ f ∈ (e, true) :: a.facts, (f.1.den ρ = 0 ↔ f.2 = false) := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact ⟨fun z => absurd z zero, fun z => by cases z⟩
        · exact h.facts f hf
      have side : c.den ρ = 0 ↔ p = false := by
        show c.den ρ = 0 ↔ (strip c true).2 = false
        have none : ((strip c true).1.den ρ = 0) = False := eq_false zero
        revert core
        rw [none]
        cases (strip c true).2 <;> simp
      by_cases hp : p = true
      · rw [ite_eq_right (fun z => by rw [side.mp z] at hp; cases hp)] at rel
        rw [ite_eq_left hp]
        exact { rel with facts := facts }
      · rw [ite_eq_left (side.mpr (by simpa using hp))] at rel
        rw [ite_eq_right hp]
        exact { rel with facts := facts }

set_option maxHeartbeats 2000000 in
/-- The symbolic step of any opcode is right. -/
theorem aop_sound (h : Rel ρ a evm) (target : ρ.msg.currentTarget = WETH)
    (known : Knows K (storeOf evm.state)) (inside : a.pc < CODE_SIZE)
    (room : a.stack.length < 1000) {op : Op}
    (decoded : Op.ofByte TARGET_FORK (codeByte a.pc) = some op) :
    Means ρ a evm (aop K a op) := by
  unfold aop
  split
  · rename_i f cost hop
    split
    · rename_i x y s hs
      exact step_bin h inside decoded hop hs
    · trivial
  split
  · rename_i f hop
    split
    · rename_i x s hs
      exact step_un h inside decoded hop hs
    · trivial
  split
  · rename_i e hop
    exact step_read h inside room decoded hop
  split
  -- STOP, JUMPDEST, POP
  · exact step_stop h inside decoded
  · exact step_jumpdest h inside decoded
  · split
    · rename_i s hs
      exact step_pop h inside decoded hs
    · trivial
  -- PUSH, DUP, SWAP
  · rename_i k _ _ _
    split
    · trivial
    · rename_i fits
      have : k.val ≠ 0 ∧ a.pc + k.val < CODE_SIZE := by omega
      exact step_push h inside room decoded this.1 this.2
  · split
    · rename_i x hx
      exact step_dup h inside room decoded hx
    · trivial
  · split
    · rename_i top rest hs
      split
      · rename_i x hx
        exact step_swap h inside decoded hs hx
      · trivial
    · trivial
  -- EXP, CALLDATALOAD
  · split
    · rename_i x y s hs
      exact step_exp h inside decoded hs
    · trivial
  · split
    · rename_i o s hs
      exact step_calldataload h inside decoded hs
    · trivial
  -- MLOAD, MSTORE, KECCAK256
  · split
    · rename_i o s hs
      split
      · rename_i i m hw
        split
        · rename_i x hx
          exact step_mload h inside decoded hs hw hx
        · trivial
      · trivial
    · trivial
  · split
    · rename_i o v s hs
      split
      · rename_i i m hw
        exact step_mstore h inside decoded hs hw
      · trivial
    · trivial
  · split
    · rename_i s hs
      split
      · rename_i x y m hm
        exact step_keccak h inside decoded hs hm
      · trivial
    · trivial
  -- JUMP, JUMPI
  · split
    · rename_i d s hs
      split
      · rename_i hd
        exact step_jump h inside decoded hs hd
      · trivial
    · trivial
  · split
    · rename_i d c s hs
      split
      · rename_i hd
        dsimp only
        split
        · rename_i c k
          have step := step_jumpi h inside decoded hs hd
          have zero : (E.lit k).den ρ = 0 ↔ k % 2 ^ 256 = 0 := by
            show BitVec.ofNat 256 k = 0 ↔ _
            rw [← BitVec.toNat_inj, BitVec.toNat_ofNat]
            rfl
          split
          · rename_i hk
            refine step.imp fun after moved => ?_
            rw [ite_eq_left (zero.mpr hk)] at moved
            exact moved
          · rename_i hk
            refine step.imp fun after moved => ?_
            rw [ite_eq_right (fun z => hk (zero.mp z))] at moved
            exact moved
        · obtain ⟨closed, split⟩ := step_branch h inside decoded hs hd
          split
          · rename_i b fact
            exact closed b fact
          · exact split
      · trivial
    · trivial
  -- SLOAD, BALANCE
  · split
    · rename_i slot s hs
      split
      · rename_i k
        split
        · rename_i v hv
          intro ok
          have word : storeOf evm.state ((E.lit k).den ρ) = BitVec.ofNat 256 v := known k v hv
          exact step_sload h inside ok target decoded hs rfl word.symm
        · intro ok
          exact step_sload h inside ok target decoded hs rfl (E.den_bind_self ..)
      · intro ok
        exact step_sload h inside ok target decoded hs rfl (E.den_bind_self ..)
    · trivial
  · split
    · rename_i s hs
      intro ok
      exact step_balance h inside ok target decoded hs
    · trivial
  -- SSTORE, LOG, CALL
  · split
    · rename_i slot value s hs
      exact step_sstore h inside target decoded hs
    · trivial
  · split
    · rename_i o z s hs
      split
      · rename_i i m hw
        split
        · rename_i fits
          exact step_log h inside target decoded hs hw fits.1 fits.2
        · trivial
      · trivial
    · trivial
  · split
    · rename_i gas dst value i o s hs
      split
      · rename_i hgas
        exact step_payment h inside target decoded hs hgas
      · trivial
    · trivial
  -- RETURN, REVERT
  · split
    · rename_i o z s hs
      split
      · rename_i i m hw
        split
        · rename_i fits
          exact step_return h inside decoded hs hw fits
        · trivial
      · trivial
    · trivial
  · split
    · rename_i o s hs
      exact step_revert h inside decoded hs
    · trivial
  · trivial

/-- The symbolic step is right: it says how the real frame moves, whatever the opcode is. -/
theorem astep_sound (h : Rel ρ a evm) (target : ρ.msg.currentTarget = WETH)
    (known : Knows K (storeOf evm.state)) : Means ρ a evm (astep K a) := by
  unfold astep
  split
  · rename_i inside
    split
    · rename_i op decoded
      exact aop_sound h target known inside.1 inside.2 decoded
    · trivial
  · trivial

end

/-! ## Whole runs -/

/-- What a run of the code does. It is a pure function of the message, and of the storage and the
balance of WETH9 that the run reads. -/
inductive Act where
  /-- Nothing is claimed. -/
  | unknown
  /-- The run fails for sure: it writes, logs or pays in a static call. -/
  | fault
  /-- `REVERT` without data. -/
  | revert
  /-- From now on the run only reads, until it halts. -/
  | reads (wrote : Bool) (store : Store) (logs : List Log)
  /-- A halt without an error: whether a slot was written, the storage at the end, the logs of the
  run, and the output. -/
  | done (wrote : Bool) (store : Store) (logs : List Log) (output : ByteArray)
  /-- The payment of `value` to `dst`, after the writes and the logs so far. Then the run needs at
  most `rest` gas, and `writes` says if it may write. It goes on as `next` says, with the success
  flag, and with the storage and the balance that the payment left. -/
  | pay (wrote : Bool) (store : Store) (logs : List Log) (dst value : U256) (rest : Nat)
      (writes : Bool) (next : U256 → Store → U256 → Act)

/-- The outcome, with earlier writes and logs. -/
def Act.after (wrote : Bool) (logs : List Log) : Act → Act
  | .unknown => .unknown
  | .fault => .fault
  | .revert => .revert
  | .reads wrote' store logs' => .reads (wrote || wrote') store (logs ++ logs')
  | .done wrote' store logs' output => .done (wrote || wrote') store (logs ++ logs') output
  | .pay wrote' store logs' dst value rest writes next =>
      .pay (wrote || wrote') store (logs ++ logs') dst value rest writes next

theorem Act.after_nil (act : Act) : act.after false [] = act := by
  cases act <;> rfl

/-- The outcome of an effect tree. -/
def T.run : T → Env → Store → U256 → Act
  | .goto _ point, _, store, _ => if readsOnly point then .reads false store [] else .unknown
  | .stop _, _, store, _ => .done false store [] .empty
  | .ret _ data, ρ, store, _ => .done false store [] (bytesOf (data.map (E.den ρ)))
  | .revert _, _, _, _ => .revert
  | .branch _ c yes no, ρ, store, wei =>
      if c.den ρ = 0 then no.run ρ store wei else yes.run ρ store wei
  | .sload _ n slot k, ρ, store, wei =>
      k.run (ρ.bind n (store (slot.den ρ))) store wei
  | .balance _ n k, ρ, store, wei => k.run (ρ.bind n wei) store wei
  | .sstore _ slot value k, ρ, store, wei =>
      if ρ.msg.isStatic then .fault
      else (k.run ρ (store.set (slot.den ρ) (value.den ρ)) wei).after true []
  | .log _ topics data k, ρ, store, wei =>
      if ρ.msg.isStatic then .fault
      else (k.run ρ store wei).after false [logOf ρ topics data]
  | .call _ n dst value k, ρ, store, _ =>
      if ρ.msg.isStatic = true ∧ value.den ρ ≠ 0 then .fault
      else .pay false store [] (dst.den ρ) (value.den ρ) k.gas k.writes
        fun flag store' wei' => k.run (ρ.bind n flag) store' wei'

/-- A step on the way from `evm` fails. -/
def Stuck (evm : Frame) : Prop :=
  ∃ mid, Reaches (Step TARGET_FORK) evm mid ∧ mid.running = true ∧
    StepFails (step TARGET_FORK mid)

/-- The run from `evm` fails, because `evm` has less than `c` gas, or because it writes and WETH9 has
no account. -/
def Short (writes : Bool) (c : Nat) (evm : Frame) : Prop :=
  (evm.gas < c ∨ (writes = true ∧ evm.state.getAccountOptional WETH = none)) ∧ Stuck evm

/-- `after` is reached from `evm`, and then `store` is the storage and `logs` are the new logs. -/
structure Comes (wrote : Bool) (store : Store) (logs : List Log) (evm after : Frame) : Prop where
  path : Reaches (Step TARGET_FORK) evm after
  message : after.message = evm.message
  state : SetsStorage store evm.state after.state
  sub : Adds wrote logs evm.substate after.substate

/-- The balance of WETH9, as a word. -/
def weiOf (state : TransactionState) : U256 := (state.getAccount WETH).balance

/-- The run of the real frame `evm` ends as the outcome says, if it has `c` gas. -/
def Follows : Act → Bool → Nat → Frame → Prop
  | .unknown, _, _, _ => True
  | .fault, _, _, evm => Stuck evm
  | .revert, writes, c, evm => Short writes c evm ∨
      ∃ after, Reaches (Step TARGET_FORK) evm after ∧ after.running = false ∧
        after.error = some .revert ∧ after.output = .empty
  | .reads wrote store logs, writes, c, evm => Short writes c evm ∨
      ∃ after, Comes wrote store logs evm after ∧ Quiet after
  | .done wrote store logs output, writes, c, evm => Short writes c evm ∨
      ∃ after, Comes wrote store logs evm after ∧ after.running = false ∧ after.error = none ∧
        after.output = output
  | .pay wrote store logs dst value rest writes' next, writes, c, evm => Short writes c evm ∨
      ∃ mid, Comes wrote store logs evm mid ∧ mid.running = true ∧
        ¬(evm.message.isStatic = true ∧ value ≠ 0) ∧
        ((StepFails (step TARGET_FORK mid) ∧
            ¬∃ receiver, Receives evm.message.txEnv mid.state (toAddressMasked dst) receiver) ∨
          ((etherHeld mid.state < value.toNat ∨ STACK_DEPTH_LIMIT ≤ evm.message.depth) ∧
            ∃ after, step TARGET_FORK mid = .ok (.next after) ∧
              Comes wrote store logs evm after ∧ (c ≤ evm.gas → rest ≤ after.gas) ∧
              Follows (next 0 store (weiOf evm.state)) writes' rest after) ∨
          (value.toNat ≤ etherHeld mid.state ∧ evm.message.depth < STACK_DEPTH_LIMIT ∧
            ∃ sender receiver sent resume, step TARGET_FORK mid = .ok (.child sender
                (paymentTo evm.message (toAddressMasked dst) value sent receiver) resume) ∧
              Receives evm.message.txEnv mid.state (toAddressMasked dst) receiver ∧
              IsPaymentGas value sent ∧ sender.gas + sent ≤ evm.gas ∧
              (c ≤ evm.gas → sent = PAYMENT_GAS ∧ rest ≤ sender.gas) ∧
              SetsStorage store evm.state sender.state ∧
              Adds wrote logs evm.substate sender.substate ∧
              ∀ child, ∃ after, resume child = .ok after ∧ after.running = true ∧
                after.message = evm.message ∧ after.state = child.state ∧
                after.substate = (incorporateChild TARGET_FORK sender child).substate ∧
                after.gas = sender.gas + child.gas ∧
                Follows (next (if child.error.isNone then 1 else 0) (storeOf child.state)
                  (weiOf child.state)) writes' rest after))

theorem Reaches.gas_le {evm after : Frame} (h : Reaches (Step TARGET_FORK) evm after) :
    after.gas ≤ evm.gas :=
  h.gasHeld_le fun s => s.gasHeld_le

theorem Stuck.follows {act : Act} {writes : Bool} {c : Nat} {evm : Frame} (stuck : Stuck evm)
    (why : evm.gas < c ∨ (writes = true ∧ evm.state.getAccountOptional WETH = none)) :
    Follows act writes c evm := by
  cases act
  · trivial
  · exact stuck
  all_goals exact .inl ⟨why, stuck⟩

theorem Short.mono {w w' : Bool} {c c' : Nat} {evm : Frame} (h : Short w c evm)
    (hw : w = true → w' = true) (hc : c ≤ c') : Short w' c' evm :=
  ⟨h.1.imp (fun g => Nat.lt_of_lt_of_le g hc) fun g => ⟨hw g.1, g.2⟩, h.2⟩

theorem Follows.mono {act : Act} {w w' : Bool} {c c' : Nat} {evm : Frame}
    (h : Follows act w c evm) (hw : w = true → w' = true) (hc : c ≤ c') :
    Follows act w' c' evm := by
  cases act
  · trivial
  · exact h
  · exact h.imp_left fun s => s.mono hw hc
  · exact h.imp_left fun s => s.mono hw hc
  · exact h.imp_left fun s => s.mono hw hc
  · refine h.imp (fun s => s.mono hw hc) ?_
    rintro ⟨mid, comes, running, dynamic, cases⟩
    refine ⟨mid, comes, running, dynamic, ?_⟩
    rcases cases with fails | ⟨why, after, eq, comes', gas, f⟩ |
      ⟨rich, shallow, sender, receiver, sent, resume, eq, receives, payment, spent, gas, r⟩
    · exact .inl fails
    · exact .inr (.inl ⟨why, after, eq, comes', fun g => gas (Nat.le_trans hc g), f⟩)
    · exact .inr (.inr ⟨rich, shallow, sender, receiver, sent, resume, eq, receives, payment,
        spent, fun g => gas (Nat.le_trans hc g), r⟩)

theorem Stuck.trans {evm after : Frame} (path : Reaches (Step TARGET_FORK) evm after)
    (h : Stuck after) : Stuck evm := by
  obtain ⟨mid, path', rest⟩ := h
  exact ⟨mid, path.trans path', rest⟩

theorem Comes.trans {w w' : Bool} {σ τ : Store} {l l' : List Log} {evm mid after : Frame}
    (h : Comes w σ l evm mid) (h' : Comes w' τ l' mid after) :
    Comes (w || w') τ (l ++ l') evm after :=
  ⟨h.path.trans h'.path, h'.message.trans h.message, SetsStorage.trans h.state h'.state,
    h.sub.trans h'.sub⟩

/-- The outcome from a reached frame gives the outcome from the frame before. -/
theorem Follows.prepend {act : Act} {w wrote : Bool} {c g : Nat} {σ : Store} {l : List Log}
    {evm after : Frame} (comes : Comes wrote σ l evm after) (paid : evm.gas ≤ after.gas + c)
    (h : Follows act w g after) : Follows (act.after wrote l) w (c + g) evm := by
  have short : Short w g after → Short w (c + g) evm := by
    rintro ⟨why, stuck⟩
    refine ⟨why.imp (fun s => by omega) fun s => ⟨s.1, ?_⟩, stuck.trans comes.path⟩
    rw [← comes.state.1.2.2.1 WETH]
    exact s.2
  cases act
  · trivial
  · exact Stuck.trans comes.path h
  · refine h.imp short ?_
    rintro ⟨last, path, rest⟩
    exact ⟨last, comes.path.trans path, rest⟩
  · refine h.imp short ?_
    rintro ⟨last, comes', rest⟩
    exact ⟨last, comes.trans comes', rest⟩
  · refine h.imp short ?_
    rintro ⟨last, comes', rest⟩
    exact ⟨last, comes.trans comes', rest⟩
  · refine h.imp short ?_
    rintro ⟨mid, comes', running, dynamic, cases⟩
    have below := Reaches.gas_le comes.path
    have wei : weiOf after.state = weiOf evm.state := by
      unfold weiOf; rw [SetsStorage.account comes.state WETH]
    rw [comes.message] at dynamic cases
    refine ⟨mid, comes.trans comes', running, dynamic, ?_⟩
    rcases cases with fails | ⟨why, next, eq, comes'', gas, f⟩ |
      ⟨rich, shallow, sender, receiver, sent, resume, eq, receives, payment, spent, gas, state,
        sub, r⟩
    · exact .inl fails
    · exact .inr (.inl ⟨why, next, eq, comes.trans comes'', fun g => gas (by omega), wei ▸ f⟩)
    · exact .inr (.inr ⟨rich, shallow, sender, receiver, sent, resume, eq, receives, payment,
        Nat.le_trans spent below, fun g => gas (by omega), SetsStorage.trans comes.state state,
        comes.sub.trans sub, r⟩)

theorem Follows.add {t : T} {c : Nat} {ρ : Env} {σ : Store} {wei : U256} {evm : Frame}
    (h : Follows (t.run ρ σ wei) t.writes (c + t.gas) evm) :
    Follows ((t.add c).run ρ σ wei) (t.add c).writes (t.add c).gas evm := by
  cases t <;> first
    | trivial
    | (simp only [T.gas, ← Nat.add_assoc] at h; exact h)

theorem Comes.refl (evm : Frame) : Comes false (storeOf evm.state) [] evm evm :=
  ⟨.refl _, rfl, setsStorage_refl _, .refl _ _⟩

theorem knows_nil (store : Store) : Knows [] store := by
  intro k v h; cases h

section

variable {ρ : Env} {a : A} {evm : Frame}

theorem Moves.comes (h : Rel ρ a evm) {a' : A} {w : Bool} {σ : Store} {l : List Log}
    {after : Frame} {ρ' : Env} (same : ρ'.msg = ρ.msg)
    (eq : step TARGET_FORK evm = .ok (.next after)) (moves : Moves ρ' a' w σ l evm after) :
    Comes w σ l evm after :=
  ⟨Reaches.single (.next h.running eq), by rw [moves.rel.message, h.message, same], moves.state,
    moves.sub⟩

theorem Rel.stuck (h : Rel ρ a evm) (fails : StepFails (step TARGET_FORK evm)) : Stuck evm :=
  ⟨evm, .refl _, h.running, fails⟩

/-- One step that writes nothing, then the rest of the run. -/
theorem Steps.follows (h : Rel ρ a evm) {c g : Nat} {act : Act} {w : Bool} {ρ' : Env} {a' : A}
    (steps : Steps c evm (Moves ρ' a' false (storeOf evm.state) [] evm)) (same : ρ'.msg = ρ.msg)
    (rest : ∀ after, Rel ρ' a' after → storeOf after.state = storeOf evm.state →
      weiOf after.state = weiOf evm.state → Follows act w g after) :
    Follows act w (c + g) evm := by
  rcases steps with ⟨short, fails⟩ | ⟨after, eq, -, paid, moves⟩
  · exact (h.stuck fails).follows (.inl (by omega))
  · have wei : weiOf after.state = weiOf evm.state := by
      unfold weiOf; rw [SetsStorage.account moves.state WETH]
    have f := rest after moves.rel (SetsStorage.store moves.state) wei
    have := f.prepend (moves.comes h same eq) paid
    rwa [Act.after_nil] at this

/-- Where the executor stops, the run only reads, if the point is in the closed set. -/
theorem Rel.goto (h : Rel ρ a evm) (wei : U256) :
    Follows ((T.goto 0 a.point).run ρ (storeOf evm.state) wei) false 0 evm := by
  show Follows (if _ then _ else _) false 0 evm
  split
  · rename_i mem
    exact .inr ⟨evm, .refl evm, quiet_of_readsOnly mem h.at_point⟩
  · trivial

/-- **Soundness.** Every real run follows the effect tree: from any frame that matches the symbolic
one, with any gas, in any state, and whatever the callee of a payment does. -/
theorem exec_sound (K : List (Nat × Nat)) (fuel : Nat) : ∀ {ρ : Env} {a : A} {evm : Frame},
    Rel ρ a evm → ρ.msg.currentTarget = WETH → Knows K (storeOf evm.state) →
    Follows ((exec K fuel a).run ρ (storeOf evm.state) (weiOf evm.state))
      (exec K fuel a).writes (exec K fuel a).gas evm := by
  induction fuel with
  | zero => intro ρ a evm h _ _; exact h.goto _
  | succ fuel ih =>
    intro ρ a evm h target known
    have sound := astep_sound h target known
    unfold exec
    revert sound
    cases astep K a with
    | stuck => intro _; exact h.goto _
    | next c a' =>
      intro sound
      refine Follows.add (Steps.follows h sound rfl fun after rel store wei => ?_)
      have := ih rel target (store ▸ known)
      rwa [store, wei] at this
    | branch c e yes no =>
      intro sound
      rcases sound with ⟨short, fails⟩ | ⟨after, eq, -, paid, moves⟩
      · exact (h.stuck fails).follows (.inl (by show _ < c + _; omega))
      · have store := SetsStorage.store moves.state
        have wei : weiOf after.state = weiOf evm.state := by
          unfold weiOf; rw [SetsStorage.account moves.state WETH]
        have f := (ih moves.rel target (store ▸ known)).prepend (moves.comes h rfl eq) paid
        rw [Act.after_nil, store, wei] at f
        show Follows (if e.den ρ = 0 then _ else _) (_ || _) (c + max _ _) evm
        by_cases zero : e.den ρ = 0
        · rw [ite_eq_left zero] at f ⊢
          exact f.mono (fun w => by rw [w, Bool.or_true])
            (Nat.add_le_add_left (Nat.le_max_right _ _) _)
        · rw [ite_eq_right zero] at f ⊢
          exact f.mono (fun w => by rw [w, Bool.true_or])
            (Nat.add_le_add_left (Nat.le_max_left _ _) _)
    | sload c slot a' =>
      intro sound
      dsimp only
      split
      · rename_i ok
        refine Steps.follows h (act := T.run _ _ _ _) (sound ok) rfl fun after rel store wei => ?_
        have := ih rel target (store ▸ known)
        rwa [store, wei] at this
      · exact h.goto _
    | balance c a' =>
      intro sound
      dsimp only
      split
      · rename_i ok
        refine Steps.follows h (act := T.run _ _ _ _) (sound ok) rfl fun after rel store wei => ?_
        have := ih rel target (store ▸ known)
        rwa [store, wei] at this
      · exact h.goto _
    | sstore c slot value a' =>
      intro sound
      dsimp only
      split
      · rename_i empty
        obtain rfl := List.isEmpty_iff.mp empty
        show Follows (if ρ.msg.isStatic = true then .fault else _) true (c + _) evm
        rcases sound with ⟨fails, why⟩ | ⟨dynamic, after, eq, -, paid, moves⟩
        · have stuck := h.stuck fails
          by_cases static : ρ.msg.isStatic = true
          · rw [ite_eq_left static]; exact stuck
          · rw [ite_eq_right static]
            rw [h.message] at why
            rcases why with short | static' | none
            · exact stuck.follows (.inl (by omega))
            · exact absurd static' static
            · exact stuck.follows (.inr ⟨rfl, none⟩)
        · rw [h.message] at dynamic
          rw [ite_eq_right (by rw [dynamic]; exact Bool.false_ne_true)]
          have store := SetsStorage.store moves.state
          have wei : weiOf after.state = weiOf evm.state := by
            unfold weiOf; rw [SetsStorage.account moves.state WETH]
          have f := (ih moves.rel target (knows_nil _)).prepend (moves.comes h rfl eq) paid
          rw [store, wei] at f
          exact f.mono (fun _ => rfl) (Nat.le_refl _)
      · exact h.goto _
    | log c topics data a' =>
      intro sound
      show Follows (if ρ.msg.isStatic = true then .fault else _) _ (c + _) evm
      rcases sound with ⟨fails, why⟩ | ⟨dynamic, after, eq, -, paid, moves⟩
      · have stuck := h.stuck fails
        by_cases static : ρ.msg.isStatic = true
        · rw [ite_eq_left static]; exact stuck
        · rw [ite_eq_right static]
          rw [h.message] at why
          exact stuck.follows (.inl (by have := why.resolve_right static; omega))
      · rw [h.message] at dynamic
        rw [ite_eq_right (by rw [dynamic]; exact Bool.false_ne_true)]
        have store := SetsStorage.store moves.state
        have wei : weiOf after.state = weiOf evm.state := by
          unfold weiOf; rw [SetsStorage.account moves.state WETH]
        have f := (ih moves.rel target (store ▸ known)).prepend (moves.comes h rfl eq) paid
        rw [store, wei] at f
        exact f
    | call c dst value a' =>
      intro sound
      dsimp only
      split
      · rename_i both
        obtain ⟨ok, empty⟩ := Bool.and_eq_true_iff.mp both
        obtain rfl := List.isEmpty_iff.mp empty
        obtain ⟨rfl, parts⟩ := sound ok
        show Follows (if ρ.msg.isStatic = true ∧ value.den ρ ≠ 0 then .fault else _) _
          (50000 + _) evm
        rw [h.message] at parts
        by_cases static : ρ.msg.isStatic = true ∧ value.den ρ ≠ 0
        · rw [ite_eq_left static]
          rcases parts with ⟨fails, -⟩ | ⟨dynamic, -⟩ | ⟨dynamic, -⟩
          · exact h.stuck fails
          · exact absurd static dynamic
          · exact absurd static dynamic
        · rw [ite_eq_right static]
          rcases parts with ⟨fails, short | static' | none⟩ |
            ⟨-, why, after, eq, paid, moves⟩ |
            ⟨-, rich, shallow, sender, receiver, sent, resume, eq, receives, payment, full, spent,
              paid, state, sub, resumes⟩
          · exact (h.stuck fails).follows (.inl (by omega))
          · exact absurd static' static
          · refine .inr ⟨evm, .refl _, h.running, ?_, .inl ⟨fails, ?_⟩⟩
            · rw [h.message]; exact static
            · rw [h.message]; exact none
          · refine .inr ⟨evm, .refl _, h.running, ?_, .inr (.inl ⟨?_, after, eq,
              Moves.comes h (ρ' := ρ.bind a.n 0) rfl eq moves, fun g => by omega, ?_⟩)⟩
            · rw [h.message]; exact static
            · rw [h.message]; exact why
            · have f := ih moves.rel target (knows_nil _)
              have wei : weiOf after.state = weiOf evm.state := by
                unfold weiOf; rw [SetsStorage.account moves.state WETH]
              rwa [SetsStorage.store moves.state, wei] at f
          · refine .inr ⟨evm, .refl _, h.running, ?_, .inr (.inr ⟨rich, ?_, sender, receiver, sent,
              resume, ?_, ?_, payment, spent, fun g => ⟨full (by omega), by omega⟩, state, sub,
              fun child => ?_⟩)⟩
            · rw [h.message]; exact static
            · rw [h.message]; exact shallow
            · rw [h.message]; exact eq
            · rw [h.message]; exact receives
            · obtain ⟨after, eq', rel, state', sub', gas'⟩ := resumes child
              refine ⟨after, eq', rel.running, by rw [rel.message, h.message]; rfl, state', sub',
                gas', ?_⟩
              have f := ih rel target (knows_nil _)
              rw [state'] at f
              exact f
      · exact h.goto _
    | stop =>
      intro sound
      rcases sound with ⟨short, -⟩ | ⟨after, eq, -, paid, halts⟩
      · exact absurd short (Nat.not_lt_zero _)
      · exact .inr ⟨after, ⟨.single (.next h.running eq), halts.message, halts.state, halts.sub⟩,
          halts.running, halts.error, halts.output⟩
    | ret c data =>
      intro sound
      rcases sound with ⟨short, fails⟩ | ⟨after, eq, -, paid, halts⟩
      · exact (h.stuck fails).follows (.inl short)
      · exact .inr ⟨after, ⟨.single (.next h.running eq), halts.message, halts.state, halts.sub⟩,
          halts.running, halts.error, halts.output⟩
    | revert c =>
      intro sound
      rcases sound with ⟨short, fails⟩ | ⟨after, eq, -, paid, halts⟩
      · exact (h.stuck fails).follows (.inl short)
      · exact .inr ⟨after, .single (.next h.running eq), halts.running, halts.error, halts.output⟩

end

end Weth9Verify.Proofs.Exec
