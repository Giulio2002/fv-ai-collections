import AaveV3EthereumVerify.Proofs.Sym.Frame
import EthLib.Execution.Proofs.Evm.Gas.MemoryBound
import EthLib.Execution.Proofs.Evm.Interpreter

/-!
# Symbolic steps (`AaveV3EthereumVerify.Proofs.Sym.Step`)

The parts that all opcodes share: how a step reads its opcode, how it pays, how memory grows and how a new
variable gets its value. Then the opcodes that only move words between the stack, the environment and the
program counter.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Spec

/-- The limits of a run: its code is the one of `p`, and its gas is a word. -/
structure Par.Fits (p : Par) (M : Msg) : Prop where
  code : p.pr.Is M.code
  gas : M.gas < P

variable {p : Par} {M : Msg} {bound : Nat} {Q : Goal} {log0 : Array Log} {s s' : SFrame}
  {e e₀ e₁ : Env} {c : Cfg} {evm after : Frame} {L : Limits} {F : Facts}

/-! ## The growth of memory -/

/-- A bound on the size of memory after a step that touches these ranges. -/
def topAfter (L : Limits) (F : Facts) : List (W × W) → Nat → Nat
  | [], top => top
  | (a, n) :: rs, top => topAfter L F rs
      (bif n.same (.lit 0) then top else max top (ceil32 ((a.range L F).2 + (n.range L F).2)))

/-- The ranges, with the values of their words. -/
def rangesOf (M : Msg) (e : Env) (rs : List (W × W)) : List (U256 × U256) :=
  rs.map fun r => (r.1.eval M e, r.2.eval M e)

theorem topAfter_sound (hL : L.Hold M e) (hF : F.Hold M e) : ∀ {rs : List (W × W)} {size top : Nat},
    size ≤ top → grownSize size (rangesOf M e rs) ≤ topAfter L F rs top
  | [], _, _, h => h
  | (a, n) :: rs, size, top, h => by
    show grownSize (if n.eval M e = 0 then size else
      max size (ceil32 ((a.eval M e).toNat + (n.eval M e).toNat))) (rangesOf M e rs) ≤ topAfter L F rs _
    refine topAfter_sound hL hF ?_
    cases hs : n.same (.lit 0) with
    | true => rw [W.eq_of_same hs]; simpa [W.eval] using h
    | false =>
      have := ceil32_mono (Nat.add_le_add (a.range_has hL hF).2 (n.range_has hL hF).2)
      simp only [Bool.cond_false]
      split <;> omega

/-- The size of memory after it grew for these ranges. -/
def sizeAfter (size : Nat) (ranges : List (U256 × U256)) : Nat :=
  size + (extendMemory size ranges).expandBy

theorem Bill.of_ranges {size cost price C : Nat} {ranges : List (W × W)} (hL : p.L.Hold M e)
    (hF : s.facts.Hold M e) (hmod : size % 32 = 0) (htop : size ≤ s.top) (capA : s.before ≤ p.A)
    (capB : s.since + C + memoryGasCost (topAfter p.L s.facts ranges s.top) ≤ p.B) (hc : cost ≤ C)
    (hprice : price = cost + (extendMemory size (rangesOf M e ranges)).cost)
    (h1 : s'.before = s.before) (h2 : s'.since = s.since + C)
    (h3 : s'.top = topAfter p.L s.facts ranges s.top) :
    Bill p s s' size (sizeAfter size (rangesOf M e ranges)) price := by
  have hm := memoryGasCost_add_expandBy size (rangesOf M e ranges)
  have hs := ceil32_add_expandBy size (rangesOf M e ranges)
  rw [ceil32_of_mod hmod] at hs
  refine ⟨?_, ?_, h1, capA, ?_, ?_⟩
  · unfold sizeAfter; omega
  · unfold sizeAfter; omega
  · rw [h2, h3]; exact capB
  · rw [h3, sizeAfter, hs]; exact topAfter_sound hL hF htop

/-- Memory that is paid for is far smaller than a word can say. -/
theorem size_lt_of_paid (fits : p.Fits M) {size : Nat} (h : memoryGasCost size ≤ M.gas) :
    size < 2 ^ 138 := by
  refine Nat.lt_of_not_le fun big => ?_
  have h1 := memoryGasCost_mono big
  have h2 : 2 ^ 256 ≤ memoryGasCost (2 ^ 138) := by decide +kernel
  have h3 := fits.gas
  unfold P at h3
  omega

/-! ## Values of new variables -/

/-- `e`, with `x` for the word `i`. -/
def Env.setW (e : Env) (i : Nat) (x : U256) : Env := { e with w := fun j => if j = i then x else e.w j }

/-- `e`, with `x` for the return data `k`. -/
def Env.setB (e : Env) (k : Nat) (x : ByteArray) : Env := { e with b := fun j => if j = k then x else e.b j }

theorem Agree.weaken (h : Agree L M s' e₁ e) (nw : s.nw ≤ s'.nw) (nb : s.nb ≤ s'.nb)
    (w : ∀ i < s.nw, e₁.w i = e₀.w i) (b : ∀ k < s.nb, e₁.b k = e₀.b k) : Agree L M s e₀ e :=
  ⟨fun i hi => (h.w i (Nat.lt_of_lt_of_le hi nw)).trans (w i hi),
    fun k hk => (h.b k (Nat.lt_of_lt_of_le hk nb)).trans (b k hk), h.hold⟩

theorem Agree.of_setW {x : U256} (h : Agree L M s' (e₀.setW s.nw x) e) (nw : s'.nw = s.nw + 1)
    (nb : s'.nb = s.nb) : Agree L M s e₀ e ∧ e.w s.nw = x := by
  refine ⟨h.weaken (by omega) (by omega) (fun i hi => ite_eq_right (by omega)) (fun _ _ => rfl), ?_⟩
  exact (h.w s.nw (by omega)).trans (ite_eq_left rfl)

/-- A new variable does not change the return data. -/
theorem Limits.Hold.setW (h : L.Hold M e) (i : Nat) (x : U256) : L.Hold M (e.setW i x) :=
  ⟨h.calldata, h.reply, h.small, h.smallCalldata⟩

theorem Limits.Hold.setB (h : L.Hold M e) (k : Nat) {x : ByteArray} (hx : x.size ≤ L.reply) :
    L.Hold M (e.setB k x) := by
  refine ⟨h.calldata, fun j => ?_, h.small, h.smallCalldata⟩
  show (if j = k then x else e.b j).size ≤ L.reply
  split
  · exact hx
  · exact h.reply j

theorem Agree.of_setB {x : ByteArray} (h : Agree L M s' (e₀.setB s.nb x) e) (nw : s'.nw = s.nw)
    (nb : s'.nb = s.nb + 1) : Agree L M s e₀ e ∧ e.b s.nb = x := by
  refine ⟨h.weaken (by omega) (by omega) (fun _ _ => rfl) (fun k hk => ite_eq_right (by omega)), ?_⟩
  exact (h.b s.nb (by omega)).trans (ite_eq_left rfl)

/-! ## The stack of a frame -/

/-- The real words of the stack are those of the symbolic stack, for all the values of the variables. -/
theorem Sat.stk (h : Sat p M log0 s e₀ c evm) : evm.stack.val = s.stack.map (W.eval M e₀) :=
  (h.val e₀ (.refl h.hold)).stack

/-- The words of the symbolic stack do not depend on the variables that are not known. -/
theorem Sat.words (h : Sat p M log0 s e₀ c evm) (he : Agree p.L M s e₀ e) :
    s.stack.map (W.eval M e) = s.stack.map (W.eval M e₀) :=
  (h.val e he).stack.symm.trans h.stk

/-! ## Reading the opcode -/

/-- The byte of the code at `pc`, as a number. -/
def Prog.byte (pr : Prog) (pc : Nat) : Nat := pr.n >>> (8 * (pr.size - 1 - pc)) % 256

/-- The code has this opcode at the program counter. -/
structure At (p : Par) (s : SFrame) (op : Op) : Prop where
  inside : s.pc < p.pr.size
  decoded : Op.ofByte Spec.F (UInt8.ofNat (p.pr.byte s.pc)) = some op

theorem Prog.Is.getElem {pr : Prog} {code : ByteArray} (h : pr.Is code) {pc : Nat} (hpc : pc < pr.size)
    (hlt : pc < code.size) : code[pc] = UInt8.ofNat (pr.byte pc) := by
  obtain ⟨rfl, -⟩ := h
  rw [NatCode.getElem_ofNat, NatCode.natByte, ite_eq_left hpc, Prog.byte]
  exact UInt8.toNat_inj.mp (by simp)

theorem Prog.Is.size {pr : Prog} {code : ByteArray} (h : pr.Is code) : code.size = pr.size := by
  rw [h.eq, NatCode.size_ofNat]

/-- The step runs the instruction of the opcode. -/
theorem Sat.step_eq (h : Sat p M log0 s e₀ c evm) (fits : p.Fits M) {op : Op} (at_ : At p s op)
    {run : Frame → Except EvmError Frame} (hrun : instruction Spec.F op = some run) :
    step Spec.F evm = .next <$> run evm := by
  have code : p.pr.Is evm.code := h.fix.code ▸ fits.code
  have hlt : evm.pc < evm.code.size := by rw [code.size, h.fix.pc]; exact at_.inside
  refine step_of_instruction hlt ?_ hrun
  rw [code.getElem (h.fix.pc ▸ at_.inside), h.fix.pc]
  exact at_.decoded

theorem charge_next (gas cost : Nat) (f : Nat → Frame) :
    (StepResult.next <$> (GasMeter.charge (Meter := Nat) gas cost).map f : Except EvmError _) =
      if gas < cost then .error .outOfGas else .ok (.next (f (gas - cost))) := by
  simp only [GasMeter.charge]
  split <;> rfl

/-! ## Paying -/

/-- Books `cost` gas and the growth of memory for these ranges, and goes on. -/
def SFrame.pay (p : Par) (s : SFrame) (cost : Nat) (ranges : List (W × W)) (k : SFrame → Tree) : Tree :=
  bif Nat.ble s.before p.A &&
      Nat.ble (s.since + cost + memoryGasCost (topAfter p.L s.facts ranges s.top)) p.B then
    k { s with since := s.since + cost, top := topAfter p.L s.facts ranges s.top }
  else .stuck s.pc

theorem sound_stuck (pc : Nat) : Sound p M log0 bound Q s (.stuck pc) :=
  fun _ e₀ _ _ sat _ _ tree => (tree e₀ (Agree.refl sat.hold)).elim

theorem sound_pay {cost : Nat} {ranges : List (W × W)} {k : SFrame → Tree}
    (h : s.before ≤ p.A → s.since + cost + memoryGasCost (topAfter p.L s.facts ranges s.top) ≤ p.B →
      Sound p M log0 bound Q s
        (k { s with since := s.since + cost, top := topAfter p.L s.facts ranges s.top })) :
    Sound p M log0 bound Q s (s.pay p cost ranges k) := by
  unfold SFrame.pay
  cases hc : (Nat.ble s.before p.A &&
      Nat.ble (s.since + cost + memoryGasCost (topAfter p.L s.facts ranges s.top)) p.B) with
  | false => exact sound_stuck _
  | true =>
    rw [Bool.and_eq_true] at hc
    exact h (Nat.le_of_ble_eq_true hc.1) (Nat.le_of_ble_eq_true hc.2)

/-- What a step has to show when all its runs go on at one place, with the same world. -/
def Goes (p : Par) (M : Msg) (log0 : Array Log) (bound : Nat) (Q : Goal) (s s' : SFrame) (e₀ : Env)
    (c : Cfg) : Prop :=
  ∀ e₁ evm', (∀ e, Agree p.L M s' e₁ e → Agree p.L M s e₀ e) → Sat p M log0 s' e₁ c evm' →
    Covers p M bound Q c.done evm'

theorem sound_cut (h : ∀ e₀ c evm, Sat p M log0 s e₀ c evm → Q.At M c →
    Goes p M log0 bound Q s s' e₀ c → Covers p M bound Q c.done evm) :
    Sound p M log0 bound Q s (.cut s') :=
  fun _ e₀ c evm sat sent cont tree => h e₀ c evm sat sent fun _ _ known sat' =>
    cont _ _ _ _ sat' sent fun e he => tree e (known e he)

/-- A step that touches no memory and no state, and then goes on at one place, with these variables. -/
theorem Sat.plainAt {price C : Nat} (h : Sat p M log0 s e₀ c evm) (sent : Q.At M c)
    (go : ∀ evm', Sat p M log0 s' e₁ c evm' → Covers p M bound Q c.done evm') (known : ∀ e, Agree p.L M s' e₁ e → Agree p.L M s e₀ e)
    (hold : p.L.Hold M e₁)
    (hstep : step Spec.F evm = if evm.gas < price then .error .outOfGas else .ok (.next after))
    (hc : price ≤ C) (capA : s.before ≤ p.A) (capB : s.since + C + memoryGasCost s.top ≤ p.B)
    (same : Same evm after) (gas : after.gas = evm.gas - price) (mem : after.memory = evm.memory)
    (ret : after.returnData = evm.returnData)
    (state : after.state.ReadsAs evm.state) (logs : after.substate.logs = evm.substate.logs)
    (pc : after.pc = s'.pc) (h1 : s'.before = s.before) (h2 : s'.since = s.since + C) (h3 : s'.top = s.top)
    (h4 : s'.mem = s.mem) (h5 : s'.ret = s.ret)
    (stack : ∀ e, Agree p.L M s' e₁ e → after.stack.val = s'.stack.map (W.eval M e))
    (facts : ∀ e, Agree p.L M s' e₁ e → s.facts.Hold M e → s'.facts.Hold M e)
    (gasVars : ∀ e, Agree p.L M s' e₁ e → ∀ i ∈ s'.gasVars, i ∈ s.gasVars ∨ after.gas ≤ (e.w i).toNat) :
    Covers p M bound Q c.done evm := by
  have v := h.val e₀ (.refl h.hold)
  refine h.own sent hstep (Bill.of_ranges (ranges := []) h.hold v.facts v.mem.words h.fix.top capA capB hc
    rfl h1 h2 h3) same gas (fun _ => congrArg _ mem) state logs pc hold (fun enough e he => ?_) (go after)
  have v := h.val e (known e he)
  refine ⟨stack e he, ?_, ?_, facts e he v.facts, fun i hi => ?_⟩
  · rw [mem, h4]; exact v.mem
  · rw [ret, h5]; exact v.ret
  · rcases gasVars e he i hi with hi | hi
    · have := v.gasVars i hi
      omega
    · exact hi

/-- A step that touches no memory and no state, and then goes on at one place. -/
theorem Sat.plain {price C : Nat} (h : Sat p M log0 s e₀ c evm) (sent : Q.At M c)
    (go : Goes p M log0 bound Q s s' e₀ c) (known : ∀ e, Agree p.L M s' e₁ e → Agree p.L M s e₀ e)
    (hold : p.L.Hold M e₁)
    (hstep : step Spec.F evm = if evm.gas < price then .error .outOfGas else .ok (.next after))
    (hc : price ≤ C) (capA : s.before ≤ p.A) (capB : s.since + C + memoryGasCost s.top ≤ p.B)
    (same : Same evm after) (gas : after.gas = evm.gas - price) (mem : after.memory = evm.memory)
    (ret : after.returnData = evm.returnData)
    (state : after.state.ReadsAs evm.state) (logs : after.substate.logs = evm.substate.logs)
    (pc : after.pc = s'.pc) (h1 : s'.before = s.before) (h2 : s'.since = s.since + C) (h3 : s'.top = s.top)
    (h4 : s'.mem = s.mem) (h5 : s'.ret = s.ret)
    (stack : ∀ e, Agree p.L M s' e₁ e → after.stack.val = s'.stack.map (W.eval M e))
    (facts : ∀ e, Agree p.L M s' e₁ e → s.facts.Hold M e → s'.facts.Hold M e)
    (gasVars : ∀ e, Agree p.L M s' e₁ e → ∀ i ∈ s'.gasVars, i ∈ s.gasVars ∨ after.gas ≤ (e.w i).toNat) :
    Covers p M bound Q c.done evm :=
  h.plainAt sent (fun evm' => go e₁ evm' known) known hold hstep hc capA capB same gas mem ret state logs pc
    h1 h2 h3 h4 h5 stack facts gasVars

/-! ## The opcodes that move words only -/

/-- The opcode of a function of one word. -/
def Un.op : Un → Op
  | .iszero => .iszero
  | .not => .not

/-- The opcode of a function of two words. -/
def Bin.op : Bin → Op
  | .add => .add | .mul => .mul | .sub => .sub | .div => .div | .mod => .mod | .exp => .exp
  | .lt => .lt | .gt => .gt | .slt => .slt | .sgt => .sgt | .eq => .eq
  | .and => .and | .or => .or | .xor => .xor | .byte => .byte | .shl => .shl | .shr => .shr | .sar => .sar

/-- A bound on the price of that opcode. -/
def Bin.cost : Bin → Nat
  | .mul => 5 | .div => 5 | .mod => 5 | .exp => 1610 | _ => 3

def Env0.op : Env0 → Op
  | .address => .address | .caller => .caller | .callvalue => .callvalue
  | .calldatasize => .calldatasize | .timestamp => .timestamp

theorem exponentBytes_le (x : U256) : exponentBytes x ≤ 32 := by
  have h : bitLength x.toNat ≤ 256 := by
    unfold bitLength
    split
    · omega
    · rename_i h0
      have := (Nat.log2_lt h0).mpr x.isLt
      omega
  have : (bitLength x.toNat).ceilDiv 8 = (bitLength x.toNat + 7) / 8 := rfl
  unfold exponentBytes
  omega

theorem run_un (f : Un) {x : U256} {rest : List U256} (h : evm.stack.val = x :: rest) :
    ∃ run, instruction Spec.F f.op = some run ∧ run evm = (GasMeter.charge evm.gas 3).map fun gas =>
      { evm with stack := ⟨f.fn x :: rest, length_cons_le (dropped := [x]) h (by simp)⟩,
                 gas, pc := evm.pc + 1 } := by
  cases f <;> exact ⟨_, rfl, unaryOp_cons h⟩

theorem run_bin (f : Bin) {x y : U256} {rest : List U256} (h : evm.stack.val = x :: y :: rest) :
    ∃ run, instruction Spec.F f.op = some run ∧ ∃ price ≤ f.cost,
      run evm = (GasMeter.charge evm.gas price).map fun gas =>
        { evm with stack := ⟨f.fn x y :: rest, length_cons_le (dropped := [x, y]) h (by simp)⟩,
                   gas, pc := evm.pc + 1 } := by
  cases f
  case exp =>
    refine ⟨_, rfl, 10 + 50 * exponentBytes y, ?_, expStep_cons (by decide) h⟩
    have := exponentBytes_le y
    show _ ≤ 1610
    omega
  all_goals exact ⟨_, rfl, _, by decide, binaryOp_cons h⟩

/-- An opcode that only pays and changes the stack and the program counter. -/
theorem sound_plain (fits : p.Fits M) {op : Op} (at_ : At p s op) {C pc' : Nat} {st' : List W}
    (h : ∀ e₀ c evm, Sat p M log0 s e₀ c evm → ∃ run, instruction Spec.F op = some run ∧
      ∃ price ≤ C, ∃ stack' : Stack,
        run evm = (GasMeter.charge evm.gas price).map
          (fun gas => { evm with stack := stack', gas, pc := pc' }) ∧
        ∀ e, Agree p.L M s e₀ e → stack'.val = st'.map (W.eval M e)) :
    Sound p M log0 bound Q s (s.pay p C [] fun s' => .cut { s' with pc := pc', stack := st' }) := by
  refine sound_pay fun capA capB => sound_cut fun e₀ c evm sat sent go => ?_
  obtain ⟨run, hrun, price, hp, stack', hr, hst⟩ := h e₀ c evm sat
  have hstep := sat.step_eq fits at_ hrun
  rw [hr, charge_next] at hstep
  exact sat.plain sent go (fun e he => ⟨he.w, he.b, he.hold⟩) sat.hold hstep hp capA capB
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl (.refl _) rfl rfl
    rfl rfl rfl rfl rfl (fun e he => hst e ⟨he.w, he.b, he.hold⟩) (fun _ _ h => h) (fun _ _ _ h => .inl h)

/-- The words on top of the stack, and the rest. -/
theorem Sat.pop {as st : List W} (sat : Sat p M log0 s e₀ c evm) (hs : s.stack = as ++ st) :
    evm.stack.val = as.map (W.eval M e₀) ++ st.map (W.eval M e₀) ∧
      ∀ e, Agree p.L M s e₀ e → as.map (W.eval M e) = as.map (W.eval M e₀) ∧
        st.map (W.eval M e) = st.map (W.eval M e₀) := by
  have stk := sat.stk
  rw [hs, List.map_append] at stk
  refine ⟨stk, fun e he => ?_⟩
  have w := sat.words he
  rw [hs, List.map_append, List.map_append] at w
  exact List.append_inj w (by simp)

theorem sound_un (fits : p.Fits M) (f : Un) {a : W} {st : List W} (hs : s.stack = a :: st)
    (at_ : At p s f.op) : Sound p M log0 bound Q s
      (s.pay p 3 [] fun s' => .cut { s' with pc := s.pc + 1, stack := .un' f a :: st }) := by
  refine sound_plain fits at_ fun e₀ c evm sat => ?_
  obtain ⟨stk, w⟩ := sat.pop (as := [a]) hs
  obtain ⟨run, hrun, hr⟩ := run_un f stk
  refine ⟨run, hrun, 3, Nat.le_refl _, _, by rw [← sat.fix.pc]; exact hr, fun e he => ?_⟩
  obtain ⟨h1, h2⟩ := w e he
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
  simp only [List.map_cons, W.eval_un', h1, h2]
  rfl

theorem sound_bin (fits : p.Fits M) (f : Bin) {a b : W} {st : List W} (hs : s.stack = a :: b :: st)
    (at_ : At p s f.op) : Sound p M log0 bound Q s
      (s.pay p f.cost [] fun s' => .cut { s' with pc := s.pc + 1, stack := .bin' f a b :: st }) := by
  refine sound_plain fits at_ fun e₀ c evm sat => ?_
  obtain ⟨stk, w⟩ := sat.pop (as := [a, b]) hs
  obtain ⟨run, hrun, price, hp, hr⟩ := run_bin f stk
  refine ⟨run, hrun, price, hp, _, by rw [← sat.fix.pc]; exact hr, fun e he => ?_⟩
  obtain ⟨h1, h2⟩ := w e he
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
  simp only [List.map_cons, W.eval_bin', h1.1, h1.2, h2]
  rfl

theorem sound_pop (fits : p.Fits M) {a : W} {st : List W} (hs : s.stack = a :: st)
    (at_ : At p s .pop) : Sound p M log0 bound Q s
      (s.pay p 2 [] fun s' => .cut { s' with pc := s.pc + 1, stack := st }) := by
  refine sound_plain fits at_ fun e₀ c evm sat => ?_
  obtain ⟨stk, w⟩ := sat.pop (as := [a]) hs
  exact ⟨_, rfl, 2, Nat.le_refl _, _, by rw [← sat.fix.pc]; exact popStep_cons stk, fun e he => (w e he).2.symm⟩

theorem sound_jumpdest (fits : p.Fits M) (at_ : At p s .jumpdest) : Sound p M log0 bound Q s
      (s.pay p 1 [] fun s' => .cut { s' with pc := s.pc + 1, stack := s.stack }) := by
  refine sound_plain fits at_ fun e₀ c evm sat => ?_
  refine ⟨_, rfl, 1, Nat.le_refl _, evm.stack, ?_, fun e he => (sat.val e he).stack⟩
  rw [← sat.fix.pc, jumpdestStep_eq]
  rfl

theorem sound_cdload (fits : p.Fits M) {a : W} {st : List W} (hs : s.stack = a :: st)
    (at_ : At p s .calldataload) : Sound p M log0 bound Q s
      (s.pay p 3 [] fun s' => .cut { s' with pc := s.pc + 1, stack := .cdload a :: st }) := by
  refine sound_plain fits at_ fun e₀ c evm sat => ?_
  obtain ⟨stk, w⟩ := sat.pop (as := [a]) hs
  refine ⟨_, rfl, 3, Nat.le_refl _, _, by rw [← sat.fix.pc]; exact calldataloadStep_cons stk, fun e he => ?_⟩
  obtain ⟨h1, h2⟩ := w e he
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
  simp only [List.map_cons, W.eval, h1, h2, sat.fix.message]
  rfl

/-! ### Pushes -/

theorem pushWord_eq {evm : Frame} (room : evm.stack.val.length < STACK_LIMIT) (x : U256) :
    pushWord evm x = .ok { evm with stack := ⟨x :: evm.stack.val, room⟩ } := by
  have : ¬evm.stack.val.length = STACK_LIMIT := Nat.ne_of_lt room
  simp [pushWord, Stack.push, this, bind, Except.bind, pure, Except.pure]

theorem readFrame_eq (cost : Nat) (value : Frame → U256) {evm : Frame}
    (room : evm.stack.val.length < STACK_LIMIT) :
    readFrame cost value evm = (GasMeter.charge evm.gas cost).map fun gas =>
      { evm with stack := ⟨value { evm with gas } :: evm.stack.val, room⟩, gas, pc := evm.pc + 1 } := by
  unfold readFrame chargeGas
  cases h : GasMeter.charge evm.gas cost with
  | error x => rfl
  | ok gas =>
    simp only [bind, Except.bind, pure, Except.pure, Except.map]
    rw [pushWord_eq (evm := { evm with gas }) room]
    rfl

/-- The same, for a value that does not depend on the gas. -/
theorem readFrame_const (cost : Nat) (value : Frame → U256) {evm : Frame}
    (room : evm.stack.val.length < STACK_LIMIT) (h : ∀ gas, value { evm with gas } = value evm) :
    readFrame cost value evm = (GasMeter.charge evm.gas cost).map fun gas =>
      { evm with stack := ⟨value evm :: evm.stack.val, room⟩, gas, pc := evm.pc + 1 } := by
  rw [readFrame_eq cost value room]
  simp only [h]

/-- Pushes a word, if there is room. -/
def SFrame.push (p : Par) (s : SFrame) (cost pc' : Nat) (w : W) : Tree :=
  bif Nat.blt s.stack.length 1024 then
    s.pay p cost [] fun s' => .cut { s' with pc := pc', stack := w :: s.stack }
  else .stuck s.pc

theorem sound_push (fits : p.Fits M) {op : Op} (at_ : At p s op) {C pc' : Nat} {w : W}
    (h : ∀ e₀ c evm, Sat p M log0 s e₀ c evm → ∀ room : evm.stack.val.length < STACK_LIMIT,
      ∃ run, instruction Spec.F op = some run ∧ ∃ price ≤ C, ∃ x : U256,
        run evm = (GasMeter.charge evm.gas price).map
          (fun gas => { evm with stack := ⟨x :: evm.stack.val, room⟩, gas, pc := pc' }) ∧
        ∀ e, Agree p.L M s e₀ e → x = w.eval M e) :
    Sound p M log0 bound Q s (s.push p C pc' w) := by
  unfold SFrame.push
  cases hl : Nat.blt s.stack.length 1024 with
  | false => exact sound_stuck _
  | true =>
    refine sound_plain fits at_ fun e₀ c evm sat => ?_
    have room : evm.stack.val.length < STACK_LIMIT := by
      rw [sat.stk, List.length_map]; exact Nat.le_of_ble_eq_true hl
    obtain ⟨run, hrun, price, hp, x, hr, hx⟩ := h e₀ c evm sat room
    refine ⟨run, hrun, price, hp, _, hr, fun e he => ?_⟩
    rw [List.map_cons, ← hx e he, ← (sat.val e he).stack]

theorem sound_env (fits : p.Fits M) (x : Env0) (at_ : At p s x.op) :
    Sound p M log0 bound Q s (s.push p 2 (s.pc + 1) (.env x)) := by
  refine sound_push fits at_ fun e₀ c evm sat room => ?_
  cases x <;> refine ⟨_, rfl, 2, Nat.le_refl _, _,
      by rw [← sat.fix.pc]; exact readFrame_const _ _ room fun _ => rfl, fun e he => ?_⟩ <;>
    simp only [W.eval, Env0.eval, sat.fix.message]

theorem sound_pushN (fits : p.Fits M) (n : Fin 33) (hin : s.pc + n < p.pr.size) (at_ : At p s (.push n)) :
    Sound p M log0 bound Q s (s.push p 3 (s.pc + 1 + n) (.lit (p.pr.read (s.pc + 1) n))) := by
  refine sound_push fits at_ fun e₀ c evm sat room => ?_
  refine ⟨pushN n, rfl, if n.val = 0 then 2 else 3, by split <;> omega, pushData evm.code evm.pc n, ?_,
    fun e he => ?_⟩
  · unfold pushN chargeGas
    show _ = (GasMeter.charge evm.gas (if n.val = 0 then OPCODE_PUSH0 else OPCODE_PUSH)).map _
    cases h : GasMeter.charge evm.gas (if n.val = 0 then OPCODE_PUSH0 else OPCODE_PUSH) with
    | error x => rfl
    | ok gas =>
      simp only [bind, Except.bind, pure, Except.pure, Except.map]
      rw [pushWord_eq (evm := { evm with gas }) room]
      simp only [advance, sat.fix.pc, Nat.add_assoc]
  · rw [sat.fix.code, sat.fix.pc, fits.code.pushData hin]
    rfl

theorem sound_rsize (fits : p.Fits M) (at_ : At p s .returndatasize) :
    Sound p M log0 bound Q s (s.push p 2 (s.pc + 1) (match s.ret with
      | none => .lit 0
      | some k => .rsize k)) := by
  refine sound_push fits at_ fun e₀ c evm sat room => ?_
  refine ⟨_, rfl, 2, Nat.le_refl _, _,
    by rw [← sat.fix.pc]; exact readFrame_const _ _ room fun _ => rfl, fun e he => ?_⟩
  have h := (sat.val e he).ret
  revert h
  cases s.ret <;> (intro h; rw [h]; rfl)

theorem sound_dup (fits : p.Fits M) (n : Fin 16) {a : W} (ha : s.stack[n.val]? = some a)
    (at_ : At p s (.dup n)) : Sound p M log0 bound Q s (s.push p 3 (s.pc + 1) a) := by
  refine sound_push fits at_ fun e₀ c evm sat room => ?_
  have hx : ∀ e, Agree p.L M s e₀ e → evm.stack.val[n.val]? = some (a.eval M e) := fun e he => by
    rw [(sat.val e he).stack, List.getElem?_map, ha]; rfl
  refine ⟨dupN n, rfl, 3, Nat.le_refl _, a.eval M e₀, ?_, fun e he => ?_⟩
  · unfold dupN chargeGas
    show _ = (GasMeter.charge evm.gas OPCODE_DUP).map _
    cases h : GasMeter.charge evm.gas OPCODE_DUP with
    | error x => rfl
    | ok gas =>
      simp only [bind, Except.bind, pure, Except.pure, Except.map, hx e₀ (.refl sat.hold)]
      rw [pushWord_eq (evm := { evm with gas }) room]
      simp only [advance, sat.fix.pc]
  · exact Option.some.inj ((hx e₀ (.refl sat.hold)).symm.trans (hx e he))

theorem sound_swap (fits : p.Fits M) (n : Fin 16) {a b : W} {st : List W} (hs : s.stack = a :: st)
    (hb : st[n.val]? = some b) (at_ : At p s (.swap n)) : Sound p M log0 bound Q s
      (s.pay p 3 [] fun s' => .cut { s' with pc := s.pc + 1, stack := b :: st.set n.val a }) := by
  refine sound_plain fits at_ fun e₀ c evm sat => ?_
  obtain ⟨stk, w⟩ := sat.pop (as := [a]) hs
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at stk
  have hb' : (st.map (W.eval M e₀))[n.val]? = some (b.eval M e₀) := by rw [List.getElem?_map, hb]; rfl
  have full : evm.stack = ⟨a.eval M e₀ :: st.map (W.eval M e₀), stk ▸ evm.stack.property⟩ := Subtype.ext stk
  refine ⟨swapN n, rfl, 3, Nat.le_refl _,
    ⟨b.eval M e₀ :: (st.map (W.eval M e₀)).set n.val (a.eval M e₀), by
      have := evm.stack.property
      rw [stk] at this
      simpa using this⟩, ?_, fun e he => ?_⟩
  · unfold swapN chargeGas
    show _ = (GasMeter.charge evm.gas OPCODE_SWAP).map _
    cases h : GasMeter.charge evm.gas OPCODE_SWAP with
    | error x => rfl
    | ok gas =>
      simp only [bind, Except.bind, pure, Except.pure, Except.map, full, hb', advance, sat.fix.pc]
  · obtain ⟨h1, h2⟩ := w e he
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
    have h3 : b.eval M e = b.eval M e₀ := by
      have h4 : (st.map (W.eval M e))[n.val]? = some (b.eval M e) := by rw [List.getElem?_map, hb]; rfl
      rw [h2, hb'] at h4
      exact (Option.some.inj h4).symm
    rw [List.map_cons, List.map_set, h1, h2, h3]

end AaveV3EthereumVerify.Proofs.Sym
