import AaveV3EthereumVerify.Proofs.Sym.Step

/-!
# Symbolic memory opcodes (`AaveV3EthereumVerify.Proofs.Sym.MemOps`)

MLOAD, MSTORE, the copies, KECCAK256, LOG, RETURN and REVERT.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address toAddressMasked byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Spec

variable {p : Par} {M : Msg} {bound : Nat} {Q : Goal} {log0 : Array Log} {s s' : SFrame}
  {e e₀ e₁ : Env} {c : Cfg} {evm after : Frame} {L : Limits} {F : Facts}

/-! ## Memory after it grew -/

/-- Memory after it grew for these ranges. -/
def grow (memory : ByteArray) (ranges : List (U256 × U256)) : ByteArray :=
  memoryExtend memory (extendMemory memory.size ranges).expandBy

/-- The gas for that growth. -/
def growCost (memory : ByteArray) (ranges : List (U256 × U256)) : Nat :=
  (extendMemory memory.size ranges).cost

/-- What holds of memory once the growth is paid. -/
structure Grown (p : Par) (M : Msg) (s : SFrame) (e₀ : Env) (ranges : List (U256 × U256))
    (memory : ByteArray) : Prop where
  size : memory.size < 2 ^ 138
  is : ∀ e, Agree p.L M s e₀ e → Mem.Is M e s.mem memory
  fits : ∀ r ∈ ranges, r.2.toNat = 0 ∨ r.1.toNat + r.2.toNat ≤ memory.size

theorem Grown.small {ranges : List (U256 × U256)} {memory : ByteArray} (g : Grown p M s e₀ ranges memory) :
    memory.size < 2 ^ 255 := Nat.lt_trans g.size (by decide)

theorem Sat.grown (sat : Sat p M log0 s e₀ c evm) (fits : p.Fits M) {ranges : List (U256 × U256)}
    {cost : Nat} (enough : cost + growCost evm.memory ranges ≤ evm.gas) :
    Grown p M s e₀ ranges (grow evm.memory ranges) := by
  have size : (grow evm.memory ranges).size =
      evm.memory.size + (extendMemory evm.memory.size ranges).expandBy := size_memoryExtend ..
  refine ⟨?_, fun e he => (sat.val e he).mem.extend ranges, fun r hr => ?_⟩
  · refine size_lt_of_paid fits ?_
    have h1 := memoryGasCost_add_expandBy evm.memory.size ranges
    have h2 := sat.fix.fits
    unfold growCost at enough
    rw [size]
    omega
  · by_cases h0 : r.2 = 0
    · exact .inl (by rw [h0]; rfl)
    · right
      rw [size]
      exact le_add_expandBy_of_mod (sat.val e₀ (.refl sat.hold)).mem.words ranges r hr h0

/-- A step that pays for memory too, and then goes on at one place, with more facts. -/
theorem Sat.touchLearn {cost C : Nat} (rs : List (W × W)) {ranges : List (U256 × U256)}
    (hr : rangesOf M e₀ rs = ranges) (h : Sat p M log0 s e₀ c evm) (fits : p.Fits M)
    (sent : Q.At M c) (go : Goes p M log0 bound Q s s' e₀ c)
    (known : ∀ e, Agree p.L M s' e₁ e → Agree p.L M s e₀ e) (hold : p.L.Hold M e₁)
    (hstep : step Spec.F evm = if evm.gas < cost + growCost evm.memory ranges then
      .error .outOfGas else .ok (.next after))
    (hc : cost ≤ C) (capA : s.before ≤ p.A)
    (capB : s.since + C + memoryGasCost (topAfter p.L s.facts rs s.top) ≤ p.B)
    (same : Same evm after) (gas : after.gas = evm.gas - (cost + growCost evm.memory ranges))
    (ret : after.returnData = evm.returnData)
    (state : after.state.ReadsAs evm.state) (logs : after.substate.logs = evm.substate.logs)
    (pc : after.pc = s'.pc) (h1 : s'.before = s.before) (h2 : s'.since = s.since + C)
    (h3 : s'.top = topAfter p.L s.facts rs s.top) (h5 : s'.ret = s.ret)
    (gasVars : s'.gasVars = s.gasVars)
    (facts : Grown p M s e₀ ranges (grow evm.memory ranges) → ∀ e, Agree p.L M s' e₁ e → s.facts.Hold M e →
      s'.facts.Hold M e)
    (rest : Grown p M s e₀ ranges (grow evm.memory ranges) →
      after.memory.size = (grow evm.memory ranges).size ∧ ∀ e, Agree p.L M s' e₁ e →
        after.stack.val = s'.stack.map (W.eval M e) ∧ Mem.Is M e s'.mem after.memory) :
    Covers p M bound Q c.done evm := by
  subst hr
  have v := h.val e₀ (.refl h.hold)
  refine h.own sent hstep (Bill.of_ranges (ranges := rs) h.hold v.facts v.mem.words h.fix.top capA capB hc
    rfl h1 h2 h3) same gas (fun enough => ?_) state logs pc hold (fun enough e he => ?_) (go e₁ after known)
  · rw [(rest (h.grown fits enough)).1]
    exact size_memoryExtend ..
  · obtain ⟨stk, mem⟩ := (rest (h.grown fits enough)).2 e he
    have v := h.val e (known e he)
    refine ⟨stk, mem, by rw [ret, h5]; exact v.ret, facts (h.grown fits enough) e he v.facts, fun i hi => ?_⟩
    rw [gasVars] at hi
    have := v.gasVars i hi
    omega

/-- A step that pays for memory too, and then goes on at one place. -/
theorem Sat.touch {cost C : Nat} (rs : List (W × W)) {ranges : List (U256 × U256)}
    (hr : rangesOf M e₀ rs = ranges) (h : Sat p M log0 s e₀ c evm) (fits : p.Fits M)
    (sent : Q.At M c) (go : Goes p M log0 bound Q s s' e₀ c)
    (known : ∀ e, Agree p.L M s' e₁ e → Agree p.L M s e₀ e) (hold : p.L.Hold M e₁)
    (hstep : step Spec.F evm = if evm.gas < cost + growCost evm.memory ranges then
      .error .outOfGas else .ok (.next after))
    (hc : cost ≤ C) (capA : s.before ≤ p.A)
    (capB : s.since + C + memoryGasCost (topAfter p.L s.facts rs s.top) ≤ p.B)
    (same : Same evm after) (gas : after.gas = evm.gas - (cost + growCost evm.memory ranges))
    (ret : after.returnData = evm.returnData)
    (state : after.state.ReadsAs evm.state) (logs : after.substate.logs = evm.substate.logs)
    (pc : after.pc = s'.pc) (h1 : s'.before = s.before) (h2 : s'.since = s.since + C)
    (h3 : s'.top = topAfter p.L s.facts rs s.top) (h5 : s'.ret = s.ret)
    (facts : s'.facts = s.facts) (gasVars : s'.gasVars = s.gasVars)
    (rest : Grown p M s e₀ ranges (grow evm.memory ranges) →
      after.memory.size = (grow evm.memory ranges).size ∧ ∀ e, Agree p.L M s' e₁ e →
        after.stack.val = s'.stack.map (W.eval M e) ∧ Mem.Is M e s'.mem after.memory) :
    Covers p M bound Q c.done evm :=
  Sat.touchLearn rs hr h fits sent go known hold hstep hc capA capB same gas ret state logs pc h1 h2 h3 h5 gasVars
    (fun _ _ _ hF => by rw [facts]; exact hF) rest

/-! ## Unknown bytes -/

/-- `size` bytes of memory from `a`, if they are within the limit, and nothing if not. -/
def heldBytes (limit : Nat) (memory : ByteArray) (a size : Nat) : ByteArray :=
  if size ≤ limit then bufferBytes memory a size else .empty

theorem size_heldBytes (limit : Nat) (memory : ByteArray) (a size : Nat) :
    (heldBytes limit memory a size).size ≤ limit := by
  unfold heldBytes
  split
  · rwa [size_bufferBytes]
  · exact Nat.zero_le _

/-- Bytes of memory that are paid for are within a limit of `2 ^ 138`. -/
theorem Grown.held {ranges : List (U256 × U256)} {memory old : ByteArray} (g : Grown p M s e₀ ranges memory)
    (wide : 2 ^ 138 ≤ p.L.reply) {a n : U256} (hr : (a, n) ∈ ranges)
    (same : ∀ i, byteAtOrZero memory i = byteAtOrZero old i) :
    heldBytes p.L.reply old a.toNat n.toNat = memoryReadBytes memory a.toNat n.toNat := by
  have fit : n.toNat = 0 ∨ a.toNat + n.toNat ≤ memory.size := g.fits (a, n) hr
  have short : n.toNat ≤ p.L.reply := by
    have := g.size
    omega
  rw [heldBytes, ite_eq_left short]
  rcases Nat.eq_zero_or_pos n.toNat with h0 | h0
  · rw [h0]
    exact ByteArray.size_eq_zero_iff.mp (size_bufferBytes _ _ 0)
  · have fit : a.toNat + n.toNat ≤ memory.size := by omega
    refine EthLib.Base.eq_of_byteAtOrZero ?_ fun i => ?_
    · rw [size_memoryReadBytes fit, size_bufferBytes]
    · rw [byteAtOrZero_memoryReadBytes fit, byteAtOrZero_bufferBytes, same]

/-- A buffer that is read from its start in full. -/
theorem bufferBytes_all (x : ByteArray) : bufferBytes x 0 x.size = x := by
  refine EthLib.Base.eq_of_byteAtOrZero (size_bufferBytes ..) fun i => ?_
  rw [byteAtOrZero_bufferBytes, Nat.zero_add]
  split
  · rfl
  · exact (EthLib.Base.byteAtOrZero_of_size_le (by omega)).symm

/-! ## MLOAD and MSTORE -/

theorem word_ne_zero : ¬(32 : U256).toNat = 0 := by decide

theorem Grown.word {x : U256} {memory : ByteArray} (g : Grown p M s e₀ [(x, 32)] memory) :
    x.toNat + 32 ≤ memory.size :=
  (g.fits (x, 32) (List.mem_singleton.mpr rfl)).resolve_left word_ne_zero

theorem size_store {memory : ByteArray} {i : Nat} (x : U256) (h : i + 32 ≤ memory.size) :
    (memoryWrite memory i (wordBytes x)).size = memory.size :=
  size_memoryWrite_of_fit fun _ => by rw [size_wordBytes']; exact h

theorem mloadStep_eq {x : U256} {rest : List U256} (h : evm.stack.val = x :: rest) :
    mloadStep evm = (GasMeter.charge evm.gas (3 + growCost evm.memory [(x, 32)])).map fun gas =>
      { evm with
        stack := ⟨loadWord (memoryReadBytes (grow evm.memory [(x, 32)]) x.toNat 32) 0 32 :: rest,
          length_cons_le (dropped := [x]) h (by simp)⟩
        gas
        memory := grow evm.memory [(x, 32)]
        pc := evm.pc + 1 } := mloadStep_cons h

theorem mstoreStep_eq {x y : U256} {rest : List U256} (h : evm.stack.val = x :: y :: rest) :
    mstoreStep evm = (GasMeter.charge evm.gas (3 + growCost evm.memory [(x, 32)])).map fun gas =>
      { evm with
        stack := ⟨rest, by
          have := evm.stack.property
          rw [h, List.length_cons, List.length_cons] at this
          omega⟩
        gas
        memory := memoryWrite (grow evm.memory [(x, 32)]) x.toNat (wordBytes y)
        pc := evm.pc + 1 } := mstoreStep_cons h

def SFrame.mload (p : Par) (s : SFrame) (a : W) (st : List W) : Tree :=
  s.pay p 3 [(a, .lit 32)] fun s' =>
    match Mem.load p.L s.facts p.pr s.mem a with
    | some v => .cut { s' with pc := s.pc + 1, stack := v :: st }
    | none => bif p.loose then .cut { s' with pc := s.pc + 1, stack := .var s.nw :: st, nw := s.nw + 1 }
      else .stuck s.pc

theorem sound_mload (fits : p.Fits M) {a : W} {st : List W} (hs : s.stack = a :: st)
    (at_ : At p s .mload) : Sound p M log0 bound Q s (s.mload p a st) := by
  refine sound_pay fun capA capB => ?_
  cases hv : Mem.load p.L s.facts p.pr s.mem a with
  | none =>
    cases p.loose with
    | false => exact sound_stuck _
    | true =>
      refine sound_cut fun e₀ c evm sat sent go => ?_
      obtain ⟨stk, w⟩ := sat.pop (as := [a]) hs
      have hstep := sat.step_eq fits at_ (run := mloadStep) rfl
      rw [mloadStep_eq stk, charge_next] at hstep
      refine Sat.touch [(a, .lit 32)] (e₁ := e₀.setW s.nw (loadWord (memoryReadBytes
          (grow evm.memory [(a.eval M e₀, 32)]) (a.eval M e₀).toNat 32) 0 32)) rfl sat fits sent go
        (fun e he => (he.of_setW (s := s) rfl rfl).1) (sat.hold.setW ..)
        hstep (Nat.le_refl 3) capA capB ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (.refl _) rfl
        (congrArg (· + 1) sat.fix.pc) rfl rfl rfl rfl rfl rfl fun g => ⟨rfl, fun e he => ?_⟩
      obtain ⟨he, hx⟩ := he.of_setW (s := s) rfl rfl
      refine ⟨?_, g.is e he⟩
      show _ :: _ = e.w s.nw :: st.map (W.eval M e)
      rw [hx, (w e he).2]
      rfl
  | some v =>
    refine sound_cut fun e₀ c evm sat sent go => ?_
    obtain ⟨stk, w⟩ := sat.pop (as := [a]) hs
    have hstep := sat.step_eq fits at_ (run := mloadStep) rfl
    rw [mloadStep_eq stk, charge_next] at hstep
    refine Sat.touch [(a, .lit 32)] rfl sat fits sent go (fun e he => ⟨he.w, he.b, he.hold⟩) sat.hold
      hstep (Nat.le_refl 3) capA capB ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (.refl _) rfl
      (congrArg (· + 1) sat.fix.pc) rfl rfl rfl rfl rfl rfl fun g => ⟨rfl, fun e he => ⟨?_, ?_⟩⟩
    · obtain ⟨h1, h2⟩ := w e ⟨he.w, he.b, he.hold⟩
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
      have he : Agree p.L M s e₀ e := ⟨he.w, he.b, he.hold⟩
      have := (g.is e he).load he.hold (sat.val e he).facts fits.code g.small (by
        rw [h1]; exact g.word) hv
      rw [h1] at this
      show loadWord (memoryReadBytes _ (a.eval M e₀).toNat 32) 0 32 :: _ = v.eval M e :: _
      rw [← this, ← h2]
      rfl
    · exact g.is e ⟨he.w, he.b, he.hold⟩

theorem sound_mstore (fits : p.Fits M) {a v : W} {st : List W} (hs : s.stack = a :: v :: st)
    (at_ : At p s .mstore) : Sound p M log0 bound Q s (s.pay p 3 [(a, .lit 32)] fun s' =>
      .cut { s' with pc := s.pc + 1, stack := st, mem := (a, .word v) :: Mem.forget a s.mem }) := by
  refine sound_pay fun capA capB => sound_cut fun e₀ c evm sat sent go => ?_
  obtain ⟨stk, w⟩ := sat.pop (as := [a, v]) hs
  have hstep := sat.step_eq fits at_ (run := mstoreStep) rfl
  rw [mstoreStep_eq stk, charge_next] at hstep
  refine Sat.touch [(a, .lit 32)] rfl sat fits sent go (fun e he => ⟨he.w, he.b, he.hold⟩) sat.hold
    hstep (Nat.le_refl 3) capA capB ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (.refl _) rfl
    (congrArg (· + 1) sat.fix.pc) rfl rfl rfl rfl rfl rfl fun g => ?_
  refine ⟨size_store _ g.word, fun e he => ?_⟩
  have he : Agree p.L M s e₀ e := ⟨he.w, he.b, he.hold⟩
  obtain ⟨h1, h2⟩ := w e he
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
  refine ⟨h2.symm, ?_⟩
  have := (g.is e he).store (a := a) (v := v) (by rw [h1.1]; exact g.word)
  rw [h1.1, h1.2] at this
  exact this

/-! ## The copies -/

def SFrame.copy (p : Par) (s : SFrame) (src : Src) (d o n : W) (st : List W) : Tree :=
  s.pay p (3 + 3 * wordCount (n.range p.L s.facts).2) [(d, n)] fun s' =>
    .cut { s' with
      pc := s.pc + 1, stack := st
      mem := bif n.same (.lit 0) then s.mem else (d, .data src o n) :: s.mem }

/-- The bytes that CALLDATACOPY or CODECOPY reads. -/
def Src.inFrame (evm : Frame) : Src → ByteArray
  | .calldata => evm.message.calldata
  | _ => evm.code

theorem copied_is {m : Mem} {memory data : ByteArray} {src : Src} {d o n : W} (hm : Mem.Is M e m memory)
    (fit : (n.eval M e).toNat = 0 ∨ (d.eval M e).toNat + (n.eval M e).toNat ≤ memory.size)
    (size : data.size = (n.eval M e).toNat)
    (bytes : ∀ j < (n.eval M e).toNat, byteAtOrZero data j =
      byteAtOrZero (src.bytes M e) ((o.eval M e).toNat + j)) :
    Mem.Is M e (bif n.same (.lit 0) then m else (d, .data src o n) :: m)
      (memoryWrite memory (d.eval M e).toNat data) := by
  cases hn : n.same (.lit 0) with
  | true =>
    have : (n.eval M e).toNat = 0 := by rw [W.eq_of_same hn]; rfl
    rw [this] at size
    simp only [memoryWrite, size, ite_true, Bool.cond_true]
    exact hm
  | false => exact hm.write (c := .data src o n) size bytes fit

theorem copyToMemory_eq {base : Nat} {data : ByteArray} {x y z : U256} {rest : List U256}
    (h : evm.stack.val = x :: y :: z :: rest) :
    copyToMemory base data evm =
      (GasMeter.charge evm.gas (base + 3 * wordCount z.toNat + growCost evm.memory [(x, z)])).map
        fun gas => { evm with
          stack := ⟨rest, by
            have := evm.stack.property
            rw [h, List.length_cons, List.length_cons, List.length_cons] at this
            omega⟩
          gas
          memory := memoryWrite (grow evm.memory [(x, z)]) x.toNat (bufferBytes data y.toNat z.toNat)
          pc := evm.pc + 1 } := copyToMemory_cons h

theorem returndatacopyStep_eq {x y z : U256} {rest : List U256}
    (h : evm.stack.val = x :: y :: z :: rest) (fit : y.toNat + z.toNat ≤ evm.returnData.size) :
    returndatacopyStep evm =
      (GasMeter.charge evm.gas (3 + 3 * wordCount z.toNat + growCost evm.memory [(x, z)])).map
        fun gas => { evm with
          stack := ⟨rest, by
            have := evm.stack.property
            rw [h, List.length_cons, List.length_cons, List.length_cons] at this
            omega⟩
          gas
          memory := memoryWrite (grow evm.memory [(x, z)]) x.toNat
            (memoryReadBytes evm.returnData y.toNat z.toNat)
          pc := evm.pc + 1 } := returndatacopyStep_cons h fit

theorem sound_copy (fits : p.Fits M) {src : Src} {op : Op} {base : Nat} {d o n : W} {st : List W}
    (hs : s.stack = d :: o :: n :: st) (at_ : At p s op) (hbase : base = 3)
    (hrun : instruction (Meter := Nat) Spec.F op =
      some fun evm => copyToMemory base (src.inFrame evm) evm) (hsrc : src = .calldata ∨ src = .code) :
    Sound p M log0 bound Q s (s.copy p src d o n st) := by
  refine sound_pay fun capA capB => sound_cut fun e₀ c evm sat sent go => ?_
  obtain ⟨stk, w⟩ := sat.pop (as := [d, o, n]) hs
  have hstep := sat.step_eq fits at_ hrun
  rw [copyToMemory_eq stk, charge_next] at hstep
  have v := sat.val e₀ (.refl sat.hold)
  have hn := wordCount_mono (n.range_has sat.hold v.facts).2
  have hdata : ∀ e, src.inFrame evm = src.bytes M e := fun e => by
    rcases hsrc with rfl | rfl
    · exact congrArg Message.calldata sat.fix.message
    · exact sat.fix.code
  have hcost : base + 3 * wordCount (n.eval M e₀).toNat ≤
      3 + 3 * wordCount (n.range p.L s.facts).2 := by omega
  refine Sat.touch [(d, n)] rfl sat fits sent go (fun e he => ⟨he.w, he.b, he.hold⟩) sat.hold
    hstep hcost capA capB ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (.refl _) rfl
    (congrArg (· + 1) sat.fix.pc) rfl rfl rfl rfl rfl rfl fun g => ?_
  have fit := g.fits (d.eval M e₀, n.eval M e₀) (List.mem_singleton.mpr rfl)
  refine ⟨size_memoryWrite_of_fit fun hne => ?_, fun e he => ?_⟩
  · have size := size_bufferBytes (src.inFrame evm) (o.eval M e₀).toNat (n.eval M e₀).toNat
    exact (Nat.add_le_add_left (Nat.le_of_eq size) _).trans
      (fit.resolve_left fun h => hne (size.trans h))
  · have he : Agree p.L M s e₀ e := ⟨he.w, he.b, he.hold⟩
    obtain ⟨h1, h2⟩ := w e he
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
    obtain ⟨h1, h3, h4⟩ := h1
    refine ⟨h2.symm, ?_⟩
    have := copied_is (src := src) (d := d) (o := o) (n := n) (g.is e he)
      (data := bufferBytes (src.bytes M e) (o.eval M e).toNat (n.eval M e).toNat)
      (by rw [h1, h4]; exact fit) (size_bufferBytes ..)
      (fun j hj => by rw [byteAtOrZero_bufferBytes, ite_eq_left hj])
    rw [h1, h3, h4, ← hdata e] at this
    exact this

def SFrame.rcopy (p : Par) (s : SFrame) (d o n : W) (st : List W) : Tree :=
  match s.ret with
  | none => .stuck s.pc
  | some k =>
    bif o.same (.lit 0) && n.le p.L s.facts (.rsize k) then s.copy p (.ret k) d o n st else .stuck s.pc

theorem sound_rcopy (fits : p.Fits M) {d o n : W} {st : List W}
    (hs : s.stack = d :: o :: n :: st) (at_ : At p s .returndatacopy) :
    Sound p M log0 bound Q s (s.rcopy p d o n st) := by
  unfold SFrame.rcopy
  cases hk : s.ret with
  | none => exact sound_stuck _
  | some k =>
    simp only
    cases hc : (o.same (.lit 0) && n.le p.L s.facts (.rsize k)) with
    | false => exact sound_stuck _
    | true =>
      rw [Bool.cond_true]
      rw [Bool.and_eq_true] at hc
      refine sound_pay fun capA capB => sound_cut fun e₀ c evm sat sent go => ?_
      obtain ⟨stk, w⟩ := sat.pop (as := [d, o, n]) hs
      have v := sat.val e₀ (.refl sat.hold)
      have hret : ∀ e, Agree p.L M s e₀ e → evm.returnData = e.b k := fun e he => by
        have := (sat.val e he).ret
        rwa [hk] at this
      have fitR : (o.eval M e₀).toNat + (n.eval M e₀).toNat ≤ evm.returnData.size := by
        have h1 := W.le_sound sat.hold v.facts hc.2
        rw [sat.hold.rsize k] at h1
        rw [W.eq_of_same hc.1, hret e₀ (.refl sat.hold)]
        show (0 : Nat) + _ ≤ _
        omega
      have hstep := sat.step_eq fits at_ (run := returndatacopyStep) rfl
      rw [returndatacopyStep_eq stk fitR, charge_next] at hstep
      have hn := wordCount_mono (n.range_has sat.hold v.facts).2
      have hcost : 3 + 3 * wordCount (n.eval M e₀).toNat ≤
          3 + 3 * wordCount (n.range p.L s.facts).2 := by omega
      refine Sat.touch [(d, n)] rfl sat fits sent go (fun e he => ⟨he.w, he.b, he.hold⟩) sat.hold
        hstep hcost capA capB ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (.refl _) rfl
        (congrArg (· + 1) sat.fix.pc) rfl rfl rfl rfl rfl rfl fun g => ?_
      have fit := g.fits (d.eval M e₀, n.eval M e₀) (List.mem_singleton.mpr rfl)
      have size := size_memoryReadBytes fitR
      refine ⟨size_memoryWrite_of_fit fun hne => ?_, fun e he => ?_⟩
      · exact (Nat.add_le_add_left (Nat.le_of_eq size) _).trans
          (fit.resolve_left fun h => hne (size.trans h))
      · have he : Agree p.L M s e₀ e := ⟨he.w, he.b, he.hold⟩
        obtain ⟨h1, h2⟩ := w e he
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
        obtain ⟨h1, h3, h4⟩ := h1
        refine ⟨h2.symm, ?_⟩
        have := copied_is (src := .ret k) (d := d) (o := o) (n := n) (g.is e he)
          (data := memoryReadBytes evm.returnData (o.eval M e₀).toNat (n.eval M e₀).toNat)
          (by rw [h1, h4]; exact fit) (by rw [h4]; exact size)
          (fun j hj => by
            rw [byteAtOrZero_memoryReadBytes fitR, ite_eq_left (h4 ▸ hj), h3, hret e he]; rfl)
        rw [h1] at this
        exact this

end AaveV3EthereumVerify.Proofs.Sym
