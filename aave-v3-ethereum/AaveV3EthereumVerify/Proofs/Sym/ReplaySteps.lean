import AaveV3EthereumVerify.Proofs.Sym.Replay
import AaveV3EthereumVerify.Proofs.Sym.Start

/-!
# The replay is right, step by step (`AaveV3EthereumVerify.Proofs.Sym.ReplaySteps`)
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec

variable {p : Par} {M : Msg} {bound : Nat} {Q : Goal} {log0 : Array Log} {s s' : SFrame} {e e₀ e₁ : Env} {c : Cfg}
  {evm after : Frame} {S : Scene} {q : Query} {T T' : Lore} {k k' : Notes}

/-! ## What the parts mean -/

/-- The address that a number names. -/
def addr (a : Nat) : Address := toAddressMasked (BitVec.ofNat 256 a)

theorem look_mem {α : Type} {i : Nat} {x : α} : ∀ {l : List (Nat × α)}, look i l = some x → (i, x) ∈ l
  | (j, y) :: l, h => by
    unfold look at h
    cases hi : Nat.beq i j with
    | true => rw [hi] at h; cases h; rw [Nat.eq_of_beq_eq_true hi]; exact List.mem_cons_self
    | false => rw [hi] at h; exact List.mem_cons_of_mem _ (look_mem h)

structure Lore.Hold (T : Lore) (e : Env) : Prop where
  vars : ∀ x ∈ T.vars, e.w x.1 = BitVec.ofNat 256 x.2
  rets : ∀ x ∈ T.rets, e.b x.1 = x.2.bytes

/-- The message is as the code sees it. -/
structure Query.Is (q : Query) (M : Msg) : Prop where
  self : M.currentTarget = addr q.self
  selfWord : M.currentTarget.toU256 = BitVec.ofNat 256 q.self
  caller : M.caller.toU256 = BitVec.ofNat 256 q.caller
  value : M.value = 0
  data : M.calldata = q.data.bytes
  live : q.live = true → M.isStatic = false

/-- The account has this code, which is a program of more than 23 bytes at an address that is no precompile. -/
structure Host.Is (h : Host) (s : TransactionState) : Prop where
  code : ∃ code, HoldsCode (addr h.place) code s ∧ h.pr.Is code
  hash : codeHashWord (s.getAccount (addr h.place)) = BitVec.ofNat 256 h.hash

/-- The storage of the account `home` as the code of `a` sees it in the world `w`. -/
def World.cell (w : World) (a home : Address) (x : U256) : U256 :=
  if home = a then w.storage x else storageOf w.base home x

def World.flag (w : World) (a home : Address) (x : U256) : U256 :=
  if home = a then w.transient x else transientOf w.base home x

/-- The notes and the accounts of the scene are as in the world `w`, which the code of `a` sees. -/
structure Scene.On (S : Scene) (k : Notes) (a : Address) (w : World) : Prop where
  hosts : ∀ h ∈ S.hosts, h.Is w.base
  cells : ∀ x, World.cell w a (addr S.home) (BitVec.ofNat 256 x) = BitVec.ofNat 256 (wordIn x k.cells)
  flags : ∀ x, World.flag w a (addr S.home) (BitVec.ofNat 256 x) = BitVec.ofNat 256 (wordIn x k.flags)

/-- The same of a state. -/
structure Scene.At (S : Scene) (k : Notes) (s : TransactionState) : Prop where
  hosts : ∀ h ∈ S.hosts, h.Is s
  cells : ∀ x, storageOf s (addr S.home) (BitVec.ofNat 256 x) = BitVec.ofNat 256 (wordIn x k.cells)
  flags : ∀ x, transientOf s (addr S.home) (BitVec.ofNat 256 x) = BitVec.ofNat 256 (wordIn x k.flags)

theorem Host.Is.of {h : Host} {s s' : TransactionState} (is : h.Is s)
    (accounts : ∀ a, s'.getAccountOptional a = s.getAccountOptional a)
    (codes : ∀ x, s'.getCode x = s.getCode x) : h.Is s' := by
  have same : s'.getAccount (addr h.place) = s.getAccount (addr h.place) := by
    unfold TransactionState.getAccount
    rw [accounts]
  obtain ⟨code, holds, pr⟩ := is.code
  exact ⟨⟨code, ⟨by rw [same]; exact holds.1, (codes _).trans holds.2⟩, pr⟩, by rw [same]; exact is.hash⟩

theorem _root_.AaveV3EthereumVerify.Spec.World.Is.cell {w : World} {a : Address} {s : TransactionState} (h : w.Is a s)
    (home : Address) (x : U256) :
    storageOf s home x = World.cell w a home x := by
  unfold World.cell
  by_cases same : home = a
  · subst same; rw [ite_eq_left rfl]; exact h.storage x
  · rw [ite_eq_right same]; exact h.otherStorage home _ same

theorem _root_.AaveV3EthereumVerify.Spec.World.Is.flag {w : World} {a : Address} {s : TransactionState} (h : w.Is a s)
    (home : Address) (x : U256) :
    transientOf s home x = World.flag w a home x := by
  unfold World.flag
  by_cases same : home = a
  · subst same; rw [ite_eq_left rfl]; exact h.transient x
  · rw [ite_eq_right same]; exact h.otherTransient home _ same

/-- The scene is in the state that the world describes. -/
theorem Scene.on_iff {w : World} {a : Address} {s : TransactionState} (h : w.Is a s) : S.On k a w ↔ S.At k s := by
  constructor
  · intro on
    exact ⟨fun x hx => (on.hosts x hx).of h.accounts h.codes, fun x => (h.cell ..).trans (on.cells x),
      fun x => (h.flag ..).trans (on.flags x)⟩
  · intro at_
    exact ⟨fun x hx => (at_.hosts x hx).of (fun a => (h.accounts a).symm) (fun a => (h.codes a).symm),
      fun x => (h.cell ..).symm.trans (at_.cells x), fun x => (h.flag ..).symm.trans (at_.flags x)⟩

theorem Scene.At.of_readsAs {s s' : TransactionState} (h : S.At k s) (same : s'.ReadsAs s) : S.At k s' := by
  have is := (World.of_is s (addr S.home)).of_readsAs same
  exact (Scene.on_iff is).mp ((Scene.on_iff (World.of_is s (addr S.home))).mpr h)

theorem Scene.host_mem {a : Nat} {h : Host} (found : S.host a = some h) : h ∈ S.hosts ∧ h.place = a :=
  ⟨List.mem_of_find?_eq_some found,
    Nat.eq_of_beq_eq_true (List.find?_some (p := fun h : Host => Nat.beq h.place a) found)⟩

/-- The hashes of the scene are right. -/
def Scene.Hashes (S : Scene) : Prop :=
  ∀ x ∈ S.hashes,
    keccak (wordBytes (BitVec.ofNat 256 x.1.1) ++ wordBytes (BitVec.ofNat 256 x.1.2)) = BitVec.ofNat 256 x.2

theorem toNat_lit (n : Nat) : (BitVec.ofNat 256 n).toNat = n % P := by rw [BitVec.toNat_ofNat]

theorem Scene.value_sound (hashes : S.Hashes) (is : q.Is M) (lore : T.Hold e) {w : W} {v : Nat}
    (h : S.value q T w = some v) : w.eval M e = BitVec.ofNat 256 v := by
  unfold Scene.value at h
  split at h
  · cases h; rfl
  · exact lore.vars _ (look_mem h)
  · cases h; exact is.selfWord
  · cases h; exact is.caller
  · cases h; exact is.value
  · cases h
    show BitVec.ofNat 256 M.calldata.size = _
    rw [is.data, Blob.size_bytes]
  · cases h
  · cases h
  · cases h
    simp [Bin.num, W.eval]
  · cases h
  · cases h
    show loadWord M.calldata (BitVec.ofNat 256 _).toNat 32 = _
    rw [is.data, toNat_lit, Blob.loadWord_bytes]
  · cases h
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    show BitVec.ofNat 256 (e.b _).size = _
    rw [lore.rets _ (look_mem hb), Blob.size_bytes]
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    show loadWord (e.b _) (BitVec.ofNat 256 _).toNat 32 = _
    rw [lore.rets _ (look_mem hb), toNat_lit, Blob.loadWord_bytes]
  · cases h
  · cases h
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    have found := List.find?_some hx
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp found
    have := hashes x (List.mem_of_find?_eq_some hx)
    rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2] at this
    exact this
  · cases h

theorem Query.piece_sound (is : q.Is M) (code : p.pr.Is M.code) (lore : T.Hold e) {x : Piece} {b : Blob}
    (h : q.piece p.pr T x = some b) : x.bytes M e = b.bytes := by
  unfold Query.piece at h
  split at h
  · cases h
    show wordBytes (BitVec.ofNat 256 _) = _
    rw [Blob.bytes_word, ofNat_mod_P]
  · cases h
    rw [Blob.bytes_cut, Blob.bytes_word]
    rfl
  · cases h
    show bufferBytes M.calldata (BitVec.ofNat 256 _).toNat (BitVec.ofNat 256 _).toNat = _
    rw [is.data, toNat_lit, toNat_lit, Blob.bytes_cut]
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    show bufferBytes (e.b _) (BitVec.ofNat 256 _).toNat (BitVec.ofNat 256 _).toNat = _
    rw [lore.rets _ (look_mem hb), toNat_lit, toNat_lit, Blob.bytes_cut]
  · cases h
    show bufferBytes M.code (BitVec.ofNat 256 _).toNat (BitVec.ofNat 256 _).toNat = _
    rw [code.eq, toNat_lit, toNat_lit, Blob.bytes_cut]
    rfl
  · cases h
    rename_i n
    show bufferBytes .empty 0 (BitVec.ofNat 256 n).toNat = _
    rw [toNat_lit]
    refine EthLib.Base.eq_of_byteAtOrZero (by rw [size_bufferBytes, Blob.size_bytes]) fun i => ?_
    rw [byteAtOrZero_bufferBytes, Blob.byte_bytes, Nat.zero_div]
    rfl
  · cases h

theorem Query.pieces_sound (is : q.Is M) (code : p.pr.Is M.code) (lore : T.Hold e) : ∀ {l : List Piece} {b : Blob},
    q.pieces p.pr T l = some b → bytesOf M e l = b.bytes
  | [], b, h => by cases h; exact Blob.bytes_empty.symm
  | x :: l, b, h => by
    unfold Query.pieces at h
    split at h
    · rename_i a ha
      obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [Blob.bytes_append]
      show x.bytes M e ++ bytesOf M e l = _
      rw [Query.piece_sound is code lore ha, Query.pieces_sound is code lore hb]
    · cases h

/-! ## The word on top of the stack -/

/-- A frame with another stack and other facts that hold as well. -/
theorem Sat.restack {st : List W} {F : Facts} (sat : Sat p M log0 s e₀ c evm)
    (stack : ∀ e, Agree p.L M s e₀ e → st.map (W.eval M e) = s.stack.map (W.eval M e))
    (facts : ∀ e, Agree p.L M s e₀ e → F.Hold M e) :
    Sat p M log0 { s with stack := st, facts := F } e₀ c evm where
  fix := ⟨sat.fix.running, sat.fix.error, sat.fix.output, sat.fix.message, sat.fix.code, sat.fix.jumps, sat.fix.pc,
    sat.fix.world, sat.fix.logs, sat.fix.fits, sat.fix.spent, sat.fix.spentLast, sat.fix.top, sat.fix.depth⟩
  hold := sat.hold
  val e he :=
    have he : Agree p.L M s e₀ e := ⟨he.w, he.b, he.hold⟩
    have v := sat.val e he
    ⟨v.stack.trans (stack e he).symm, v.mem, v.ret, facts e he, v.gasVars⟩

theorem Sat.settle (sat : Sat p M log0 s e₀ c evm) (hashes : S.Hashes) (is : q.Is M)
    (lore : ∀ e, Agree p.L M s e₀ e → T.Hold e) : Sat p M log0 (S.settle q T s) e₀ c evm ∧
      ∀ e, Agree p.L M (S.settle q T s) e₀ e → T.Hold e := by
  unfold Scene.settle
  split
  · rename_i w st hs
    split
    · rename_i v hv
      refine ⟨sat.restack (F := s.facts) (fun e he => ?_) fun e he => (sat.val e he).facts,
        fun e he => lore e ⟨he.w, he.b, he.hold⟩⟩
      rw [hs, List.map_cons, List.map_cons, S.value_sound hashes is (lore e he) hv]
      rfl
    · exact ⟨sat, lore⟩
  · exact ⟨sat, lore⟩

/-! ## The steps that send no call -/

theorem addr_mod (a : Nat) : toAddressMasked (BitVec.ofNat 256 a) = addr (a % 2 ^ 160) := by
  apply EthLib.Base.Address.toU256_injective
  apply BitVec.eq_of_toNat_eq
  unfold addr
  rw [EthLib.Base.toNat_toU256_toAddressMasked, EthLib.Base.toNat_toU256_toAddressMasked, toNat_lit, toNat_lit]
  unfold P
  omega

theorem wordIn_mod (a : Nat) (l : List (Nat × Nat)) : wordIn (a % P) l = wordIn a l := by
  unfold wordIn
  rw [Nat.mod_mod]

/-- A list with one more entry. -/
theorem wordIn_cons (a x v : Nat) (l : List (Nat × Nat)) :
    BitVec.ofNat 256 (wordIn x ((a % P, v) :: l)) =
      if (BitVec.ofNat 256 x : U256) = BitVec.ofNat 256 a then BitVec.ofNat 256 v
      else BitVec.ofNat 256 (wordIn x l) := by
  have same : (BitVec.ofNat 256 x : U256) = BitVec.ofNat 256 a ↔ x % P = a % P := by
    rw [← BitVec.toNat_inj, toNat_lit, toNat_lit]
  show BitVec.ofNat 256 (match bif Nat.beq (x % P) (a % P) then some v else look (x % P) l with
    | some v => v
    | none => 0) = _
  by_cases h : x % P = a % P
  · rw [ite_eq_left (same.mpr h), h, Nat.beq_refl]
    rfl
  · rw [ite_eq_right fun h' => h (same.mp h'),
      show Nat.beq (x % P) (a % P) = false from Bool.eq_false_iff.mpr fun h' => h (Nat.eq_of_beq_eq_true h')]
    rfl

theorem Scene.On.store {a v : Nat} {w : World} (on : S.On k (addr S.home) w) :
    S.On { k with cells := (a % P, v) :: k.cells } (addr S.home)
      (w.store (BitVec.ofNat 256 a) (BitVec.ofNat 256 v)) where
  hosts := on.hosts
  cells x := by
    have := on.cells x
    unfold World.cell at this ⊢
    rw [ite_eq_left rfl] at this ⊢
    rw [wordIn_cons, ← this]
    rfl
  flags := on.flags

theorem Scene.On.tstore {a v : Nat} {w : World} (on : S.On k (addr S.home) w) :
    S.On { k with flags := (a % P, v) :: k.flags } (addr S.home)
      (w.tstore (BitVec.ofNat 256 a) (BitVec.ofNat 256 v)) where
  hosts := on.hosts
  cells := on.cells
  flags x := by
    have := on.flags x
    unfold World.flag at this ⊢
    rw [ite_eq_left rfl] at this ⊢
    rw [wordIn_cons, ← this]
    rfl

theorem Lore.Hold.var {i v : Nat} (lore : T.Hold e) (h : e.w i = BitVec.ofNat 256 v) :
    Lore.Hold { T with vars := (i, v) :: T.vars } e where
  vars x hx := by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h
    · exact lore.vars x hx
  rets := lore.rets

/-- What `walk` finds is so, if the goal asks nothing of the writes. -/
theorem Scene.walk_sound (is : q.Is M) {T' : Lore} {k' : Notes} : ∀ (t : Tree) (T : Lore) (k : Notes) (c : Cfg),
    S.walk q t T k = some (s', T', k') → T.Hold e → S.On k M.currentTarget c.w →
    (∀ a b, Q.wrote c.done a b) → (∀ a, Q.sent c.done a) →
    t.holds (fun s c' => s = s' ∧ T'.Hold e ∧ S.On k' M.currentTarget c'.w ∧ c'.done = c.done) Q M log0 e c := by
  have home : ∀ {b : Bool}, (b && Nat.beq q.self S.home) = true → M.currentTarget = addr S.home := fun h => by
    rw [is.self, Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp h).2]
  intro t
  induction t with
  | cut s =>
    intro T k c h lore on _ _
    unfold Scene.walk at h
    cases h
    exact ⟨rfl, lore, on, rfl⟩
  | read r i next ih =>
    intro T k c h lore on w1 w2 value
    unfold Scene.walk at h
    split at h
    all_goals try (cases h; done)
    all_goals rename_i heq
    all_goals cases heq
    · rename_i a
      cases own : Nat.beq q.self S.home with
      | false => rw [own] at h; cases h
      | true =>
        rw [own] at h
        refine ih _ _ c h (lore.var (value.trans ?_)) on w1 w2
        have := on.cells a
        rw [home (b := true) own] at this
        unfold World.cell at this
        rwa [ite_eq_left rfl] at this
    · rename_i a
      cases own : Nat.beq q.self S.home with
      | false => rw [own] at h; cases h
      | true =>
        rw [own] at h
        refine ih _ _ c h (lore.var (value.trans ?_)) on w1 w2
        have := on.flags a
        rw [home (b := true) own] at this
        unfold World.flag at this
        rwa [ite_eq_left rfl] at this
    · rename_i a
      split at h
      · rename_i x hx
        obtain ⟨mem, place⟩ := Scene.host_mem hx
        refine ih _ _ c h (lore.var (value.trans ?_)) on w1 w2
        obtain ⟨code, holds, pr⟩ := (on.hosts x mem).code
        show codeSizeWord c.w.base (toAddressMasked (BitVec.ofNat 256 a)) = _
        have get : c.w.base.getAccountCode (addr x.place) = .ok code := by
          unfold TransactionState.getAccountCode
          rw [holds.1]
          exact holds.2
        rw [addr_mod, ← place, codeSizeWord, get]
        show BitVec.ofNat 256 code.size = _
        rw [pr.size]
      · cases h
    · rename_i a
      split at h
      · rename_i x hx
        obtain ⟨mem, place⟩ := Scene.host_mem hx
        refine ih _ _ c h (lore.var (value.trans ?_)) on w1 w2
        show codeHashWord (c.w.base.getAccount (toAddressMasked (BitVec.ofNat 256 a))) = _
        rw [addr_mod, ← place]
        exact (on.hosts x mem).hash
      · cases h
  | sstore a v next ih =>
    intro T k c h lore on w1 w2
    unfold Scene.walk at h
    split at h
    all_goals try (cases h; done)
    all_goals rename_i heq
    all_goals cases heq
    · rename_i a v
      cases own : (q.live && Nat.beq q.self S.home) with
      | false => rw [own] at h; cases h
      | true =>
        rw [own] at h
        have live := is.live (Bool.and_eq_true_iff.mp own).1
        have at_ := home own
        refine ⟨fun static => absurd static (by rw [live]; decide), fun _ => ⟨fun _ _ _ _ => ⟨w1 _ _, w2 _⟩, ?_⟩⟩
        refine ih _ _ { c with w := c.w.store (BitVec.ofNat 256 a) (BitVec.ofNat 256 v) } h lore ?_ w1 w2
        rw [at_] at on ⊢
        exact on.store
  | tstore a v next ih =>
    intro T k c h lore on w1 w2
    unfold Scene.walk at h
    split at h
    all_goals try (cases h; done)
    all_goals rename_i heq
    all_goals cases heq
    · rename_i a v
      cases own : (q.live && Nat.beq q.self S.home) with
      | false => rw [own] at h; cases h
      | true =>
        rw [own] at h
        have live := is.live (Bool.and_eq_true_iff.mp own).1
        have at_ := home own
        refine ⟨fun static => absurd static (by rw [live]; decide), fun _ => ⟨fun _ _ _ _ => ⟨w1 _ _, w2 _⟩, ?_⟩⟩
        refine ih _ _ { c with w := c.w.tstore (BitVec.ofNat 256 a) (BitVec.ofNat 256 v) } h lore ?_ w1 w2
        rw [at_] at on ⊢
        exact on.tstore
  | log topics data next ih =>
    intro T k c h lore on w1 w2
    unfold Scene.walk at h
    cases live : q.live with
    | false => rw [live] at h; cases h
    | true =>
      rw [live] at h
      refine ⟨fun static => absurd static (by rw [is.live live]; decide), fun _ => ?_⟩
      exact ih T k { c with logs := c.logs.push (logOf M e topics data) } h lore on w1 w2
  | _ =>
    intro T k c h
    unfold Scene.walk at h
    cases h

/-! ## The ends, with the gas that is left -/

theorem within_of {cost : Nat} {ranges : List (W × W)} (h : s.within p cost ranges = true) : s.before ≤ p.A ∧
    s.since + cost + memoryGasCost (topAfter p.L s.facts ranges s.top) ≤ p.B :=
  have h := Bool.and_eq_true_iff.mp h
  ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩

/-- RETURN and REVERT, with what is left of the gas. -/
theorem covers_ends (fits : p.Fits M) {ok : Bool} {a n : W} {st : List W} (hs : s.stack = a :: n :: st)
    (at_ : At p s (if ok then .«return» else .revert)) {ps : List Piece} (hps : s.output p a n = some ps)
    (within : s.within p 0 [(a, n)] = true) (sat : Sat p M log0 s e₀ c evm) (sent : Q.At M c)
    (stop : ∀ b : Frame, ∀ e, Agree p.L M s e₀ e → b.running = false → b.error = (if ok then none else some .revert) →
      b.output = bytesOf M e ps → c.w.Is M.currentTarget b.state →
      M.gas ≤ b.gas + p.slack + p.A + p.B + uses c.done → Q.stop c.done b) : Covers p M bound Q c.done evm := by
  obtain ⟨capA, capB⟩ := within_of within
  obtain ⟨stk, w⟩ := sat.pop (as := [a, n]) hs
  let ranges : List (U256 × U256) := [(a.eval M e₀, n.eval M e₀)]
  have bill := sat.bill (s' := { s with since := s.since + 0, top := topAfter p.L s.facts [(a, n)] s.top }) [(a, n)]
    (ranges := ranges) rfl (Nat.le_refl 0) capA capB rfl rfl rfl
  have same : ∀ e, Agree p.L M s e₀ e → a.eval M e = a.eval M e₀ ∧ n.eval M e = n.eval M e₀ := fun e he => by
    have := (w e he).1
    simpa only [List.map_cons, List.map_nil, List.cons.injEq, and_true] using this
  have left : 0 + growCost evm.memory ranges ≤ evm.gas →
      M.gas ≤ evm.gas - (0 + growCost evm.memory ranges) + p.slack + p.A + p.B + uses c.done := fun enough => by
    have spent := sat.fix.spent
    have booked : 0 + growCost evm.memory ranges + memoryGasCost evm.memory.size + s.since ≤
      memoryGasCost (grow evm.memory ranges).size + (s.since + 0) := bill.booked
    have grown : memoryGasCost (grow evm.memory ranges).size ≤ memoryGasCost (topAfter p.L s.facts [(a, n)] s.top) :=
      memoryGasCost_mono bill.top
    omega
  cases ok with
  | true =>
    have hstep := sat.step_eq fits at_ (run := returnStep) rfl
    rw [returnStep_eq stk, charge_next] at hstep
    refine sat.charge sent hstep bill fun enough hnext => ?_
    obtain ⟨e, he, bytes⟩ := sat.output rfl (sat.grown fits enough) same hps
    exact Covers.next sat.fix.running hnext (.inl (.refl _)) (sent _ sat.fix.world) (Covers.stopped rfl
      (sent _ sat.fix.world) (.inr (stop _ e he rfl sat.fix.error bytes sat.fix.world (left enough))))
  | false =>
    have hstep := sat.step_eq fits at_ (run := revertStep) rfl
    rw [revertStep_eq' stk, charge_next] at hstep
    refine sat.charge sent hstep bill fun enough hnext => ?_
    obtain ⟨e, he, bytes⟩ := sat.output rfl (sat.grown fits enough) same hps
    exact Covers.next sat.fix.running hnext (.inl (.refl _)) (sent _ sat.fix.world) (Covers.stopped rfl
      (sent _ sat.fix.world) (.inr (stop _ e he rfl rfl bytes sat.fix.world (left enough))))

/-- STOP, with what is left of the gas. -/
theorem covers_stop (fits : p.Fits M) (at_ : At p s .stop) (within : s.within p 0 [] = true)
    (sat : Sat p M log0 s e₀ c evm) (sent : Q.At M c)
    (stop : ∀ b : Frame, b.running = false → b.error = none → b.output = .empty → c.w.Is M.currentTarget b.state →
      M.gas ≤ b.gas + p.slack + p.A + p.B + uses c.done → Q.stop c.done b) : Covers p M bound Q c.done evm := by
  obtain ⟨capA, capB⟩ := within_of within
  have hstep := sat.step_eq fits at_ (run := stopStep) rfl
  refine Covers.next sat.fix.running hstep (.inl (.refl _)) (sent _ sat.fix.world)
    (Covers.stopped rfl (sent _ sat.fix.world) (.inr (stop _ rfl sat.fix.error sat.fix.output sat.fix.world ?_)))
  have spent := sat.fix.spent
  have top := memoryGasCost_mono sat.fix.top
  have capB : s.since + 0 + memoryGasCost s.top ≤ p.B := capB
  show M.gas ≤ evm.gas + p.slack + p.A + p.B + uses c.done
  omega

/-! ## MCOPY of no bytes -/

theorem sound_mcopyNone (fits : p.Fits M) {d o : W} {st : List W} (hs : s.stack = d :: o :: .lit 0 :: st)
    (at_ : At p s .mcopy) : Sound p M log0 bound Q s (s.mcopyNone p d o st) := by
  have copy := sound_mcopy_of (bound := bound) (Q := Q) (log0 := log0) (src := .code) (x := .lit 0) (n := .lit 0)
    (nb := s.nb) fits hs at_ (fun _ e₀ => e₀.b s.nb)
    (fun _ e₀ h => by
      have : e₀.setB s.nb (e₀.b s.nb) = e₀ := by
        cases e₀
        simp only [Env.setB, Env.mk.injEq, true_and]
        funext j
        split
        · rename_i hj; rw [hj]
        · rfl
      rw [this]; exact h)
    (fun {s'' memory e₀ e} h h1 h2 =>
      ⟨h.weaken (by omega) (by omega) (fun _ _ => rfl) fun k hk => ite_eq_right (by omega), .inl rfl⟩)
    (more := []) (fun _ _ _ h => nomatch h) fun e₀ c evm sat e he _ memory g same ho hn j hj =>
      absurd hj (Nat.not_lt_zero j)
  have none : ((W.lit 0).range p.L s.facts).2 = 0 := by
    have key : ∀ (F : Facts) (r : Range), r.2 = 0 → (factsRange (.lit 0) F r).2 = 0 := fun F => by
      induction F with
      | nil => exact fun _ h => h
      | cons f F ih => exact fun r h => ih _ (by show min r.2 _ = 0; rw [h]; exact Nat.zero_min _)
    unfold W.range
    exact key _ _ rfl
  rw [none] at copy
  exact copy

theorem sound_plays (fits : p.Fits M) (inside : s.pc < p.pr.size) {a : Act}
    (h : Op.ofByte Spec.F (UInt8.ofNat (p.pr.byte s.pc)) = a.op) : Sound p M log0 bound Q s (a.plays p s) := by
  unfold Act.plays
  split
  · exact sound_mcopyNone fits ‹_› ⟨inside, h⟩
  · exact sound_run fits inside h

/-! ## The goal -/

/-- Each call of the list is the run of its message. -/
def Real (calls : List OutCall) : Prop := ∀ oc ∈ calls, oc.message.target ≠ none →
  oc.message.gas < P ∧ Completed oc.message oc.caller.state oc.caller.substate.child oc.ended

/-- The replay ran the call `oc` with `child`, and the call went as `child` says. -/
def Scene.Replayed (S : Scene) (child : Host → Query → Notes → Option Outcome) (oc : OutCall) : Prop :=
  ∃ h q k r, child h q k = some r ∧ h.pr.Is oc.message.code ∧ CallOf oc.message.code oc.message ∧ q.Is oc.message ∧
    S.At k oc.caller.state ∧ oc.ended.error = (if r.ok then none else some .revert) ∧ oc.ended.output = r.out.bytes ∧
    S.At r.notes oc.ended.state

/-- The frame ends as the outcome says, if its calls are real. -/
def Outcome.goal (S : Scene) (child : Host → Query → Notes → Option Outcome) (k0 : Notes) (r : Outcome) (gas : Nat) :
    Goal where
  stop calls b := Real calls → b.error = (if r.ok then none else some .revert) ∧ b.output = r.out.bytes ∧
    (r.ok = true → S.At r.notes b.state) ∧ (r.ok = false → r.notes = k0) ∧ gas ≤ b.gas + r.uses
  sent calls _ := Real calls → Sym.uses calls ≤ CALLS ∧ ∀ oc ∈ calls, S.Replayed child oc
  wrote _ _ _ := True
  static := False

/-- Nothing is left to show once a call is not real. -/
theorem covers_unreal {child : Host → Query → Notes → Option Outcome} {r : Outcome} {k0 : Notes} {gas : Nat}
    {done : List OutCall} (not : ¬Real done) : Covers p M bound (r.goal S child k0 gas) done evm := by
  intro runChild calls last path _
  have none : ¬Real (done ++ calls) := fun h => not fun oc hoc => h oc (List.mem_append_left _ hoc)
  exact ⟨fun h => absurd h none, fun _ => .inr fun h => absurd h none, fun _ _ _ => .inr trivial⟩

/-! ## One move -/

/-- The opcode of a call. -/
theorem call_op {kind : CallKind} (family : kind ≠ .callcode) : ∃ op, (Act.call kind).op = some op ∧
    instruction (Meter := Nat) Spec.F op = none ∧
    messageInstruction (Meter := Nat) Spec.F op = some (callStep kind) := by
  cases kind with
  | call => exact ⟨_, rfl, instruction_call, messageInstruction_call⟩
  | callcode => exact absurd rfl family
  | delegatecall => exact ⟨_, rfl, instruction_delegatecall, messageInstruction_delegatecall (by decide)⟩
  | staticcall => exact ⟨_, rfl, instruction_staticcall, messageInstruction_staticcall (by decide)⟩

theorem Scene.asks_eq {kind kind' : CallKind} {x : Dial} {input : Blob}
    (h : Scene.asks p q s T kind = .asks kind' x input) : kind' = kind ∧ dial kind s.stack = some x ∧
      s.isGas x.gas = true ∧ s.within p 5200 [(x.a, x.n), (x.o, x.m)] = true ∧
      ∃ ps, Mem.slice p.L s.facts s.mem sliceFuel x.a x.n = some ps ∧ q.pieces p.pr T ps = some input := by
  unfold Scene.asks at h
  split at h
  · rename_i x' hx
    cases hc : (s.isGas x'.gas && s.within p 5200 [(x'.a, x'.n), (x'.o, x'.m)]) with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc, Bool.cond_true] at h
      split at h
      · rename_i ps hps
        split at h
        · rename_i b hb
          cases h
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
          exact ⟨rfl, hx, h1, h2, ps, hps, hb⟩
        · cases h
      · cases h
  · cases h

theorem Scene.asks_only {kind : CallKind} : (∃ x input, Scene.asks p q s T kind = .asks kind x input) ∨
    Scene.asks p q s T kind = .lost := by
  unfold Scene.asks
  split
  · cases (s.isGas _ && s.within p 5200 _) with
    | false => exact .inr rfl
    | true =>
      rw [Bool.cond_true]
      split
      · split
        · exact .inl ⟨_, _, rfl⟩
        · exact .inr rfl
      · exact .inr rfl
  · exact .inr rfl

theorem Scene.ends_eq {ok ok' : Bool} {out : Blob} (h : Scene.ends p q s T ok = .ends ok' out) : ok' = ok ∧
    ∃ a n st ps, s.stack = a :: n :: st ∧ s.within p 0 [(a, n)] = true ∧ s.output p a n = some ps ∧
      q.pieces p.pr T ps = some out := by
  unfold Scene.ends at h
  split at h
  · rename_i a n st hs
    cases hc : s.within p 0 [(a, n)] with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc, Bool.cond_true] at h
      split at h
      · rename_i ps hps
        split at h
        · rename_i b hb
          cases h
          exact ⟨rfl, a, n, st, ps, hs, hc, hps, hb⟩
        · cases h
      · cases h
  · cases h

theorem Scene.ends_only {ok : Bool} : (∃ out, Scene.ends p q s T ok = .ends ok out) ∨
    Scene.ends p q s T ok = .lost := by
  unfold Scene.ends
  split
  · cases s.within p 0 _ with
    | false => exact .inr rfl
    | true =>
      rw [Bool.cond_true]
      split
      · split
        · exact .inl ⟨_, rfl⟩
        · exact .inr rfl
      · exact .inr rfl
  · exact .inr rfl

/-- What a move tells of the opcode and of the frame. -/
theorem Scene.move_sound {m : Move} (h : S.move p q s T k = m) (found : m ≠ .lost) : ∃ act : Act,
    s.pc < p.pr.size ∧ Op.ofByte Spec.F (UInt8.ofNat (p.pr.byte s.pc)) = act.op ∧
    ((∃ kind, act = .call kind ∧ Scene.asks p q s T kind = m) ∨ (∃ ok, act = .ends ok ∧ Scene.ends p q s T ok = m) ∨
      (act = .stop ∧ s.within p 0 [] = true ∧ m = .ends true .empty) ∨
      ∃ s' T' k', S.walk q (act.plays p s) T k = some (s', T', k') ∧ m = .on s' T' k') := by
  unfold Scene.move at h
  cases hin : Nat.blt s.pc p.pr.size with
  | false => rw [hin] at h; exact absurd h.symm found
  | true =>
    rw [hin, Bool.cond_true] at h
    have inside : s.pc < p.pr.size := Nat.le_of_ble_eq_true hin
    have op : ∀ {a}, actOf (p.pr.byte s.pc) = some a → Op.ofByte Spec.F (UInt8.ofNat (p.pr.byte s.pc)) = a.op :=
      fun ha => actOf_sound (p.pr.byte_lt _) ha
    split at h
    · exact ⟨_, inside, op ‹_›, .inl ⟨_, rfl, h⟩⟩
    · exact ⟨_, inside, op ‹_›, .inr (.inl ⟨_, rfl, h⟩)⟩
    · cases hw : s.within p 0 [] with
      | false => rw [hw] at h; exact absurd h.symm found
      | true => rw [hw] at h; exact ⟨_, inside, op ‹_›, .inr (.inr (.inl ⟨rfl, rfl, h.symm⟩))⟩
    · rename_i act _ _ _ hact
      split at h
      · rename_i s' T' k' hwalk
        exact ⟨_, inside, op hact, .inr (.inr (.inr ⟨_, _, _, hwalk, h.symm⟩))⟩
      · exact absurd h.symm found
    · exact absurd h.symm found

end AaveV3EthereumVerify.Proofs.Sym
