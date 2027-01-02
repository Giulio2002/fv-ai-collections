import AaveV3EthereumVerify.Proofs.Sym.ReplaySteps
import AaveV3EthereumVerify.Proofs.Both.Link

/-!
# The replay is right for whole runs (`AaveV3EthereumVerify.Proofs.Both.Replay`)

`Scene.run_sound`: what `Scene.run` finds is how each real run of the code ends, with all its calls. `Scene.frame_sound` says the
same of one frame, and also what its calls were.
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

/-! ## A call -/

theorem addr_toU256 (d : Nat) : (addr d).toU256 = BitVec.ofNat 256 (d % 2 ^ 160) := by
  apply BitVec.eq_of_toNat_eq
  unfold addr
  rw [EthLib.Base.toNat_toU256_toAddressMasked, toNat_lit, toNat_lit]
  unfold P
  omega

/-- The message of a call is the one that `Query.child` describes. -/
theorem Query.child_is (is : q.Is M) {kind : CallKind} (family : kind ≠ .callcode) {d : Nat} {input : Blob}
    {oc : OutCall} (sends : oc.Sends M kind (toAddressMasked (BitVec.ofNat 256 d)) input.bytes) :
    (q.child kind d input).Is oc.message := by
  have other : kind ≠ .delegatecall → ∀ live, (live = true → oc.message.isStatic = false) →
      Query.Is ⟨d % 2 ^ 160, q.self, input, live⟩ oc.message := fun h live hlive => by
    have own : oc.message.currentTarget = addr d := by rw [sends.currentTarget, ite_eq_right h]; rfl
    refine ⟨?_, by rw [own]; exact addr_toU256 d, ?_, by rw [sends.value, ite_eq_right h], sends.calldata, hlive⟩
    · rw [own, ← addr_mod]; rfl
    · rw [sends.sender, ite_eq_right h]
      exact is.selfWord
  cases kind with
  | call =>
    refine other (by decide) q.live fun live => ?_
    rw [sends.isStatic, is.live live]
    rfl
  | staticcall => exact other (by decide) false fun h => nomatch h
  | callcode => exact absurd rfl family
  | delegatecall =>
    have own := sends.currentTarget
    rw [ite_eq_left rfl] at own
    refine ⟨own.trans is.self, by rw [own]; exact is.selfWord, ?_, ?_, sends.calldata, fun live => ?_⟩
    · rw [sends.sender, ite_eq_left rfl]; exact is.caller
    · rw [sends.value, ite_eq_left rfl]; exact is.value
    · rw [sends.isStatic, is.live live]; rfl

theorem Query.data_child (kind : CallKind) (d : Nat) (input : Blob) : (q.child kind d input).data = input := by
  cases kind <;> rfl

/-- What a call reads from memory. -/
theorem reads_of_slice {kind : CallKind} (family : kind ≠ .callcode) {g dest a n o m : W} {st : List W}
    (hs : s.stack = (g :: dest :: ((if kind.sendsValue then [.lit 0] else []) ++ [a, n, o, m])) ++ st)
    (sat : Sat p M log0 s e₀ c evm) {input : List Piece}
    (hps : Mem.slice p.L s.facts s.mem sliceFuel a n = some input) :
    Reads p M s e₀ a n o m input := by
  intro e he memory grown
  have fixed : a.eval M e = a.eval M e₀ ∧ n.eval M e = n.eval M e₀ := by
    obtain ⟨q1, q2⟩ := (sat.pop hs).2 e he
    revert q1
    cases kind <;>
      simp only [CallKind.sendsValue, ite_true, ite_false, Bool.false_eq_true, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.cons.injEq, and_true] <;>
      exact fun q1 => by simp only [q1, and_self]
  obtain ⟨q2, q3⟩ := fixed
  have bytes := (grown.is e he).read he.hold (sat.val e he).facts grown.small (by
    rw [q2, q3]
    exact grown.fits (a.eval M e₀, n.eval M e₀) List.mem_cons_self) hps
  rw [q2, q3] at bytes
  exact bytes

theorem dial_stack {kind : CallKind} {l : List W} {x : Dial} (h : dial kind l = some x) : kind ≠ .callcode ∧
    l = (x.gas :: .lit x.dest :: ((if kind.sendsValue then [.lit 0] else []) ++ [x.a, x.n, x.o, x.m])) ++ x.rest := by
  unfold dial at h
  split at h
  · cases h; exact ⟨by decide, rfl⟩
  · cases h; exact ⟨by decide, rfl⟩
  · cases h; exact ⟨by decide, rfl⟩
  · cases h

/-- The gas that a run of `d` frames, one within the other, needs at most. -/
def cost : Nat → Nat
  | 0 => 0
  | d + 1 => 2 ^ 17 + CALLS + cost d + cost d / 63 + 1

/-- `r` tells the end of each run of `h` on a message as `q` describes it, from a state as `k` describes it. -/
def Scene.Right (S : Scene) (d : Nat) (h : Host) (q : Query) (k : Notes) (r : Outcome) : Prop :=
  ∀ (code : ByteArray) (M : Msg) (state : TransactionState) (substate : Substate) (ended : Frame),
    h.pr.Is code → CallOf code M → q.Is M → M.depth + d ≤ STACK_DEPTH_LIMIT → cost d ≤ M.gas → S.At k state →
    Completed M state substate ended →
    ended.error = (if r.ok then none else some .revert) ∧ ended.output = r.out.bytes ∧ S.At r.notes ended.state ∧
      (r.ok = false → ended.state.ReadsAs state) ∧ M.gas ≤ ended.gas + r.uses

/-- No host is a precompile, and each has a program that is too long for the name of a delegate. -/
def Scene.Plain (S : Scene) : Prop :=
  ∀ h ∈ S.hosts, 23 < h.pr.size ∧ Precompiles.isPrecompile Spec.F (addr h.place).toU256.toNat = false

/-! ## A whole frame -/

/-- The frame after a call, once its reply is known. -/
theorem after_call {x : Dial} {r : Outcome} {oc : OutCall} {c' : Cfg}
    (error : oc.ended.error = if r.ok then none else some .revert) (output : oc.ended.output = r.out.bytes)
    (lore : ∀ e, Agree p.L M s e₀ e → T.Hold e)
    (known : ∀ e, Agree p.L M (s.called p x.a x.n x.o x.m x.rest) e₁ e → Agree p.L M s e₀ e ∧
      e.w s.nw = (if oc.ended.error.isNone then 1 else 0) ∧ e.b s.nb = oc.ended.output)
    (sat : Sat p M log0 (s.called p x.a x.n x.o x.m x.rest) e₁ c' evm) :
    Sat p M log0 (s.after p x r.ok r.out.size) e₁ c' evm ∧
      ∀ e, Agree p.L M (s.after p x r.ok r.out.size) e₁ e →
        Lore.Hold { T with rets := (s.nb, r.out) :: T.rets } e := by
  have same : ∀ e, Agree p.L M (s.after p x r.ok r.out.size) e₁ e →
      Agree p.L M (s.called p x.a x.n x.o x.m x.rest) e₁ e := fun e he => ⟨he.w, he.b, he.hold⟩
  refine ⟨sat.restack (st := .lit (bif r.ok then 1 else 0) :: x.rest)
    (F := (.bin .eq (.rsize s.nb) (.lit r.out.size), true) :: s.facts) (fun e he => ?_) (fun e he => ?_), fun e he => ?_⟩
  · obtain ⟨-, flag, -⟩ := known e he
    show _ = (W.var s.nw :: x.rest).map (W.eval M e)
    rw [List.map_cons, List.map_cons]
    refine congrArg (· :: _) ?_
    show BitVec.ofNat 256 _ = e.w s.nw
    rw [flag, error]
    cases r.ok <;> rfl
  · obtain ⟨-, -, reply⟩ := known e he
    have facts : Facts.Hold M e (p.L.known s.nb ++ s.facts) := (sat.val e he).facts
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · refine iff_of_true ?_ rfl
      show W.eval M e (.bin .eq (.rsize s.nb) (.lit r.out.size)) ≠ 0
      have size : (e.b s.nb).size = r.out.size := by rw [reply, output, Blob.size_bytes]
      have : W.eval M e (.rsize s.nb) = W.eval M e (.lit r.out.size) := by
        show BitVec.ofNat 256 (e.b s.nb).size = BitVec.ofNat 256 r.out.size
        rw [size]
      show (if W.eval M e (.rsize s.nb) = W.eval M e (.lit r.out.size) then (1 : U256) else 0) ≠ 0
      rw [ite_eq_left this]
      decide
    · exact facts f (List.mem_append_right _ hf)
  · obtain ⟨old, -, reply⟩ := known e (same e he)
    have lore := lore e old
    refine ⟨lore.vars, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact reply.trans output
    · exact lore.rets y hy

theorem replay_sound {child : Host → Query → Notes → Option Outcome} {code : ByteArray} {d : Nat} {k0 : Notes}
    {r : Outcome} (hashes : S.Hashes) (plain : S.Plain) (is : q.Is M) (call : CallOf code M) (fits : p.Fits M)
    (children : ∀ h q k r, child h q k = some r → q.data.size ≤ 2 ^ 16 ∧ S.Right d h q k r)
    (deep : M.depth + (d + 1) ≤ STACK_DEPTH_LIMIT) (enough : cost (d + 1) ≤ M.gas)
    (slack : p.slack = 0) (books : p.A + p.B ≤ 2 ^ 17) :
    ∀ (fuel : Nat) (s : SFrame) (T : Lore) (k : Notes) (used : Nat) (e₀ : Env) (c : Cfg) (evm : Frame),
      S.replay child p q k0 fuel s T k used = some r → Sat p M log0 s e₀ c evm →
      (∀ e, Agree p.L M s e₀ e → T.Hold e) → S.On k M.currentTarget c.w → uses c.done ≤ used → used ≤ CALLS →
      (∀ oc ∈ c.done, S.Replayed child oc) → Covers p M bound (r.goal S child k0 M.gas) c.done evm := by
  intro fuel
  induction fuel with
  | zero => intro s T k used e₀ c evm h; cases h
  | succ fuel ih =>
    intro s T k used e₀ c evm h sat lore on less most told
    have sent : (r.goal S child k0 M.gas).At M c := fun _ _ _ => ⟨Nat.le_trans less most, told⟩
    have here : ∀ b : Frame, c.w.Is M.currentTarget b.state → S.At k b.state := fun _ world =>
      (Scene.on_iff world).mp on
    unfold Scene.replay at h
    split at h
    · -- The frame goes on by itself.
      rename_i s' T' k' hm
      rw [SFrame.force_eq] at h
      obtain ⟨act, inside, op, hc | hc | ⟨_, _, hc⟩ | ⟨_, _, _, walk, hc⟩⟩ := Scene.move_sound hm (by nofun)
      · obtain ⟨kind, -, hc⟩ := hc
        rcases Scene.asks_only (p := p) (q := q) (s := s) (T := T) (kind := kind) with ⟨_, _, h'⟩ | h' <;>
          rw [h'] at hc <;> cases hc
      · obtain ⟨ok, -, hc⟩ := hc
        rcases Scene.ends_only (p := p) (q := q) (s := s) (T := T) (ok := ok) with ⟨_, h'⟩ | h' <;>
          rw [h'] at hc <;> cases hc
      · cases hc
      · cases hc
        refine sound_plays fits inside op (fun s'' e c' => s'' = s' ∧ T'.Hold e ∧ S.On k' M.currentTarget c'.w ∧
          c'.done = c.done) e₀ c evm sat sent ?_ fun e he => S.walk_sound (Q := r.goal S child k0 M.gas) (log0 := log0) is
            _ T k c walk (lore e he) on (fun _ _ => trivial) fun _ _ => ⟨Nat.le_trans less most, told⟩
        intro s'' e₁ c' evm' sat' sent' hK
        obtain ⟨rfl, -, on', done⟩ := hK e₁ (.refl sat'.hold)
        obtain ⟨sat'', lore'⟩ := sat'.settle hashes is fun e he => (hK e he).2.1
        exact ih _ _ _ _ _ c' evm' h sat'' lore' on' (by rw [done]; exact less) most (by rw [done]; exact told)
    · -- It ends.
      rename_i ok out hm
      rw [forceNat_eq, forceNat_eq] at h
      cases h
      have close : ∀ b : Frame, b.error = (if ok then none else some .revert) → b.output = out.bytes →
          c.w.Is M.currentTarget b.state → M.gas ≤ b.gas + p.slack + p.A + p.B + uses c.done →
          (Outcome.goal S child k0 ⟨ok, ⟨out.n, out.size⟩, bif ok then k else k0, p.A + p.B + used⟩ M.gas).stop c.done b := by
        intro b herr hout world gas _
        refine ⟨herr, hout, fun hok => ?_, fun hok => ?_, ?_⟩
        · have hok : ok = true := hok
          subst hok
          exact here b world
        · have hok : ok = false := hok
          subst hok
          rfl
        · show M.gas ≤ b.gas + (p.A + p.B + used)
          omega
      obtain ⟨act, inside, op, hc | hc | ⟨hact, within, hc⟩ | ⟨_, _, _, _, hc⟩⟩ := Scene.move_sound hm (by nofun)
      · obtain ⟨kind, -, hc⟩ := hc
        rcases Scene.asks_only (p := p) (q := q) (s := s) (T := T) (kind := kind) with ⟨_, _, h'⟩ | h' <;>
          rw [h'] at hc <;> cases hc
      · obtain ⟨ok', rfl, hc⟩ := hc
        obtain ⟨rfl, a, n, st, ps, hs, within, hps, bytes⟩ := Scene.ends_eq hc
        refine covers_ends fits hs ⟨inside, op.trans ?_⟩ hps within sat sent fun b e he _ herr hout world gas =>
          close b herr (hout.trans (Query.pieces_sound is fits.code (lore e he) bytes)) world gas
        cases ok <;> rfl
      · cases hc
        subst hact
        exact covers_stop fits ⟨inside, op⟩ within sat sent fun b _ herr hout world gas =>
          close b herr (hout.trans Blob.bytes_empty.symm) world gas
      · cases hc
    · -- It sends a call.
      rename_i kind x input hm
      rw [forceNat_eq, forceNat_eq] at h
      obtain ⟨act, inside, op, hc | hc | ⟨_, _, hc⟩ | ⟨_, _, _, _, hc⟩⟩ := Scene.move_sound hm (by nofun)
      · obtain ⟨kind, rfl, hc⟩ := hc
        obtain ⟨rfl, hdial, isGas, within, ps, slice, bytes⟩ := Scene.asks_eq hc
        obtain ⟨family, hs⟩ := dial_stack hdial
        obtain ⟨code', hop, h1, h2⟩ := call_op family
        obtain ⟨capA, capB⟩ := within_of within
        split at h
        · rename_i callee hhost
          split at h
          · rename_i r' hchild
            cases hb : Nat.ble (used + r'.uses) CALLS with
            | false => rw [hb] at h; cases h
            | true =>
              rw [hb, Bool.cond_true, SFrame.force_eq, forceNat_eq] at h
              refine covers_ask fits family ⟨inside, op.trans hop⟩ h1 h2 hs isGas capA capB sat
                (reads_of_slice family hs sat slice) sent (fun low => absurd low (by omega)) ?_
              intro oc e₁ evm' sends world real shallow share known sat'
              by_cases all : Real (c.done ++ [oc])
              swap
              · exact covers_unreal all
              have sends := sends e₀ (.refl sat.hold)
              rw [Query.pieces_sound is fits.code (lore e₀ (.refl sat.hold)) bytes] at sends
              have sends : oc.Sends M kind (toAddressMasked (BitVec.ofNat 256 x.dest)) input.bytes := sends
              obtain ⟨small, completed⟩ := all oc (List.mem_append_right _ (List.mem_singleton.mpr rfl))
                (by rw [sends.target]; nofun)
              obtain ⟨short, right⟩ := children _ _ _ _ hchild
              rw [Query.data_child] at short
              have short : input.size ≤ 2 ^ 16 := short
              obtain ⟨mem, place⟩ := Scene.host_mem hhost
              obtain ⟨own, holds, pr⟩ := (on.hosts callee mem).code
              have named : toAddressMasked (BitVec.ofNat 256 x.dest) = addr callee.place := by rw [addr_mod, ← place]
              have runs : CallOf own oc.message := by
                have sends := sends
                rw [named] at sends
                exact Both.callOf_of_sends sends (Both.holds_of_is world holds)
                  (by rw [pr.size]; exact (plain callee mem).1) (plain callee mem).2 call.account call.precompiles small (by rw [Blob.size_bytes]; omega)
              have gas : cost d ≤ oc.message.gas := by
                have h1 := sends.gas
                have h2 : 2 ^ 17 + CALLS + cost d + cost d / 63 + 1 ≤ M.gas := enough
                omega
              have named := Query.child_is is family sends
              have now := (Scene.on_iff world).mp on
              obtain ⟨error, output, notes, -, spent⟩ := right own oc.message oc.caller.state
                oc.caller.substate.child oc.ended pr runs named (by rw [sends.depth]; omega) gas now completed
              obtain ⟨sat'', lore'⟩ := after_call error output lore known sat'
              refine ih _ _ _ _ e₁ _ evm' h sat'' lore' ?_ ?_ (Nat.le_of_ble_eq_true hb) fun oc' mem => ?_
              · have next : S.On r'.notes M.currentTarget (.of oc.ended.state M.currentTarget) :=
                  (Scene.on_iff (World.of_is ..)).mpr notes
                cases kind with
                | staticcall => exact on
                | _ => exact next
              · show uses (c.done ++ [oc]) ≤ _
                rw [uses_append]
                omega
              · rcases List.mem_append.mp mem with mem | mem
                · exact told oc' mem
                · rw [List.mem_singleton.mp mem]
                  exact ⟨_, _, _, _, hchild, by rw [runs.code]; exact pr, by rw [runs.code]; exact runs, named, now,
                    error, output, notes⟩
          · cases h
        · cases h
      · obtain ⟨ok, -, hc⟩ := hc
        rcases Scene.ends_only (p := p) (q := q) (s := s) (T := T) (ok := ok) with ⟨_, h'⟩ | h' <;>
          rw [h'] at hc <;> cases hc
      · cases hc
      · cases hc
    · cases h

/-! ## A run with all its calls -/

theorem gas_rollback {state : TransactionState} {b : Frame} (h : b.error = none ∨ b.error = some .revert) :
    (rollbackOnError state b).gas = b.gas := by
  unfold rollbackOnError
  rcases h with h | h
  · rw [h]; rfl
  · rw [h]; rfl

/-- **What the replay of one frame finds is so**, if `child` is right about the calls. All calls together use at most `CALLS`
gas, and each of them went as `child` says. -/
theorem Scene.frame_sound (hashes : S.Hashes) (plain : S.Plain) {d : Nat} {h : Host} {r : Outcome}
    {child : Host → Query → Notes → Option Outcome}
    (children : ∀ h q k r, child h q k = some r → q.data.size ≤ 2 ^ 16 ∧ S.Right d h q k r)
    (short : q.data.size ≤ 2 ^ 16) (found : S.replay child h.par q k 4096 {} {} k 0 = some r) {code : ByteArray}
    {state : TransactionState} {substate : Substate} {ended : Frame} (pr : h.pr.Is code) (call : CallOf code M)
    (is : q.Is M) (deep : M.depth + (d + 1) ≤ STACK_DEPTH_LIMIT) (enough : cost (d + 1) ≤ M.gas) (at_ : S.At k state)
    (completed : Completed M state substate ended) :
    (ended.error = (if r.ok then none else some .revert) ∧ ended.output = r.out.bytes ∧ S.At r.notes ended.state ∧
      (r.ok = false → ended.state.ReadsAs state) ∧ M.gas ≤ ended.gas + r.uses) ∧
    ∃ calls, Runs M state substate state calls ended ∧ uses calls ≤ CALLS ∧ ∀ oc ∈ calls, S.Replayed child oc := by
  have entered : Entered Spec.F M state substate state substate := .inl ⟨fun h => h.2 is.value, rfl, rfl⟩
  obtain ⟨calls, stopped, runs, path, halted, rolled⟩ := stopped_of_completed call.noPrecompile entered completed
  have real : ∀ oc ∈ calls, RealCall h.par.L oc := calls_real (Nat.le_refl _) call.gas path
  have fits : h.par.Fits M := ⟨by rw [call.code]; exact pr, call.gas⟩
  have holds : h.par.Holds M := ⟨by rw [is.data, Blob.size_bytes]; exact short, show 2 ^ 138 < P by decide,
    show 2 ^ 16 < P by decide⟩
  have good := replay_sound (log0 := substate.logs) (bound := M.gas) hashes plain is call fits children deep enough rfl
    (Nat.le_refl _) 4096 {} {} k 0 .start (.start M state) (firstFrame M state substate) found
    (sat_start holds fun _ _ _ h => nomatch h) (fun _ _ => ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩)
    ((Scene.on_iff (World.of_is state M.currentTarget)).mpr at_) (Nat.le_refl 0) (Nat.zero_le _)
    (fun _ h => nomatch h) _ calls stopped path real
  have all : Real calls := fun oc hoc target =>
    have h := Both.completed_of_path path oc hoc target
    ⟨Nat.lt_trans h.1 call.gas, h.2⟩
  obtain ⟨few, told⟩ := good.sent all
  have few : uses calls ≤ CALLS := few
  have stop : (r.goal S child k M.gas).stop calls stopped := by
    rcases good.stop halted with (⟨-, less⟩ | ⟨-, -, static⟩) | stop
    · have less : M.gas < 0 + 2 ^ 16 + 2 ^ 16 + uses calls := less.all
      have enough : 2 ^ 17 + CALLS + cost d + cost d / 63 + 1 ≤ M.gas := enough
      omega
    · exact static.elim
    · exact stop
  obtain ⟨error, output, yes, no, gas⟩ := stop all
  have same : ended.gas = stopped.gas := by
    rw [rolled]
    refine gas_rollback ?_
    rw [error]
    cases r.ok with
    | true => exact .inl rfl
    | false => exact .inr rfl
  refine ⟨?_, calls, runs, few, told⟩
  rcases ends_of_completed completed rolled with ⟨h, rfl⟩ | ⟨x, hx, he, hout, reads⟩
  · have ok : r.ok = true := by
      cases hok : r.ok with
      | true => rfl
      | false => rw [hok, h] at error; cases error
    exact ⟨error, output, yes ok, fun h => absurd (ok.symm.trans h) (by decide), gas⟩
  · have ok : r.ok = false := by
      cases hok : r.ok with
      | false => rfl
      | true => rw [hok, hx] at error; cases error
    refine ⟨by rw [he, ← hx]; exact error, hout.trans output, ?_, fun _ => reads, by rw [same]; exact gas⟩
    rw [no ok]
    exact at_.of_readsAs reads

/-- **What `run` finds is so**, for every message and every state as it is told. -/
theorem Scene.run_sound (hashes : S.Hashes) (plain : S.Plain) : ∀ (d : Nat) (h : Host) (q : Query) (k : Notes)
    (r : Outcome), S.run d h q k = some r → q.data.size ≤ 2 ^ 16 ∧ S.Right d h q k r := by
  intro d
  induction d with
  | zero => intro h q k r hr; cases hr
  | succ d ih =>
    intro h q k r hr
    unfold Scene.run at hr
    cases hs : Nat.ble q.data.size (2 ^ 16) with
    | false => rw [hs] at hr; cases hr
    | true =>
      rw [hs, Bool.cond_true] at hr
      have short := Nat.le_of_ble_eq_true hs
      exact ⟨short, fun _ _ _ _ _ pr call is deep enough at_ completed =>
        (Scene.frame_sound hashes plain ih short hr pr call is deep enough at_ completed).1⟩

end AaveV3EthereumVerify.Proofs.Sym
