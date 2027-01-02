import AaveV3EthereumVerify.Proofs.Pool.Supply

/-!
# Library calls without a check for code (`AaveV3EthereumVerify.Proofs.Corrected.Rules`)

Where the code wants a word back from a library, it does not ask first whether the library has code. An address without
code answers with nothing, and then the code reverts, or it runs out of gas on the way there. `Follows.noCodeReply`
allows both.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Spec

variable {K : SFrame → Cfg → Prop} {static : Prop} {M : Msg} {state : TransactionState} {substate : Substate}
  {whole : Script} {e : Env} {c : Cfg} {s : Script}

/-- A call to an account without any code, which is no precompile, does nothing: it succeeds, returns nothing and
leaves the state. -/
theorem bare_reply {oc : OutCall} {kind : CallKind} {dest : Address} {input : ByteArray} (natural : Natural oc)
    (sends : oc.Sends M kind dest input) (pre : M.txEnv.precompiles = some)
    (plain : Precompiles.isPrecompile Spec.F dest.toU256.toNat = false) (empty : ¬HasSomeCode oc.caller.state dest) :
    oc.ended.error = none ∧ oc.ended.output = .empty ∧ oc.ended.state.ReadsAs oc.caller.state := by
  obtain ⟨own, code, rest⟩ := sends.callee
  have empty : own.size = 0 := by
    unfold HasSomeCode at empty
    rw [code] at empty
    exact Classical.not_not.mp empty
  have none : delegateOf M.txEnv dest own = none := by
    cases hd : delegateOf M.txEnv dest own with
    | none => rfl
    | some d => exact absurd empty (size_ne_zero_of_delegatedAddress (delegateOf_eq_some hd).2)
  rw [none] at rest
  obtain ⟨at_, runs, _⟩ := rest
  refine natural.bare (runs.trans (ByteArray.size_eq_zero_iff.mp empty)) (by rw [sends.target]; rfl) ?_ fun moves => ?_
  · unfold precompileAddress
    rw [at_, sends.txEnv, pre]
    show (if Precompiles.isPrecompile Spec.F dest.toU256.toNat then _ else _) = _
    rw [plain]
    rfl
  · obtain ⟨moves, value⟩ := moves
    rw [sends.shouldTransferValue] at moves
    rw [sends.value] at value
    by_cases hk : kind = .delegatecall
    · subst hk
      cases moves
    · rw [ite_eq_right hk] at value
      exact value rfl

/-- What a state tells about the code of an account, when it reads as another one. -/
theorem hasCode_of_reads {s s' : TransactionState} {x : Address} (h : s'.ReadsAs s) (has : HasCode s' x) :
    HasCode s x := by
  unfold HasCode at has ⊢
  rwa [getAccountCode_of_readsAs h] at has

/-- A call for which the code does not ask first whether the callee has code. Without code the reply is empty, and then
the code must give up. It still finds the callee without code then. -/
theorem Does.callAfter {kind : CallKind} {d : W} {input : List Piece} {i k : Nat} {next : Tree} {dest : Address}
    {bytes : ByteArray} {rule : CodeRule} {w : World} {rest : Reply → Script} (moves : kind ≠ .staticcall)
    (checks : rule ≠ .ignored) (world : c.w = w) (hd : toAddressMasked (d.eval M e) = dest)
    (hi : bytesOf M e input = bytes) (pre : M.txEnv.precompiles = some)
    (plain : Precompiles.isPrecompile Spec.F dest.toU256.toNat = false)
    (go : ∀ (r : Reply) (done : List OutCall), e.w i = (if r.ok then 1 else 0) → e.b k = r.output →
      Does K static M state substate whole e next ⟨r.world, c.logs ++ r.logs, done⟩ (rest r))
    (giveUp : ∀ c' : Cfg, ¬HasCode c'.w.base dest → e.w i = 1 → e.b k = .empty →
      Does K static M state substate whole e next c' (.revert none)) :
    Does K static M state substate whole e (.call kind d input i k next) c (.call kind dest bytes rule w rest) := by
  subst world hd hi
  intro left
  refine ⟨fun oc sends is real flag reply => ?_, fun deep flag reply => ?_⟩
  · by_cases coded : HasSomeCode oc.caller.state (toAddressMasked (d.eval M e))
    · have left' : Left M state substate whole (c.done ++ [oc]) (rest (oc.reply M.currentTarget)) :=
        fun ended calls h => by
          have := left ended (oc :: calls) (.call sends is (fun _ => coded.coded) h)
          rwa [List.append_cons] at this
      refine ⟨fun _ _ => left'.sent, ?_⟩
      have same : c.called kind oc M.currentTarget =
          ⟨(oc.reply M.currentTarget).world, c.logs ++ (oc.reply M.currentTarget).logs, c.done ++ [oc]⟩ := by
        cases kind <;> first | rfl | exact absurd rfl moves
      rw [same]
      exact go _ _ flag reply left'
    · obtain ⟨ok, out, same⟩ := bare_reply real.2.1 sends pre plain coded
      have empty : ¬HasCode c.w.base (toAddressMasked (d.eval M e)) := fun h =>
        coded (someCode_of (hasCode_of_is is h))
      have left' : Left M state substate whole (c.done ++ [oc]) (.revert none) := fun ended calls h => by
        have all : (StoppedEarly M state ended ∨ Reverted state ended) ∧ calls = [] := by
          cases h with
          | revert r _ => exact ⟨.inr r, rfl⟩
          | early s => exact ⟨.inl s, rfl⟩
        rw [all.2, List.append_nil]
        exact left ended [oc] (.noCodeReply checks empty sends is all.1)
      refine ⟨fun _ _ => left'.sent, giveUp _ ?_ (by rw [flag, ok]; rfl) (reply.trans out) left'⟩
      have : (c.called kind oc M.currentTarget).w.base = oc.ended.state := by
        cases kind <;> first | rfl | exact absurd rfl moves
      rw [this]
      exact fun has => coded (someCode_of (hasCode_of_reads same has))
  · have left' : Left M state substate whole c.done (rest (.refused c.w)) :=
      fun ended calls h => left ended calls (.refused deep h)
    have := go (.refused c.w) c.done (flag.trans (ite_eq_right (fun h => nomatch h)).symm) reply left'
    have same : (⟨(Reply.refused c.w).world, c.logs ++ (Reply.refused c.w).logs, c.done⟩ : Cfg) = c := by
      show (⟨c.w, c.logs ++ #[], c.done⟩ : Cfg) = c
      rw [Array.append_empty]
    rwa [same] at this

/-- Two ways that the script leaves open. -/
theorem Left.either {done : List OutCall} {one other : Script} (left : Left M state substate whole done one)
    (left' : Left M state substate whole done other) : Left M state substate whole done (.either one other) := by
  intro ended calls h
  cases h with
  | one h => exact left _ _ h
  | other h => exact left' _ _ h
  | early s => exact left _ _ (.early s)

/-- The bytes of all replies. -/
def replies (calls : List OutCall) : Nat := (calls.map fun c => c.ended.output.size).sum

theorem replies_append (done calls : List OutCall) : replies (done ++ calls) = replies done + replies calls := by
  unfold replies
  rw [List.map_append, List.sum_append_nat]

/-- A call for which the code only asks afterwards whether the callee has code, and only if the reply is empty. If the
callee had code before, then it still has some. The reply counts to those of `done`. -/
theorem Does.callThen {kind : CallKind} {d : W} {input : List Piece} {i k : Nat} {next : Tree} {dest : Address}
    {bytes : ByteArray} {rule : CodeRule} {w : World} {rest : Reply → Script} (moves : kind ≠ .staticcall)
    (checks : rule ≠ .ignored) (world : c.w = w) (hd : toAddressMasked (d.eval M e) = dest)
    (hi : bytesOf M e input = bytes) (pre : M.txEnv.precompiles = some)
    (plain : Precompiles.isPrecompile Spec.F dest.toU256.toNat = false)
    (go : ∀ (r : Reply) (done : List OutCall), e.w i = (if r.ok then 1 else 0) → e.b k = r.output →
      (r.ok = true → HasCode r.world.base dest) → replies c.done + r.output.size ≤ replies done →
      Does K static M state substate whole e next ⟨r.world, c.logs ++ r.logs, done⟩ (rest r))
    (odd : ∀ (r : Reply) (done : List OutCall), e.w i = (if r.ok then 1 else 0) → e.b k = r.output →
      replies c.done + r.output.size ≤ replies done →
      Does K static M state substate whole e next ⟨r.world, c.logs ++ r.logs, done⟩ (.either (rest r) (.revert none)))
    (giveUp : ∀ c' : Cfg, ¬HasCode c'.w.base dest → e.w i = 1 → e.b k = .empty →
      Does K static M state substate whole e next c' (.revert none)) :
    Does K static M state substate whole e (.call kind d input i k next) c (.call kind dest bytes rule w rest) := by
  subst world hd hi
  intro left
  refine ⟨fun oc sends is real flag reply => ?_, fun deep flag reply => ?_⟩
  · have same : c.called kind oc M.currentTarget =
        ⟨(oc.reply M.currentTarget).world, c.logs ++ (oc.reply M.currentTarget).logs, c.done ++ [oc]⟩ := by
      cases kind <;> first | rfl | exact absurd rfl moves
    have heard : replies c.done + (oc.reply M.currentTarget).output.size ≤ replies (c.done ++ [oc]) := by
      rw [replies_append]
      exact Nat.le_refl _
    have quiet : ¬HasCode c.w.base (toAddressMasked (d.eval M e)) →
        Left M state substate whole (c.done ++ [oc]) (.revert none) := fun empty ended calls h => by
      have all : (StoppedEarly M state ended ∨ Reverted state ended) ∧ calls = [] := by
        cases h with
        | revert r _ => exact ⟨.inr r, rfl⟩
        | early s => exact ⟨.inl s, rfl⟩
      rw [all.2, List.append_nil]
      exact left ended [oc] (.noCodeReply checks empty sends is all.1)
    by_cases coded : HasSomeCode oc.caller.state (toAddressMasked (d.eval M e))
    · have left' : Left M state substate whole (c.done ++ [oc]) (rest (oc.reply M.currentTarget)) :=
        fun ended calls h => by
          have := left ended (oc :: calls) (.call sends is (fun _ => coded.coded) h)
          rwa [List.append_cons] at this
      refine ⟨fun _ _ => left'.sent, ?_⟩
      rw [same]
      by_cases full : HasCode c.w.base (toAddressMasked (d.eval M e))
      · exact go _ _ flag reply (fun _ => real.2.1.coded (by rw [sends.target]; rfl) _ (hasCode_of_is is full)) heard left'
      · exact odd _ _ flag reply heard (left'.either (quiet full))
    · obtain ⟨ok, out, still⟩ := bare_reply real.2.1 sends pre plain coded
      have left' := quiet fun h => coded (someCode_of (hasCode_of_is is h))
      refine ⟨fun _ _ => left'.sent, giveUp _ ?_ (by rw [flag, ok]; rfl) (reply.trans out) left'⟩
      have : (c.called kind oc M.currentTarget).w.base = oc.ended.state := by
        cases kind <;> first | rfl | exact absurd rfl moves
      rw [this]
      exact fun has => coded (someCode_of (hasCode_of_reads still has))
  · have left' : Left M state substate whole c.done (rest (.refused c.w)) :=
      fun ended calls h => left ended calls (.refused deep h)
    have := go (.refused c.w) c.done (flag.trans (ite_eq_right (fun h => nomatch h)).symm) reply (fun h => nomatch h)
      (Nat.le_refl _) left'
    have same : (⟨(Reply.refused c.w).world, c.logs ++ (Reply.refused c.w).logs, c.done⟩ : Cfg) = c := by
      show (⟨c.w, c.logs ++ #[], c.done⟩ : Cfg) = c
      rw [Array.append_empty]
    rwa [same] at this

end AaveV3EthereumVerify.Proofs.Sym

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Base (U256 Address toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.AavePoolEthImpl
open AaveV3EthereumVerify.Proofs.Sym
open AaveV3EthereumVerify.Code.AavePoolEthImpl

variable {K : SFrame → Cfg → Prop} {static : Prop} {M : Msg} {state : TransactionState} {substate : Substate}
  {whole : Script} {e : Env} {c : Cfg} {F : Facts}

/-- A library call without a check that the library has code. After an empty reply the code must give up. -/
theorem does_libraryAfter {lib j k n : Nat} {input : List Piece} {next : Tree} {dest : Address} {args : List Abi}
    {rest : Reply → Script} (small : Small M e) (hd : toAddressMasked (BitVec.ofNat 256 lib) = dest)
    (plain : Precompiles.isPrecompile Spec.F dest.toU256.toNat = false) (hi : bytesOf M e input = encodeCall n args)
    (go : ∀ (r : Reply) (done : List OutCall), r.ok = true → e.b k = r.output →
      Does K static M state substate whole e next ⟨r.world, c.logs ++ r.logs, done⟩ (rest r))
    (giveUp : ∀ c' : Cfg, e.b k = .empty → Does K static M state substate whole e next c' (.revert none)) :
    Does K static M state substate whole e
      (.call .delegatecall (.lit lib) input j k <| .branch (.var j) next (passOn k)) c (library c.w dest n args rest) := by
  refine .callAfter (by decide) (by decide) rfl hd hi small.precompiles plain
    (fun r done flag reply => .branch (fun ok => ?_) fun failed => ?_) fun c' _ flag reply =>
      .yes (by show e.w j ≠ 0; rw [flag]; decide) (giveUp c' reply)
  · have ok := (flag_iff flag).mp ok
    rw [ite_eq_left ok]
    exact go r done ok reply
  · rw [ite_eq_right fun ok => (flag_iff flag).mpr ok failed]
    exact .reverts ((bytesOf_passOn small k).trans reply)

/-- An empty reply is shorter than any number of words. -/
theorem short_of_empty (small : Small M e) {k n : Nat} (reply : e.b k = .empty) (pos : 0 < n) (hn : n < 2 ^ 255) :
    (W.bin .slt (.rsize k) (.lit n)).eval M e ≠ 0 :=
  (short_iff_reply small hn).mpr (by rw [reply]; exact pos)

/-- The library call at the end of a guarded function that returns a word of the library. -/
theorem does_lastCallWith {lib j k n : Nat} {input : List Piece} {dest : Address} {want : List W} {vs : List U256}
    (small : Small M e) (may : M.isStatic = true → static) (hF : F.Hold M e)
    (hd : toAddressMasked (BitVec.ofNat 256 lib) = dest)
    (plain : Precompiles.isPrecompile Spec.F dest.toU256.toNat = false) (hi : sameInput F n want input = true)
    (vals : want.map (W.eval M e) = vs) :
    Does K static M state substate whole e
      (.call .delegatecall (.lit lib) input j k <| .branch (.var j)
        (refuse (.bin .slt (.rsize k) (.lit 0x20)) <| .tstore G (.lit 0) <| .stop [.word (.rload k (.lit 0))])
        (passOn k)) c (library c.w dest n (words vs) (closingWith c.logs)) :=
  does_libraryAfter small hd plain (sameInput_sound hF hi vals) (fun _ _ ok reply => does_closingWith small may ok reply)
    fun _ reply => .yes (short_of_empty small reply (by decide) (by decide)) .refuses

end AaveV3EthereumVerify.Proofs.Pool
