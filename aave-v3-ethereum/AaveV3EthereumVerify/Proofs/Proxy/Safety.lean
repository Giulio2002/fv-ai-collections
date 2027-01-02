import AaveV3EthereumVerify.Proofs.Proxy.Walk

/-!
# Safety of the proxy (`AaveV3EthereumVerify.Proofs.Proxy.Safety`)

Eight locked obligations of `Spec/AavePoolEth.lean`, each one from `proxyTree_holds` with a goal of its own.
They hold at any gas, for any sender, any calldata below `2 ^ 255` bytes and any callee.
-/

namespace AaveV3EthereumVerify.Proofs.Proxy

open EthLib.Base (U256 Address toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.AavePoolEth
open AaveV3EthereumVerify.Proofs.Sym
open AaveV3EthereumVerify.Code.AavePoolEth

variable {M : Msg} {Q : Goal} {state entry : TransactionState} {substate entrySubstate : Substate}
  {ended : Frame} {calls : List OutCall} {w : World} {log0 : Array Log}

/-! ## Runs of the proxy -/

theorem fits_of (call : CallOf CODE M) : anySize.Fits M :=
  ⟨by rw [call.code]; exact prog_is, call.gas⟩

theorem limits_of (call : CallOf CODE M) : anySize.Holds M :=
  ⟨Nat.le_sub_one_of_lt call.calldata, by decide, by decide⟩

/-- The number of steps that the executor may take. -/
@[irreducible] def STEPS : Nat := 3000

theorem meets_of (call : CallOf CODE M) (h : Cases Q M (.of entry M.currentTarget) log0) :
    (explore anySize (fun _ => false) STEPS {}).Meets anySize M Q entry log0 := by
  unfold STEPS
  rw [explore_proxy]
  intro e hold
  exact proxyTree_holds call.calldata (fun k => Nat.lt_of_le_of_lt (hold.reply k) (by decide)) h

/-- At this fork a call that moves ether writes no log of its own. -/
theorem logs_entered (h : Entered Spec.F M state substate entry entrySubstate) :
    entrySubstate.logs = substate.logs := by
  rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · rfl
  · rfl

/-- What a completed call of the proxy did. -/
theorem proxy_outcome (call : CallOf CODE M) (entered : Entered Spec.F M state substate entry entrySubstate)
    (completed : Completed M state substate ended) (sent : ∀ s, Q.sent [] s)
    (h : Cases Q M (.of entry M.currentTarget) substate.logs) :
    ∃ calls stopped, Runs M state substate entry calls ended ∧ Q.sent calls stopped.state ∧ Ends state stopped ended ∧
      (Early anySize M Q calls stopped ∨ Q.stop calls stopped) := by
  rw [← logs_entered entered] at h
  obtain ⟨calls, stopped, runs, rest⟩ := outcome (p := anySize) (fits_of call) (limits_of call) STEPS (fun _ _ => sent _) (meets_of call h)
    call.noPrecompile entered completed
  exact ⟨calls, stopped, runs, rest (Runs.real (p := anySize) (by decide) call.gas runs)⟩

/-- What holds at each moment of a call of the proxy. -/
theorem proxy_visits {evm : Frame} (call : CallOf CODE M)
    (entered : Entered Spec.F M state substate entry entrySubstate)
    (visits : Visits M state substate calls evm) (sent : ∀ s, Q.sent [] s)
    (h : Cases Q M (.of entry M.currentTarget) substate.logs) : Good anySize M Q calls evm := by
  rw [← logs_entered entered] at h
  obtain ⟨entry', sub', entered', path⟩ := visits
  obtain ⟨rfl, rfl⟩ := entered.unique entered'
  exact good_of_path (p := anySize) (fits_of call) (limits_of call) STEPS (fun _ _ => sent _) (meets_of call h) path
    (calls_real (p := anySize) (by decide) call.gas path)

/-! ## Which case it is -/

theorem not_initialize {call : AdminCall} (h : Requests M call) : ¬CallsInitialize M := fun hi => by
  have sel : selectorOf M.calldata = 0xd1f57894 := hi.same
  cases call with
  | admin => have := (decodes_admin.mp h.1).2; omega
  | implementation => have := (decodes_implementation.mp h.1).2; omega
  | upgradeTo i => have := (decodes_upgradeTo.mp h.1).2.1; omega
  | upgradeToAndCall i x => have := (decodes_upgradeToAndCall.mp h.1).2.1; omega

theorem has_function {call : AdminCall} (h : Requests M call) : ¬CallsNoProxyFunction M := fun hn => by
  cases call with
  | admin =>
    have := decodes_admin.mp h.1
    exact hn.2 0xf851a440 (by decide) (hasSelector_iff.mpr this)
  | implementation =>
    have := decodes_implementation.mp h.1
    exact hn.2 0x5c60da1b (by decide) (hasSelector_iff.mpr this)
  | upgradeTo i =>
    have := decodes_upgradeTo.mp h.1
    exact hn.2 0x3659cfe6 (by decide) (hasSelector_iff.mpr ⟨by omega, this.2.1⟩)
  | upgradeToAndCall i x =>
    have := decodes_upgradeToAndCall.mp h.1
    exact hn.2 0x4f1ef286 (by decide) (hasSelector_iff.mpr ⟨by omega, this.2.1⟩)

/-- The calldata makes at most one request. -/
theorem requests_unique {a b : AdminCall} (ha : Requests M a) (hb : Requests M b) : a = b := by
  have ha := ha.1
  have hb := hb.1
  cases a <;> cases b <;>
    simp only [decodes_admin, decodes_implementation, decodes_upgradeTo, decodes_upgradeToAndCall] at ha hb
  all_goals first
    | rfl
    | omega
    | rw [ha.2.2.2, hb.2.2.2]
    | rw [ha.2.2.2.1, hb.2.2.2.1, ha.2.2.2.2.2.2.2, hb.2.2.2.2.2.2.2]

/-! ## The ends of a message -/

theorem ends_succeeded {b : Frame} {logs : Array Log} {out : ByteArray} (h : Ends state b ended)
    (hb : SucceededWith b w M log0 logs out) : SucceededWith ended w M log0 logs out := by
  rcases h with ⟨-, rfl⟩ | ⟨x, hx, -⟩
  · exact hb
  · rw [hb.error] at hx; cases hx

theorem ends_reverted {b : Frame} {out : ByteArray} (h : Ends state b ended) (hb : RevertedWith b out) :
    Reverted state ended ∧ ended.output = out := by
  rcases h with ⟨h, -⟩ | ⟨x, hx, he, ho, reads⟩
  · rw [hb.error] at h; cases h
  · rw [hb.error] at hx; cases hx
    exact ⟨⟨he, reads⟩, ho.trans hb.output⟩

/-! ## Calls that never succeed -/

/-- The goal that a run sends nothing and does not succeed. -/
def failing : Goal where
  stop calls b := calls = [] ∧ b.error = some .revert
  sent calls _ := calls = []
  wrote _ _ _ := True

theorem rejects_of {covers : Msg → World → Prop}
    (h : ∀ M (w : World) log0, covers M w → Cases failing M w log0) : Rejects CODE covers := by
  intro M state entry substate entrySubstate ended call entered hc completed
  obtain ⟨calls, stopped, runs, sent, ends, why⟩ := proxy_outcome (Q := failing) call entered completed (fun _ => rfl)
    (h M _ _ hc)
  obtain rfl : calls = [] := sent
  refine ⟨runs, why.imp (fun early => StoppedEarly.of_early early ends) fun stop => ?_⟩
  rcases ends with ⟨h, -⟩ | ⟨x, hx, he, -, reads⟩
  · rw [stop.2] at h; cases h
  · rw [stop.2] at hx; cases hx
    exact ⟨he, reads⟩

/-- A malformed call reverts, and nothing else happens. -/
theorem cases_malformed (bad : Malformed M) (stop : ∀ b out, RevertedWith b out → Q.stop [] b) :
    Cases Q M w log0 := by
  have no : ∀ {call}, ¬Requests M call := fun h => bad.2 ⟨_, h⟩
  have named : ¬CallsNoProxyFunction M := fun h => by
    obtain ⟨k, hk, hs⟩ := bad.1
    exact h.2 k hk hs
  have init : ¬CallsInitialize M := fun h => by
    obtain ⟨k, hk, hs⟩ := bad.1
    have h1 : selectorOf M.calldata = 0xd1f57894 := h.same
    have h2 : selectorOf M.calldata = k := hs.same
    simp only [ADMIN_SELECTORS, List.mem_cons, List.not_mem_nil, or_false] at hk
    omega
  exact {
    malformed := fun _ => stop
    hasImplementation := fun h => absurd h init
    initializes := fun h => absurd h init
    fallback := fun _ h => absurd h named
    delegated := fun h => (h.2.elim named fun ⟨_, h⟩ => no h).elim
    admin := fun _ h => (no h).elim
    implementation := fun _ h => (no h).elim
    upgradeTo := fun _ _ h => (no h).elim
    upgradeToAndCall := fun _ _ _ h => (no h).elim }

/-- `initialize` reverts while there is an implementation, and nothing else happens. -/
theorem cases_initialize (init : CallsInitialize M) (has : HasImplementation w)
    (stop : ∀ b out, RevertedWith b out → Q.stop [] b) : Cases Q M w log0 := by
  have no : ∀ {call}, ¬Requests M call := fun h => not_initialize h init
  have named : ¬CallsNoProxyFunction M := fun h => h.1 init
  exact {
    malformed := fun _ => stop
    hasImplementation := fun _ => has
    initializes := fun _ => stop
    fallback := fun _ h => absurd h named
    delegated := fun h => (h.2.elim named fun ⟨_, h⟩ => no h).elim
    admin := fun _ h => (no h).elim
    implementation := fun _ h => (no h).elim
    upgradeTo := fun _ _ h => (no h).elim
    upgradeToAndCall := fun _ _ _ h => (no h).elim }

theorem f1_malformed_rejected : AavePoolEth.f1_malformed_rejected :=
  rejects_of fun _ _ _ bad => cases_malformed bad fun _ _ hb => ⟨rfl, hb.error⟩

theorem f3_initialize_rejected : AavePoolEth.f3_initialize_rejected :=
  rejects_of fun _ _ _ ⟨init, has⟩ => cases_initialize init has fun _ _ hb => ⟨rfl, hb.error⟩

/-! ## Calls that follow a script -/

/-- The goal that a run does what the script says. -/
def following (M : Msg) (state : TransactionState) (substate : Substate) (script : Script) : Goal where
  stop calls b := ∀ ended, Ends state b ended → Follows M state substate ended script calls
  sent calls _ := ∀ ended, StoppedEarly M state ended → Follows M state substate ended script calls
  wrote _ _ _ := True

theorem obeys_of {α : Type} {covers : α → Msg → World → Prop} {script : α → Msg → World → Script}
    (h : ∀ (request : α) (M : Msg) (state : TransactionState) (substate : Substate) (w : World), covers request M w →
      Cases (following M state substate (script request M w)) M w substate.logs) :
    Obeys CODE covers script := by
  intro request M state entry substate entrySubstate ended call entered hc completed
  obtain ⟨calls, stopped, runs, sent, ends, why⟩ := proxy_outcome
    (Q := following M state substate (script request M (.of entry M.currentTarget))) call entered completed
    (fun _ _ early => .early early) (h request M state substate _ hc)
  refine ⟨calls, runs, .inl ?_⟩
  rcases why with early | stop
  · exact sent ended (StoppedEarly.of_early early ends)
  · exact stop ended ends

theorem following_finish {logs : Array Log} {out : ByteArray} {b : Frame} {stopped : Frame}
    (hb : SucceededWith b w M substate.logs logs out) (ends : Ends state b stopped) :
    Follows M state substate stopped (.finish w logs out) [] :=
  have h := ends_succeeded ends hb
  .finish h.error h.output h.world h.logged

theorem following_revert {data : Option ByteArray} {out : ByteArray} {b : Frame} {stopped : Frame}
    (hb : RevertedWith b out) (ends : Ends state b stopped) (same : ∀ d, data = some d → out = d) :
    Follows M state substate stopped (.revert data) [] :=
  have h := ends_reverted ends hb
  .revert h.1 fun d hd => h.2.trans (same d hd)

/-- F-2: the whole call goes to the implementation, and its outcome is passed on. -/
theorem delegates_following : Delegates (following M state substate (delegationScript M w)) M w substate.logs where
  deep deep b hb ended ends := .refused deep (following_revert hb ends (by rintro _ ⟨⟩; rfl))
  sent oc sends is := by
    refine ⟨fun _ ended early => .call sends is (fun h => nomatch h) (.early early), fun ok b hb ended ends => ?_,
      fun bad b hb ended ends => ?_⟩
    · refine .call sends is (fun h => nomatch h) ?_
      have reply : oc.reply M.currentTarget =
          ⟨true, .of oc.ended.state M.currentTarget, oc.ended.substate.logs, oc.ended.output⟩ := by
        unfold OutCall.reply
        rw [ok]
        rfl
      rw [reply]
      exact following_finish hb ends
    · refine .call sends is (fun h => nomatch h) ?_
      have reply : oc.reply M.currentTarget =
          ⟨false, .of oc.ended.state M.currentTarget, #[], oc.ended.output⟩ := by
        unfold OutCall.reply
        cases h : oc.ended.error with
        | none => exact absurd h bad
        | some x => rfl
      rw [reply]
      exact following_revert hb ends (by rintro _ ⟨⟩; rfl)

theorem following_delegation (h : IsDelegated M) :
    Cases (following M state substate (delegationScript M w)) M w substate.logs := by
  obtain ⟨other, which⟩ := h
  exact {
    malformed := fun h => by
      obtain ⟨⟨k, hk, hs⟩, no⟩ := h
      exact (which.elim (fun h => h.2 k hk hs) no).elim
    hasImplementation := fun h => (which.elim (fun n => n.1 h) fun ⟨_, r⟩ => not_initialize r h).elim
    initializes := fun h => (which.elim (fun n => n.1 h) fun ⟨_, r⟩ => not_initialize r h).elim
    fallback := fun h => absurd h other
    delegated := fun _ => delegates_following
    admin := fun h => absurd h other
    implementation := fun h => absurd h other
    upgradeTo := fun h => absurd h other
    upgradeToAndCall := fun h => absurd h other }

theorem f2_delegation : AavePoolEth.f2_delegation := obeys_of fun _ _ _ _ _ h => following_delegation h

theorem following_fallback (admin : M.caller = PROXY_ADMIN) (free : CallsNoProxyFunction M) :
    Cases (following M state substate (.revert (some ADMIN_CANNOT_FALL_BACK))) M w substate.logs := by
  exact {
    malformed := fun h => by
      obtain ⟨⟨k, hk, hs⟩, _⟩ := h
      exact (free.2 k hk hs).elim
    hasImplementation := fun h => (free.1 h).elim
    initializes := fun h => (free.1 h).elim
    fallback := fun _ _ b hb ended ends => following_revert hb ends (by rintro _ ⟨⟩; rfl)
    delegated := fun h => absurd admin h.1
    admin := fun _ h => (has_function h free).elim
    implementation := fun _ h => (has_function h free).elim
    upgradeTo := fun _ _ h => (has_function h free).elim
    upgradeToAndCall := fun _ _ _ h => (has_function h free).elim }

theorem f2_admin_cannot_fall_back : AavePoolEth.f2_admin_cannot_fall_back :=
  obeys_of fun _ _ _ _ _ ⟨admin, free⟩ => following_fallback admin free

theorem encodeArgs_word (v : U256) : encodeArgs [.word v] = wordBytes v := by
  simp only [encodeArgs, Abi.encode, Abi.heads, Abi.tails, ByteArray.append_empty]

/-- F-1: when the new implementation has code, the upgrade follows its script. -/
theorem ifCode_yes {i : Address} {script : Script} {ended : Frame} (has : HasCodeHash w.base i)
    (h : Follows M state substate ended script calls) :
    Follows M state substate ended (ifCode w i script) calls := by
  unfold ifCode
  split
  · rename_i same
    rw [ite_eq_left (same.mpr has)]
    exact h
  · exact .one h

/-- F-1: when it has none, the upgrade reverts. -/
theorem ifCode_no {i : Address} {script : Script} {ended : Frame} (no : ¬HasCodeHash w.base i)
    (h : Follows M state substate ended (.revert none) calls) :
    Follows M state substate ended (ifCode w i script) calls := by
  unfold ifCode
  split
  · rename_i same
    rw [ite_eq_right (fun has => no (same.mp has))]
    exact h
  · exact .other h

theorem following_admin {request : AdminCall} (admin : M.caller = PROXY_ADMIN) (asked : Requests M request) :
    Cases (following M state substate (adminScript request M w)) M w substate.logs := by
  exact {
    malformed := fun h => absurd ⟨_, asked⟩ h.2
    hasImplementation := fun h => (not_initialize asked h).elim
    initializes := fun h => (not_initialize asked h).elim
    fallback := fun _ h => (has_function asked h).elim
    delegated := fun h => absurd admin h.1
    admin := fun _ h b hb ended ends => by
      cases requests_unique asked h
      show Follows _ _ _ _ (.finish w #[] (encodeArgs [.word PROXY_ADMIN.toU256])) _
      rw [encodeArgs_word]
      exact following_finish hb ends
    implementation := fun _ h b hb ended ends => by
      cases requests_unique asked h
      show Follows _ _ _ _ (.finish w #[] (encodeArgs [.word w.implementation.toU256])) _
      rw [encodeArgs_word]
      exact following_finish hb ends
    upgradeTo := fun _ i h => by
      cases requests_unique asked h
      exact {
        noCode := fun no b out hb ended ends => ifCode_no no (following_revert hb ends (fun _ h => nomatch h))
        static := fun _ _ => trivial
        wrote := fun _ _ _ _ _ _ => ⟨trivial, fun _ early => .early early⟩
        rest := fun has _ b hb ended ends => ifCode_yes has (.one (following_finish hb ends)) }
    upgradeToAndCall := fun _ i data h => by
      cases requests_unique asked h
      exact {
        noCode := fun no b out hb ended ends => ifCode_no no (following_revert hb ends (fun _ h => nomatch h))
        static := fun _ _ => trivial
        wrote := fun _ _ _ _ _ _ => ⟨trivial, fun _ early => .early early⟩
        rest := fun has _ => by
          refine ⟨fun deep b hb ended ends => ifCode_yes has (.one (.refused deep
            (following_revert hb ends (by rintro _ ⟨⟩; rfl)))), fun oc sends is => ⟨fun _ ended early =>
              ifCode_yes has (.one (.call sends is (fun h => nomatch h) (.early early))),
              fun ok b hb ended ends => ?_, fun bad b hb ended ends => ?_⟩⟩
          · refine ifCode_yes has (.one (.call sends is (fun h => nomatch h) ?_))
            have reply : oc.reply M.currentTarget =
                ⟨true, .of oc.ended.state M.currentTarget, oc.ended.substate.logs, oc.ended.output⟩ := by
              unfold OutCall.reply
              rw [ok]
              rfl
            rw [reply]
            exact following_finish hb ends
          · refine ifCode_yes has (.one (.call sends is (fun h => nomatch h) ?_))
            have reply : oc.reply M.currentTarget =
                ⟨false, .of oc.ended.state M.currentTarget, #[], oc.ended.output⟩ := by
              unfold OutCall.reply
              cases h : oc.ended.error with
              | none => exact absurd h bad
              | some x => rfl
            rw [reply]
            exact following_revert hb ends (by rintro _ ⟨⟩; rfl) } }

theorem f1_admin_functions : AavePoolEth.f1_admin_functions :=
  obeys_of fun _ _ _ _ _ ⟨admin, asked⟩ => following_admin admin asked

/-! ## Admin separation -/

/-- The goal that at each moment these are the calls so far. -/
def sending (φ : List OutCall → Prop) : Goal where
  stop _ _ := True
  sent calls _ := φ calls
  wrote _ _ _ := True

/-- What is left for a goal about the calls alone: the two places where the proxy sends one. -/
theorem cases_sending {φ : List OutCall → Prop} (start : φ []) (has : HasImplementation w)
    (delegated : IsDelegated M → ∀ oc : OutCall, oc.Sends M .delegatecall w.implementation M.calldata →
      w.Is M.currentTarget oc.caller.state → φ [oc])
    (upgrade : M.caller = PROXY_ADMIN → ∀ i data, Requests M (.upgradeToAndCall i data) →
      ∀ oc : OutCall, oc.Sends M .delegatecall i data → φ [oc]) :
    Cases (sending φ) M w log0 where
  malformed _ _ _ _ := trivial
  hasImplementation _ := has
  initializes _ _ _ _ := trivial
  fallback _ _ _ _ := trivial
  delegated h := ⟨fun _ _ _ => trivial, fun oc sends is => ⟨fun _ => delegated h oc sends is, fun _ _ _ => trivial,
    fun _ _ _ => trivial⟩⟩
  admin _ _ _ _ := trivial
  implementation _ _ _ _ := trivial
  upgradeTo _ _ _ := ⟨fun _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ _ _ => ⟨trivial, start⟩,
    fun _ _ _ _ => trivial⟩
  upgradeToAndCall admin i data h := ⟨fun _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ _ _ => ⟨trivial, start⟩,
    fun _ _ => ⟨fun _ _ _ => trivial, fun oc sends _ => ⟨fun _ => upgrade admin i data h oc sends, fun _ _ _ => trivial,
      fun _ _ _ => trivial⟩⟩⟩

theorem i2_admin_never_delegates : AavePoolEth.i2_admin_never_delegates := by
  intro M state entry substate entrySubstate calls evm call admin entered has visits
  exact (proxy_visits (Q := sending fun calls => calls = [] ∨ ∃ c implementation data, calls = [c] ∧
      Requests M (.upgradeToAndCall implementation data) ∧ c.Sends M .delegatecall implementation data)
    call entered visits (fun _ => .inl rfl)
    (cases_sending (.inl rfl) has (fun h => absurd admin h.1)
      fun _ i data h oc sends => .inr ⟨oc, i, data, rfl, h, sends⟩)).sent

theorem i2_others_only_delegate : AavePoolEth.i2_others_only_delegate := by
  intro M state entry substate entrySubstate calls evm call other entered has visits
  exact (proxy_visits (Q := sending fun calls => calls = [] ∨ ∃ c, calls = [c] ∧
      c.Sends M .delegatecall (World.of entry M.currentTarget).implementation M.calldata ∧
      (World.of entry M.currentTarget).Is M.currentTarget c.caller.state)
    call entered visits (fun _ => .inl rfl)
    (cases_sending (.inl rfl) has (fun _ oc sends is => .inr ⟨oc, rfl, sends, is⟩) fun h => absurd h other)).sent

/-- Two states that are the same world read the same. -/
theorem readsAs_of_is {s s' : TransactionState} {a : Address} (h : (World.of s a).Is a s') : s'.ReadsAs s := by
  refine ⟨fun o _ => ⟨h.accounts o, fun key => ?_, fun key => ?_⟩, h.codes⟩
  · by_cases ho : o = a
    · subst ho
      have : s'.getStorage o (EthLib.Base.U256.fromBeBytes key).toBeBytes =
        s.getStorage o (EthLib.Base.U256.fromBeBytes key).toBeBytes := h.storage _
      rwa [EthLib.Base.U256.toBeBytes_fromBeBytes] at this
    · exact h.otherStorage o key ho
  · by_cases ho : o = a
    · subst ho
      have : s'.getTransientStorage o (EthLib.Base.U256.fromBeBytes key).toBeBytes =
        s.getTransientStorage o (EthLib.Base.U256.fromBeBytes key).toBeBytes := h.transient _
      rwa [EthLib.Base.U256.toBeBytes_fromBeBytes] at this
    · exact h.otherTransient o key ho

/-- The goal that a run succeeds only with the outcome of the implementation. -/
def passing : Goal where
  stop calls b := b.error = none → ∃ c, calls = [c] ∧ c.ended.error = none ∧ b.output = c.ended.output ∧
    b.state.ReadsAs c.ended.state
  sent _ _ := True
  wrote _ _ _ := True

theorem i2_others_never_administer : AavePoolEth.i2_others_never_administer := by
  intro M state entry substate calls ended call other has runs ok
  obtain ⟨entrySubstate, stopped, entered, path, halted, rolled⟩ := runs
  have fails : ∀ {calls : List OutCall} {b : Frame} {out : ByteArray}, RevertedWith b out → passing.stop calls b := by
    intro calls b out hb h
    rw [hb.error] at h
    cases h
  have cases_ : Cases passing M (.of entry M.currentTarget) entrySubstate.logs := {
    malformed := fun _ _ _ hb => fails hb
    hasImplementation := fun _ => has
    initializes := fun _ _ _ hb => fails hb
    fallback := fun h => absurd h other
    delegated := fun _ => ⟨fun _ _ hb => fails hb, fun oc _ _ => ⟨fun _ => trivial, fun ok b hb _ =>
      ⟨oc, rfl, ok, hb.output, readsAs_of_is hb.world⟩, fun _ _ hb => fails hb⟩⟩
    admin := fun h => absurd h other
    implementation := fun h => absurd h other
    upgradeTo := fun h => absurd h other
    upgradeToAndCall := fun h => absurd h other }
  have good := good_of_path (p := anySize) (Q := passing) (fits_of call) (limits_of call) STEPS (fun _ _ => trivial)
    (meets_of call cases_) path (calls_real (p := anySize) (by decide) call.gas path)
  have same : ended = stopped ∧ stopped.error = none := by
    unfold rollbackOnError at rolled
    split at rolled
    · rename_i failed
      rw [rolled] at ok
      have : stopped.error = none := ok
      rw [this] at failed
      cases failed
    · rename_i failed
      exact ⟨rolled, Option.not_isSome_iff_eq_none.mp failed⟩
  obtain ⟨rfl, ok⟩ := same
  rcases good.stop halted with early | stop
  · rcases early with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [ok] at h <;> cases h
  · exact stop ok

end AaveV3EthereumVerify.Proofs.Proxy
