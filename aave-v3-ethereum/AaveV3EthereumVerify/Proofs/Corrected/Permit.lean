import AaveV3EthereumVerify.Proofs.Corrected.Operations

/-!
# I-10: a permit that fails changes nothing (`AaveV3EthereumVerify.Proofs.Corrected.Permit`)

After a `permit` that failed, the run of `supplyWithPermit` or `repayWithPermit` is one of `supply` or `repay`. The tree
after the permit is the tree of the plain function, and the world reads as before the permit.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Spec

/-! ## A run is a completed call -/

/-- A path to a stopped frame is the run of the interpreter. -/
theorem runFrame_of_path {bound : Nat} {runChild : MessageRunner Spec.F Nat bound} {evm last : Frame}
    {calls : List OutCall} (path : Path runChild evm calls last) (stopped : last.running = false) :
    ∀ within, runFrame (step Spec.F) (step_decreases Spec.F) bound runChild evm within = .ok last := by
  induction path with
  | here => exact fun _ => runFrame_of_running_eq_false stopped
  | own first tail ih =>
    intro within
    cases first with
    | next running h =>
      rw [runFrame_of_step_eq_next running h]
      exact ih stopped _
    | halt running h halts =>
      rw [runFrame_of_step_eq_error running h (by simpa using halts)]
      have := ih stopped (Nat.le_trans (Nat.zero_le _) (Nat.zero_le _))
      rwa [runFrame_of_running_eq_false rfl] at this
  | call running sent lt ran resumed tail ih =>
    intro within
    rw [runFrame_of_step_eq_child running sent lt ran resumed]
    exact ih stopped _
  | callHalt running sent lt ran failed halts =>
    exact fun _ => runFrame_of_step_eq_child_error running sent lt ran failed (by simpa using halts)

/-- A run of a message is a completed call of it. -/
theorem completed_of_runs {M : Msg} {state entry : TransactionState} {substate : Substate} {calls : List OutCall}
    {ended : Frame} (noPrecompile : precompileAddress Spec.F M = none)
    (runs : Runs M state substate entry calls ended) : Completed M state substate ended := by
  obtain ⟨entrySubstate, stopped, entered, path, halted, rolled⟩ := runs
  have ran := runFrame_of_path path halted
  have key : (processMessage (Meter := Nat) Spec.F M state substate).map Subtype.val = .ok ended := by
    rw [rolled]
    rcases entered with ⟨still, rfl, rfl⟩ | ⟨transfers, moved, rfl⟩
    · exact Logic.processMessage_map_val still noPrecompile (ran _)
    · exact Logic.processMessage_map_val_value transfers moved noPrecompile (ran _)
  unfold Completed
  cases h : processMessage (Meter := Nat) Spec.F M state substate with
  | error e => rw [h] at key; cases key
  | ok last =>
    rw [h] at key
    obtain ⟨last, within⟩ := last
    cases key
    exact ⟨within, rfl⟩

/-! ## Worlds that read the same -/

variable {M : Msg} {state : TransactionState} {substate : Substate} {whole : Script} {e : Env} {log0 : Array Log}
  {a : Address} {w w' : World}

/-- `w'` reads as `w`, for the code of `a`. -/
structure Alike (a : Address) (w w' : World) : Prop where
  storage : w'.storage = w.storage
  transient : w'.transient = w.transient
  otherStorage : ∀ o key, o ≠ a → w'.base.getStorage o key = w.base.getStorage o key
  otherTransient : ∀ o key, o ≠ a → w'.base.getTransientStorage o key = w.base.getTransientStorage o key
  accounts : ∀ o, w'.base.getAccountOptional o = w.base.getAccountOptional o
  codes : ∀ hash, w'.base.getCode hash = w.base.getCode hash

theorem Alike.refl (w : World) : Alike a w w :=
  ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem Alike.symm (h : Alike a w w') : Alike a w' w :=
  ⟨h.storage.symm, h.transient.symm, fun o k ho => (h.otherStorage o k ho).symm,
    fun o k ho => (h.otherTransient o k ho).symm, fun o => (h.accounts o).symm, fun k => (h.codes k).symm⟩

/-- Two worlds that describe one state read the same. -/
theorem Alike.of {s : TransactionState} (h : w.Is a s) (h' : w'.Is a s) : Alike a w w' :=
  ⟨funext fun k => (h'.storage k).symm.trans (h.storage k), funext fun k => (h'.transient k).symm.trans (h.transient k),
    fun o k ho => (h'.otherStorage o k ho).symm.trans (h.otherStorage o k ho),
    fun o k ho => (h'.otherTransient o k ho).symm.trans (h.otherTransient o k ho),
    fun o => (h'.accounts o).symm.trans (h.accounts o), fun k => (h'.codes k).symm.trans (h.codes k)⟩

theorem Alike.is (h : Alike a w w') {s : TransactionState} (is : w.Is a s) : w'.Is a s :=
  ⟨fun k => (is.storage k).trans (congrFun h.storage k).symm, fun k => (is.transient k).trans (congrFun h.transient k).symm,
    fun o k ho => (is.otherStorage o k ho).trans (h.otherStorage o k ho).symm,
    fun o k ho => (is.otherTransient o k ho).trans (h.otherTransient o k ho).symm,
    fun o => (is.accounts o).trans (h.accounts o).symm, fun k => (is.codes k).trans (h.codes k).symm⟩

theorem Alike.store (h : Alike a w w') (k v : U256) : Alike a (w.store k v) (w'.store k v) :=
  { h with storage := by unfold World.store; simp only [h.storage] }

theorem Alike.tstore (h : Alike a w w') (k v : U256) : Alike a (w.tstore k v) (w'.tstore k v) :=
  { h with transient := by unfold World.tstore; simp only [h.transient] }

theorem Alike.value (h : Alike a w w') (r : Read) : r.value M e w' = r.value M e w := by
  cases r with
  | sload _ => exact congrFun h.storage _
  | tload _ => exact congrFun h.transient _
  | codesize _ =>
    show codeSizeWord _ _ = codeSizeWord _ _
    unfold codeSizeWord TransactionState.getAccountCode TransactionState.getAccount
    rw [h.accounts, h.codes]
  | codehash _ =>
    show codeHashWord (TransactionState.getAccount _ _) = codeHashWord (TransactionState.getAccount _ _)
    unfold TransactionState.getAccount
    rw [h.accounts]

/-- From one goal to another one, in a world that reads the same. `R` relates the calls that the goals look at. -/
theorem Tree.holds_transfer {Q Q' : Goal} {R : List OutCall → List OutCall → Prop}
    (more : ∀ d d' oc, M.depth < STACK_DEPTH_LIMIT → R d d' → R (d ++ [oc]) (d' ++ [oc]))
    (stop : ∀ d d' b, R d d' → Q.stop d b → Q'.stop d' b) (sent : ∀ d d' s, R d d' → Q.sent d s → Q'.sent d' s)
    (wrote : ∀ d d' s s', R d d' → Q.wrote d s s' → Q'.wrote d' s s') (static : Q.static → Q'.static) :
    ∀ (t : Tree) (c c' : Cfg), Alike M.currentTarget c.w c'.w → c'.logs = c.logs → R c.done c'.done →
      t.holds (fun _ _ => False) Q M log0 e c → t.holds (fun _ _ => False) Q' M log0 e c'
  | .stuck _, _, _, _, _, _, h => h
  | .cut _, _, _, _, _, _, h => h
  | .stop _, _, _, w, l, r, h => fun b h1 h2 h3 h4 h5 => stop _ _ b r (h b h1 h2 h3 (w.symm.is h4) (by rw [h5, l]))
  | .revert _, _, _, _, _, r, h => fun b h1 h2 h3 => stop _ _ b r (h b h1 h2 h3)
  | .bad _, _, _, _, _, r, h => fun b h1 h2 => stop _ _ b r (h b h1 h2)
  | .branch _ yes no, _, _, w, l, r, h =>
    ⟨fun t => holds_transfer more stop sent wrote static yes _ _ w l r (h.1 t),
      fun n => holds_transfer more stop sent wrote static no _ _ w l r (h.2 n)⟩
  | .read rd _ next, _, _, w, l, r, h => fun hr =>
    holds_transfer more stop sent wrote static next _ _ w l r (h (hr.trans (w.value rd)))
  | .sstore k v next, c, c', w, l, r, h => ⟨fun s => static (h.1 s), fun live =>
    ⟨fun s s' hs hs' =>
      have now := (h.2 live).1 s s' (w.symm.is hs) ((w.store _ _).symm.is hs')
      ⟨wrote _ _ s s' r now.1, sent _ _ s' r now.2⟩,
      holds_transfer more stop sent wrote static next { c with w := c.w.store (k.eval M e) (v.eval M e) }
        { c' with w := c'.w.store (k.eval M e) (v.eval M e) } (w.store _ _) l r (h.2 live).2⟩⟩
  | .tstore k v next, c, c', w, l, r, h => ⟨fun s => static (h.1 s), fun live =>
    ⟨fun s s' hs hs' =>
      have now := (h.2 live).1 s s' (w.symm.is hs) ((w.tstore _ _).symm.is hs')
      ⟨wrote _ _ s s' r now.1, sent _ _ s' r now.2⟩,
      holds_transfer more stop sent wrote static next { c with w := c.w.tstore (k.eval M e) (v.eval M e) }
        { c' with w := c'.w.tstore (k.eval M e) (v.eval M e) } (w.tstore _ _) l r (h.2 live).2⟩⟩
  | .log topics data next, c, c', w, l, r, h => ⟨fun s => static (h.1 s), fun live =>
    holds_transfer more stop sent wrote static next { c with logs := c.logs.push (logOf M e topics data) }
      { c' with logs := c'.logs.push (logOf M e topics data) } w (congrArg (Array.push · (logOf M e topics data)) l) r
      (h.2 live)⟩
  | .call kind _ _ _ _ next, c, c', w, l, r, h => ⟨fun oc sends is real flag reply =>
    have now := h.1 oc sends (w.symm.is is) ⟨fun hk => w.symm.is (real.1 hk), real.2⟩ flag reply
    have r := more _ _ oc real.2.2 r
    have w : Alike M.currentTarget (worldAfter kind c.w oc M.currentTarget) (worldAfter kind c'.w oc M.currentTarget) := by
      cases kind <;> first | exact w | exact .refl _
    have l : logsAfter kind c'.logs oc = logsAfter kind c.logs oc := by rw [l]
    ⟨fun s hs => sent _ _ s r (now.1 s hs), holds_transfer more stop sent wrote static next _ _ w l r now.2⟩,
    fun deep flag reply => holds_transfer more stop sent wrote static next _ _ w l r (h.2 deep flag reply)⟩

/-! ## After the first call -/

/-- The goal that a run does what `whole` says after its first call, if that call went to code and failed. -/
def onceFailed (M : Msg) (state : TransactionState) (substate : Substate) (whole : Script) : Goal where
  stop calls b := ∀ first rest, calls = first :: rest → HasCode first.caller.state first.message.currentTarget →
    first.ended.error ≠ none → ∀ ended, Ends state b ended → Follows M state substate ended whole rest
  sent calls _ := ∀ first rest, calls = first :: rest → HasCode first.caller.state first.message.currentTarget →
    first.ended.error ≠ none → ∀ ended, StoppedEarly M state ended → Follows M state substate ended whole rest
  wrote _ _ _ := True
  static := True

/-- Before any call, the tree `t` leads to such runs. -/
def Yet (M : Msg) (state : TransactionState) (substate : Substate) (whole : Script) (e : Env) (t : Tree) (w : World) :
    Prop :=
  t.holds (fun _ _ => False) (onceFailed M state substate whole) M substate.logs e ⟨w, #[], []⟩

theorem Yet.revert {out : List Piece} : Yet M state substate whole e (.revert out) w :=
  fun _ _ _ _ _ _ h => nomatch h

theorem Yet.refuse {cond : W} {out : List Piece} {next : Tree} (go : Yet M state substate whole e next w) :
    Yet M state substate whole e (.branch cond (.revert out) next) w := ⟨fun _ => Yet.revert, fun _ => go⟩

theorem Yet.need {cond : W} {out : List Piece} {next : Tree} (go : Yet M state substate whole e next w) :
    Yet M state substate whole e (.branch cond next (.revert out)) w := ⟨fun _ => go, fun _ => Yet.revert⟩

theorem Yet.read {r : Read} {i : Nat} {next : Tree} (go : Yet M state substate whole e next w) :
    Yet M state substate whole e (.read r i next) w := fun _ => go

/-- The first call, when the tree does what `script` says from there on, in any world. -/
theorem Yet.call {d : W} {input : List Piece} {i k : Nat} {next : Tree} {script : World → Array Log → Script}
    (is_whole : ∀ ended calls, Follows M state substate ended (script w #[]) calls →
      Follows M state substate ended whole calls)
    (go : ∀ (whole : Script) (c : Cfg), Does (fun _ _ => False) True M state substate whole e next c (script c.w c.logs)) :
    Yet M state substate whole e (.call .call d input i k next) w := by
  refine ⟨fun oc sends is real flag reply => ?_, fun deep flag reply => ?_⟩
  · by_cases ok : oc.ended.error = none
    · -- A call that succeeds is none of those.
      refine ⟨fun _ _ first rest h _ bad => absurd ok (by cases h; exact bad), ?_⟩
      have all := go (script (.of oc.ended.state M.currentTarget) (logsAfter .call #[] oc))
        ⟨.of oc.ended.state M.currentTarget, logsAfter .call #[] oc, []⟩ Left.all
      refine Tree.holds_transfer (R := fun _ d' => ∃ r, d' = oc :: r) ?_ ?_ ?_ (fun _ _ _ _ _ _ => trivial)
        (fun _ => trivial) next ⟨.of oc.ended.state M.currentTarget, logsAfter .call #[] oc, []⟩ _ (.refl _) rfl
        ⟨[], rfl⟩ all
      · rintro _ _ next _ ⟨r, rfl⟩
        exact ⟨r ++ [next], rfl⟩
      · rintro _ _ _ ⟨r, rfl⟩ _ first rest h _ bad
        cases h
        exact absurd ok bad
      · rintro _ _ _ ⟨r, rfl⟩ _ first rest h _ bad
        cases h
        exact absurd ok bad
    · have failed : oc.ended.error.isSome = true := by
        cases h : oc.ended.error with
        | none => exact absurd h ok
        | some _ => rfl
      have undone := real.2.1.undone (by rw [sends.target]; rfl) failed
      have alike : Alike M.currentTarget w (.of oc.ended.state M.currentTarget) :=
        .of (is.of_readsAs undone) (World.of_is ..)
      have logs : logsAfter .call #[] oc = #[] := by
        show #[] ++ (if oc.ended.error.isNone then _ else _) = _
        rw [ite_eq_right (by rw [Option.isNone_iff_eq_none]; exact ok)]
        rfl
      have all := go whole ⟨w, #[], []⟩ is_whole
      refine ⟨fun _ _ first rest h _ _ ended early => ?_, ?_⟩
      · cases h
        exact is_whole ended [] (.early early)
      · refine Tree.holds_transfer (R := fun d d' => d' = oc :: d) ?_ ?_ ?_ (fun _ _ _ _ _ _ => trivial)
          (fun _ => trivial) next _ _ alike logs rfl all
        · rintro _ _ _ _ rfl
          rfl
        · rintro _ _ _ rfl stop first rest h _ _ ended ends
          cases h
          exact (stop ended ends).2
        · rintro _ _ _ rfl sent first rest h _ _ ended early
          cases h
          exact sent ended early
  · -- At the limit of the depth there is no call at all.
    have all := go whole ⟨w, #[], []⟩ is_whole
    refine Tree.holds_transfer (R := fun _ d' => d' = []) (fun _ _ _ shallow _ => absurd shallow (Nat.not_lt.mpr deep))
      ?_ ?_ (fun _ _ _ _ _ _ => trivial) (fun _ => trivial) next _ _ (.refl _) rfl rfl all
    · rintro _ _ _ rfl _ _ _ h
      cases h
    · rintro _ _ _ rfl _ _ _ h
      cases h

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

variable {M : Msg} {state : TransactionState} {substate : Substate} {whole : Script} {e : Env} {label : ByteArray}
  {w : World}

/-- The reentrancy flag is clear when the code goes on. -/
theorem yet_guarded {i : Nat} {next : Tree} (go : ¬w.Entered → Yet M state substate whole e next w.enter) :
    Yet M state substate whole e
      (.read (.tload G) i <| .branch (.var i) (error 0x3ee5aeb5) <| .tstore G (.lit 1) next) w := by
  intro h
  have h : e.w i = w.transient GUARD_SLOT := h.trans (congrArg w.transient guard_slot)
  refine ⟨fun _ => Yet.revert, fun clear => ⟨fun _ => trivial, fun _ => ⟨fun _ _ _ _ => ⟨trivial, fun _ _ h => nomatch h⟩, ?_⟩⟩⟩
  have clear : e.w i = 0 := Classical.not_not.mp fun h => clear ((W.true_iff _).mpr h)
  have free : ¬w.Entered := fun h1 => by
    have h1 : w.transient GUARD_SLOT = 1 := h1
    rw [← h, clear] at h1
    exact absurd h1 (by decide)
  have go := go free
  rw [← show w.tstore (G.eval M e) 1 = w.enter by rw [guard_slot]; rfl] at go
  exact go

/-- The body of a guarded function does what the function does. -/
theorem follows_guarded {body : World → Script} (free : ¬w.Entered) {ended : Frame} {calls : List OutCall}
    (h : Follows M state substate ended (body w.enter) calls) : Follows M state substate ended (guarded w body) calls := by
  unfold guarded
  rwa [ite_eq_right free]

theorem supply_yet {asset onBehalfOf : Address} {amount deadline r s : U256} {referral : BitVec 16} {v : BitVec 8}
    (A : Args M.calldata 0x02c205f0 [asset.toU256, amount, onBehalfOf.toU256, numWord referral, deadline, numWord v, r, s])
    (small : Small M e) :
    Yet M state substate (poolScript ⟨.supply asset amount onBehalfOf referral, label⟩ M w) e supplyWithPermitTree w := by
  have a0 : (cd 4).eval M e = asset.toU256 := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = amount := args_word A 1 rfl
  have a2 : (cd 0x44).eval M e = onBehalfOf.toU256 := args_word A 2 rfl
  have a3 : (cd 0x64).eval M e = numWord referral := args_word A 3 rfl
  have a5 : (cd 0xa4).eval M e = numWord v := args_word A 5 rfl
  have f0 := fits_address a0
  have f2 := fits_address a2
  have f3 : (fits (cd 0x64) 0xffff).eval M e ≠ 0 := fits_num a3
  have f5 : (fits (cd 0xa4) 0xff).eval M e ≠ 0 := fits_num a5
  have hF := holds_cons f0 (holds_cons f2 (holds_cons f3 (holds_cons f5 holds_nil)))
  refine .refuse <| .need <| .need <| .need <| .need <| yet_guarded fun free => .read <| .need <|
    .call (script := fun w logs => supplying M w logs asset amount onBehalfOf referral)
      (fun _ _ h => follows_guarded (body := fun w => supplying M w #[] asset amount onBehalfOf referral) free h)
      fun _ c => .branch (fun _ => ?_) fun _ => ?_
  all_goals
    exact does_supplying small (fun _ => trivial) hF a0 a1 a2 a3 (by decide +kernel) (by decide +kernel)

theorem repay_yet {asset onBehalfOf : Address} {amount mode deadline r s : U256} {v : BitVec 8}
    (A : Args M.calldata 0xee3e210b [asset.toU256, amount, mode, onBehalfOf.toU256, deadline, numWord v, r, s])
    (small : Small M e) :
    Yet M state substate (poolScript ⟨.repay asset amount mode onBehalfOf, label⟩ M w) e repayWithPermitTree w := by
  have a0 : (cd 4).eval M e = asset.toU256 := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = amount := args_word A 1 rfl
  have a2 : (cd 0x44).eval M e = mode := args_word A 2 rfl
  have a3 : (cd 0x64).eval M e = onBehalfOf.toU256 := args_word A 3 rfl
  have a5 : (cd 0xa4).eval M e = numWord v := args_word A 5 rfl
  have f0 := fits_address a0
  have f3 := fits_address a3
  have f5 : (fits (cd 0xa4) 0xff).eval M e ≠ 0 := fits_num a5
  have hF := holds_cons f0 (holds_cons f3 (holds_cons f5 holds_nil))
  refine .refuse <| .need <| .need <| .need <| yet_guarded fun free => .read <| .need <|
    .call (script := fun w logs => repaying M w logs asset amount mode onBehalfOf false)
      (fun _ _ h => follows_guarded (body := fun w => repaying M w #[] asset amount mode onBehalfOf false) free h)
      fun _ c => .branch (fun _ => ?_) fun _ => ?_
  all_goals
    exact does_repaying (u := cd 0x64) (b := .lit 0) small (fun _ => trivial) hF a0 a1 a2 a3 rfl (by decide +kernel)
      (by decide +kernel)

theorem i10_failed_permit_changes_nothing : AavePoolEthImpl.i10_failed_permit_changes_nothing := by
  intro request plain M state entry substate first rest ended call wf isPlain runs coded failed
  have completed := completed_of_runs call.noPrecompile runs
  obtain ⟨entrySubstate, stopped, entered, path, halted, rolled⟩ := runs
  have ends := ends_of_completed completed rolled
  obtain ⟨rfl, rfl⟩ := entry_eq entered wf.value
  have finish : ∀ f ∈ FUNCTIONS, f.straight = true → HasSelector M.calldata f.selector →
      (∀ e, anySize.L.Hold M e → Yet M entry entrySubstate (poolScript ⟨plain, request.label⟩ M (.of entry M.currentTarget))
        e f.tree (.of entry M.currentTarget)) →
      Behaves M entry entrySubstate ended (poolScript ⟨plain, request.label⟩ M (.of entry M.currentTarget)) rest := by
    intro f hf straight has tree
    have good := good_of_fn hf call wf.value has
      (Q := onceFailed M entry entrySubstate (poolScript ⟨plain, request.label⟩ M (.of entry M.currentTarget)))
      (fun _ _ _ _ h => nomatch h) (fun _ _ _ => False) (fun e hold => tree e hold)
      (fun i x hx => by rw [loops_of_straight straight] at hx; simp at hx) path
    refine .inl ((good.stop halted).elim (fun early => ?_) fun stop => stop first rest rfl coded failed ended ends)
    exact good.sent first rest rfl coded failed ended (StoppedEarly.of_early early ends)
  obtain ⟨req, label⟩ := request
  cases req with
  | supplyWithPermit asset amount onBehalfOf referral deadline v r s =>
    obtain rfl := Option.some.inj isPlain
    exact finish supplyWithPermitFn (member 2 rfl) rfl (has_of_args wf.decodes) fun e hold =>
      supply_yet wf.decodes (small_of call hold (by decide) (by decide))
  | repayWithPermit asset amount mode onBehalfOf deadline v r s =>
    obtain rfl := Option.some.inj isPlain
    exact finish repayWithPermitFn (member 6 rfl) rfl (has_of_args wf.decodes) fun e hold =>
      repay_yet wf.decodes (small_of call hold (by decide) (by decide))
  | _ => cases isPlain

end AaveV3EthereumVerify.Proofs.Pool
