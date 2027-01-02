import AaveV3EthereumVerify.Proofs.Proxy.Conditions

/-!
# All cases of the proxy (`AaveV3EthereumVerify.Proofs.Proxy.Walk`)

`Cases Q M w log0` asks of a goal `Q` what each case of the proxy must give it, in the words of the
specification. `proxyTree_meets` shows that this is enough: the tree of the code has no other case.
-/

namespace AaveV3EthereumVerify.Proofs.Proxy

open EthLib.Base (U256 Address toAddressMasked byteAtOrZero eq_of_byteAtOrZero
  byteAtOrZero_of_size_le)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.AavePoolEth
open AaveV3EthereumVerify.Proofs.Sym

variable {M : Msg} {e : Env} {K : SFrame → Cfg → Prop} {Q : Goal} {log0 : Array Log} {c : Cfg} {w : World}

/-! ## Ends of a run -/

/-- The frame stopped with a revert and this data. -/
structure RevertedWith (b : Frame) (out : ByteArray) : Prop where
  stopped : b.running = false
  error : b.error = some .revert
  output : b.output = out

/-- The frame succeeded in this world, with these logs after `log0`, and this data. -/
structure SucceededWith (b : Frame) (w : World) (M : Msg) (log0 logs : Array Log) (out : ByteArray) : Prop where
  stopped : b.running = false
  error : b.error = none
  output : b.output = out
  world : w.Is M.currentTarget b.state
  logged : b.substate.logs = log0 ++ logs

/-! ## Leaves and branches -/

theorem holds_branch {cond : W} {yes no : Tree} {φ : Prop} (h : cond.True M e ↔ φ)
    (y : φ → yes.holds K Q M log0 e c) (n : ¬φ → no.holds K Q M log0 e c) :
    (Tree.branch cond yes no).holds K Q M log0 e c :=
  ⟨fun t => y (h.mp t), fun t => n fun p => t (h.mpr p)⟩

theorem holds_revert {out : List Piece} (h : ∀ b, RevertedWith b (bytesOf M e out) → Q.stop c.done b) :
    (Tree.revert out).holds K Q M log0 e c := fun b h1 h2 h3 => h b ⟨h1, h2, h3⟩

theorem holds_stop {out : List Piece}
    (h : ∀ b, SucceededWith b c.w M log0 c.logs (bytesOf M e out) → Q.stop c.done b) :
    (Tree.stop out).holds K Q M log0 e c := fun b h1 h2 h3 h4 h5 => h b ⟨h1, h2, h3, h4, h5⟩

/-! ## Bytes -/

theorem bufferBytes_self (data : ByteArray) : bufferBytes data 0 data.size = data := by
  refine eq_of_byteAtOrZero (size_bufferBytes ..) fun i => ?_
  rw [byteAtOrZero_bufferBytes, Nat.zero_add]
  split
  · rfl
  · rename_i h
    exact (byteAtOrZero_of_size_le (Nat.le_of_not_lt h)).symm

theorem bytesOf_calldata (h : M.calldata.size < 2 ^ 255) :
    bytesOf M e [.src .calldata (.lit 0) size] = M.calldata := by
  show bufferBytes M.calldata 0 (size.eval M e).toNat ++ ByteArray.empty = _
  rw [ByteArray.append_empty, eval_size h, bufferBytes_self]

theorem bytesOf_reply {k : Nat} (h : (e.b k).size < 2 ^ 256) :
    bytesOf M e [.src (.ret k) (.lit 0) (.rsize k)] = e.b k := by
  show bufferBytes (e.b k) 0 (BitVec.ofNat 256 (e.b k).size).toNat ++ ByteArray.empty = _
  rw [ByteArray.append_empty, ofNat_toNat h, bufferBytes_self]

theorem bytesOf_word (v : W) : bytesOf M e [.word v] = wordBytes (v.eval M e) := by
  show wordBytes _ ++ ByteArray.empty = _
  rw [ByteArray.append_empty]

/-! ## What each case must give -/

/-- What a delegation must give: the only call is the one to the implementation, and its outcome is passed on. -/
structure Delegates (Q : Goal) (M : Msg) (w : World) (log0 : Array Log) : Prop where
  deep : STACK_DEPTH_LIMIT ≤ M.depth → ∀ b, RevertedWith b .empty → Q.stop [] b
  sent : ∀ oc : OutCall, oc.Sends M .delegatecall w.implementation M.calldata →
    w.Is M.currentTarget oc.caller.state → (∀ s, Q.sent [oc] s) ∧
      (oc.ended.error = none → ∀ b, SucceededWith b (.of oc.ended.state M.currentTarget) M log0
        oc.ended.substate.logs oc.ended.output → Q.stop [oc] b) ∧
      (oc.ended.error ≠ none → ∀ b, RevertedWith b oc.ended.output → Q.stop [oc] b)

/-- What the rest of an upgrade must give, once the write to storage is done. -/
structure Upgrades (Q : Goal) (M : Msg) (w : World) (log0 : Array Log) (i : Address)
    (rest : Prop) : Prop where
  noCode : ¬HasCodeHash w.base i → ∀ b out, RevertedWith b out → Q.stop [] b
  static : HasCodeHash w.base i → M.isStatic = true → Q.static
  wrote : HasCodeHash w.base i → M.isStatic = false → ∀ s s', w.Is M.currentTarget s →
    (upgrade w i true).Is M.currentTarget s' → Q.wrote [] s s' ∧ Q.sent [] s'
  rest : HasCodeHash w.base i → M.isStatic = false → rest

/-- What a goal needs in each case of the proxy, but for an `initialize` that finds no implementation. -/
structure Usual (Q : Goal) (M : Msg) (w : World) (log0 : Array Log) : Prop where
  malformed : Malformed M → ∀ b out, RevertedWith b out → Q.stop [] b
  initializes : CallsInitialize M → ∀ b out, RevertedWith b out → Q.stop [] b
  fallback : M.caller = PROXY_ADMIN → CallsNoProxyFunction M →
    ∀ b, RevertedWith b ADMIN_CANNOT_FALL_BACK → Q.stop [] b
  delegated : IsDelegated M → Delegates Q M w log0
  admin : M.caller = PROXY_ADMIN → Requests M .admin →
    ∀ b, SucceededWith b w M log0 #[] (wordBytes PROXY_ADMIN.toU256) → Q.stop [] b
  implementation : M.caller = PROXY_ADMIN → Requests M .implementation →
    ∀ b, SucceededWith b w M log0 #[] (wordBytes w.implementation.toU256) → Q.stop [] b
  upgradeTo : M.caller = PROXY_ADMIN → ∀ i, Requests M (.upgradeTo i) →
    Upgrades Q M w log0 i (∀ b, SucceededWith b (upgrade w i true) M log0 #[upgraded M.currentTarget i] .empty →
      Q.stop [] b)
  upgradeToAndCall : M.caller = PROXY_ADMIN → ∀ i data, Requests M (.upgradeToAndCall i data) →
    Upgrades Q M w log0 i ((STACK_DEPTH_LIMIT ≤ M.depth → ∀ b, RevertedWith b .empty → Q.stop [] b) ∧
      ∀ oc : OutCall, oc.Sends M .delegatecall i data → (upgrade w i true).Is M.currentTarget oc.caller.state →
        (∀ s, Q.sent [oc] s) ∧
        (oc.ended.error = none → ∀ b, SucceededWith b (.of oc.ended.state M.currentTarget) M log0
          (#[upgraded M.currentTarget i] ++ oc.ended.substate.logs) .empty → Q.stop [oc] b) ∧
        (oc.ended.error ≠ none → ∀ b, RevertedWith b .empty → Q.stop [oc] b))

/-- What a goal needs in each case of the proxy, when there is an implementation. -/
structure Cases (Q : Goal) (M : Msg) (w : World) (log0 : Array Log) : Prop extends Usual Q M w log0 where
  hasImplementation : CallsInitialize M → HasImplementation w

/-! ## The parts of the tree -/

theorem flag_iff {i : Nat} {oc : OutCall} (h : e.w i = if oc.ended.error.isNone then 1 else 0) :
    (W.var i).True M e ↔ oc.ended.error = none := by
  show e.w i ≠ 0 ↔ _
  rw [h]
  cases oc.ended.error <;> simp

theorem delegated_holds (hs : M.calldata.size < 2 ^ 255) (small : ∀ k, (e.b k).size < 2 ^ 256)
    (h : Delegates Q M w log0) : delegated.holds K Q M log0 e ⟨w, #[], []⟩ := by
  intro read
  have read : e.w 0 = w.storage IMPLEMENTATION_SLOT := read
  have dest : toAddressMasked ((W.var 0).eval M e) = w.implementation := congrArg toAddressMasked read
  refine ⟨fun oc sends is _ flag out => ?_, fun deep flag out => ?_⟩
  · rw [dest, bytesOf_calldata hs] at sends
    obtain ⟨h1, h2, h3⟩ := h.sent oc sends is
    refine ⟨fun s _ => h1 s, holds_branch (flag_iff flag) (fun ok => ?_) (fun bad => ?_)⟩
    · refine holds_stop fun b hb => h2 ok b ?_
      rw [bytesOf_reply (small 0), out] at hb
      refine ⟨hb.stopped, hb.error, hb.output, hb.world, hb.logged.trans ?_⟩
      show log0 ++ (#[] ++ (if oc.ended.error.isNone then _ else _)) = _
      rw [ok, Array.empty_append]
      rfl
    · refine holds_revert fun b hb => h3 bad b ?_
      rwa [bytesOf_reply (small 0), out] at hb
  · refine holds_branch (φ := False) ?_ (fun h => h.elim) (fun _ => ?_)
    · show e.w 2 ≠ 0 ↔ _
      rw [flag]
      simp
    · refine holds_revert fun b hb => h.deep deep b ?_
      rwa [bytesOf_reply (small 0), out] at hb

theorem fallback_holds (hs : M.calldata.size < 2 ^ 255) (small : ∀ k, (e.b k).size < 2 ^ 256)
    (no : CallsNoProxyFunction M) (h : Usual Q M w log0) :
    fallback.holds K Q M log0 e ⟨w, #[], []⟩ := by
  refine holds_branch admin_iff (fun admin => ?_) (fun other => ?_)
  · refine holds_revert fun b hb => h.fallback admin no b ?_
    have data : bytesOf M e [.part (.lit 0x8c379a000000000000000000000000000000000000000000000000000000000) 0 4,
        .word (.lit 32), .word (.lit 50),
        .word (.lit 0x43616e6e6f742063616c6c2066616c6c6261636b2066756e6374696f6e206672),
        .word (.lit 0x6f6d207468652070726f78792061646d696e0000000000000000000000000000)] =
          ADMIN_CANNOT_FALL_BACK := by
      show bufferBytes (wordBytes (BitVec.ofNat 256 _)) 0 4 ++ (wordBytes (BitVec.ofNat 256 _) ++
        (wordBytes (BitVec.ofNat 256 _) ++ (wordBytes (BitVec.ofNat 256 _) ++
          (wordBytes (BitVec.ofNat 256 _) ++ ByteArray.empty)))) = _
      decide +kernel
    rwa [data] at hb
  · exact delegated_holds hs small (h.delegated ⟨other, .inl no⟩)

/-! ## Which call a selector makes -/

section
variable {call : AdminCall}

theorem requests_admin (sel : selectorOf M.calldata = 0xf851a440) (h : Requests M call) :
    call = .admin ∧ M.value = 0 := by
  obtain ⟨d, v⟩ := h
  cases call with
  | admin => exact ⟨rfl, v.resolve_right id⟩
  | implementation => have := (decodes_implementation.mp d).2; omega
  | upgradeTo i => have := (decodes_upgradeTo.mp d).2.1; omega
  | upgradeToAndCall i x => have := (decodes_upgradeToAndCall.mp d).2.1; omega

theorem requests_implementation (sel : selectorOf M.calldata = 0x5c60da1b) (h : Requests M call) :
    call = .implementation ∧ M.value = 0 := by
  obtain ⟨d, v⟩ := h
  cases call with
  | admin => have := (decodes_admin.mp d).2; omega
  | implementation => exact ⟨rfl, v.resolve_right id⟩
  | upgradeTo i => have := (decodes_upgradeTo.mp d).2.1; omega
  | upgradeToAndCall i x => have := (decodes_upgradeToAndCall.mp d).2.1; omega

theorem requests_upgradeTo (sel : selectorOf M.calldata = 0x3659cfe6) (h : Requests M call) :
    M.value = 0 ∧ 36 ≤ M.calldata.size ∧ (calldataWord M.calldata 0).toNat < 2 ^ 160 := by
  obtain ⟨d, v⟩ := h
  cases call with
  | admin => have := (decodes_admin.mp d).2; omega
  | implementation => have := (decodes_implementation.mp d).2; omega
  | upgradeTo i => have := decodes_upgradeTo.mp d; exact ⟨v.resolve_right id, this.1, this.2.2.1⟩
  | upgradeToAndCall i x => have := (decodes_upgradeToAndCall.mp d).2.1; omega

theorem requests_upgradeToAndCall (sel : selectorOf M.calldata = 0x4f1ef286) (h : Requests M call) :
    68 ≤ M.calldata.size ∧ (calldataWord M.calldata 0).toNat < 2 ^ 160 ∧ offsetOf M.calldata < 2 ^ 64 ∧
      lengthOf M.calldata < 2 ^ 64 ∧
      36 + offsetOf M.calldata + lengthOf M.calldata ≤ M.calldata.size := by
  obtain ⟨d, v⟩ := h
  cases call with
  | admin => have := (decodes_admin.mp d).2; omega
  | implementation => have := (decodes_implementation.mp d).2; omega
  | upgradeTo i => have := (decodes_upgradeTo.mp d).2.1; omega
  | upgradeToAndCall i x =>
    have := decodes_upgradeToAndCall.mp d
    exact ⟨this.1, this.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1, this.2.2.2.2.2.2.1⟩

end

theorem malformed_of {k : Nat} (h4 : 4 ≤ M.calldata.size) (sel : selectorOf M.calldata = k)
    (hk : k ∈ ADMIN_SELECTORS) (no : ∀ call, ¬Requests M call) : Malformed M :=
  ⟨⟨k, hk, hasSelector_iff.mpr ⟨h4, sel⟩⟩, fun ⟨call, h⟩ => no call h⟩

theorem noFunction_of (h : M.calldata.size < 4 ∨
    (selectorOf M.calldata ≠ 0xf851a440 ∧ selectorOf M.calldata ≠ 0x5c60da1b ∧
      selectorOf M.calldata ≠ 0x3659cfe6 ∧ selectorOf M.calldata ≠ 0x4f1ef286 ∧
      selectorOf M.calldata ≠ 0xd1f57894)) : CallsNoProxyFunction M := by
  refine ⟨fun hi => ?_, fun k hk hs => ?_⟩
  · have h1 := hi.size
    have h2 : selectorOf M.calldata = 0xd1f57894 := hi.same
    omega
  · have h1 := hs.size
    have h2 : selectorOf M.calldata = k := hs.same
    simp only [ADMIN_SELECTORS, List.mem_cons, List.not_mem_nil, or_false] at hk
    omega

/-! ## Upgrades -/

/-- A new implementation needs code: the hash of its code is not zero, and not that of the empty code. -/
theorem coded_holds {i : Nat} {a : Address} {yes : Tree}
    (hv : e.w i = codeHashWord (c.w.base.getAccount a))
    (y : HasCodeHash c.w.base a → yes.holds K Q M log0 e c)
    (n : ¬HasCodeHash c.w.base a → ∀ b out, RevertedWith b out → Q.stop c.done b) :
    (Tree.branch (.bin .eq (.lit 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470) (.var i))
      noCodeRevert (.branch (.var i) yes noCodeRevert)).holds K Q M log0 e c :=
  ⟨fun h1 => holds_revert fun b hb => n (fun hc => ((hasCodeHash_iff hv).mp hc).1 h1) b _ hb,
    fun h1 => ⟨fun h2 => y ((hasCodeHash_iff hv).mpr ⟨h1, h2⟩),
      fun h2 => holds_revert fun b hb => n (fun hc => h2 ((hasCodeHash_iff hv).mp hc).2) b _ hb⟩⟩

theorem mask_arg0 (clean : (calldataWord M.calldata 0).toNat < 2 ^ 160) :
    calldataWord M.calldata 0 &&& BitVec.ofNat 256 0xffffffffffffffffffffffffffffffffffffffff =
      calldataWord M.calldata 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [and_mask, Nat.mod_eq_of_lt clean]

theorem store_eq (clean : (calldataWord M.calldata 0).toNat < 2 ^ 160) :
    w.store (implSlot.eval M e) (arg0.eval M e) = upgrade w (addressOf M.calldata) true := by
  show w.store IMPLEMENTATION_SLOT (calldataWord M.calldata 0) = w.store IMPLEMENTATION_SLOT _
  rw [addressOf_toU256 clean]

theorem log_eq (clean : (calldataWord M.calldata 0).toNat < 2 ^ 160) :
    logOf M e [.lit 0xbc7cd75a20ee27fd9adebab32041f755214dbc6bffa90cc0225b39da2e5c2d3b,
      .bin .and arg0 (.lit 0xffffffffffffffffffffffffffffffffffffffff)] [] =
        upgraded M.currentTarget (addressOf M.calldata) := by
  show (⟨M.currentTarget, [EthLib.Base.U256.toBeBytes _, EthLib.Base.U256.toBeBytes
    (calldataWord M.calldata 0 &&& BitVec.ofNat 256 0xffffffffffffffffffffffffffffffffffffffff)], .empty⟩ : Log) = _
  rw [mask_arg0 clean]
  show _ = (⟨M.currentTarget, [_, EthLib.Base.U256.toBeBytes (addressOf M.calldata).toU256], .empty⟩ : Log)
  rw [addressOf_toU256 clean]
  rfl

/-- The write of an upgrade, its event, and then the rest. -/
theorem upgrade_holds {rest : Tree} {done : Prop} (clean : (calldataWord M.calldata 0).toNat < 2 ^ 160)
    (h : Upgrades Q M w log0 (addressOf M.calldata) done)
    (next : done → rest.holds K Q M log0 e
      ⟨upgrade w (addressOf M.calldata) true, #[upgraded M.currentTarget (addressOf M.calldata)], []⟩) :
    (Tree.read (.codehash arg0) 0
      (.branch (.bin .eq (.lit 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470) (.var 0))
        noCodeRevert
        (.branch (.var 0)
          (.sstore implSlot arg0
            (.log [.lit 0xbc7cd75a20ee27fd9adebab32041f755214dbc6bffa90cc0225b39da2e5c2d3b,
              .bin .and arg0 (.lit 0xffffffffffffffffffffffffffffffffffffffff)] [] rest))
          noCodeRevert))).holds K Q M log0 e ⟨w, #[], []⟩ := by
  intro read
  refine coded_holds (a := addressOf M.calldata) read (fun coded => ?_) h.noCode
  refine ⟨h.static coded, fun live => ⟨?_, ?_⟩⟩
  · intro s s' h1 h2
    exact h.wrote coded live s s' h1 (store_eq clean ▸ h2)
  · refine ⟨h.static coded, fun _ => ?_⟩
    have := next (h.rest coded live)
    rw [← store_eq (e := e) clean, ← log_eq (e := e) clean] at this
    exact this

theorem upgradeTo_holds (hs : M.calldata.size < 2 ^ 255) (small : ∀ k, (e.b k).size < 2 ^ 256)
    (h4 : 4 ≤ M.calldata.size) (sel : selectorOf M.calldata = 0x3659cfe6) (h : Usual Q M w log0) :
    upgradeToTree.holds K Q M log0 e ⟨w, #[], []⟩ := by
  have bad : ∀ {φ : Prop}, ¬φ → (∀ call, Requests M call → φ) → nothing.holds K Q M log0 e ⟨w, #[], []⟩ :=
    fun no all => holds_revert fun b hb =>
      h.malformed (malformed_of h4 sel (by decide) fun call hc => no (all call hc)) b _ hb
  refine holds_branch value_iff (fun v => bad v fun _ hc => (requests_upgradeTo sel hc).1) (fun v => ?_)
  refine holds_branch (args_iff (by decide) h4 hs)
    (fun short => bad (Nat.not_le.mpr short) fun _ hc => (requests_upgradeTo sel hc).2.1) (fun long => ?_)
  refine holds_branch address_iff (fun clean => ?_)
    (fun dirty => bad dirty fun _ hc => (requests_upgradeTo sel hc).2.2)
  have request : Requests M (.upgradeTo (addressOf M.calldata)) :=
    ⟨decodes_upgradeTo.mpr ⟨by omega, sel, clean, rfl⟩, .inl (Decidable.not_not.mp v)⟩
  refine holds_branch admin_iff (fun admin => ?_)
    (fun other => delegated_holds hs small (h.delegated ⟨other, .inr ⟨_, request⟩⟩))
  exact upgrade_holds clean (h.upgradeTo admin _ request) fun done => holds_stop done

theorem upgradeToAndCall_holds (hs : M.calldata.size < 2 ^ 255) (small : ∀ k, (e.b k).size < 2 ^ 256)
    (h4 : 4 ≤ M.calldata.size) (sel : selectorOf M.calldata = 0x4f1ef286) (h : Usual Q M w log0) :
    upgradeToAndCallTree.holds K Q M log0 e ⟨w, #[], []⟩ := by
  have bad : ∀ {φ : Prop}, ¬φ → (∀ call, Requests M call → φ) → nothing.holds K Q M log0 e ⟨w, #[], []⟩ :=
    fun no all => holds_revert fun b hb =>
      h.malformed (malformed_of h4 sel (by decide) fun call hc => no (all call hc)) b _ hb
  refine holds_branch (args_iff (by decide) h4 hs)
    (fun short => bad (Nat.not_le.mpr short) fun _ hc => (requests_upgradeToAndCall sel hc).1) (fun long => ?_)
  refine holds_branch address_iff (fun clean => ?_)
    (fun dirty => bad dirty fun _ hc => (requests_upgradeToAndCall sel hc).2.1)
  refine holds_branch offset_iff (fun far => bad far fun _ hc => (requests_upgradeToAndCall sel hc).2.2.1)
    (fun near => ?_)
  have near : offsetOf M.calldata < 2 ^ 64 := Decidable.not_not.mp near
  refine holds_branch (start_iff near hs) (fun start => ?_)
    (fun late => bad late fun _ hc => by have := (requests_upgradeToAndCall sel hc).2.2.2.2; omega)
  refine holds_branch (length_iff near) (fun long => bad long fun _ hc => (requests_upgradeToAndCall sel hc).2.2.2.1)
    (fun short => ?_)
  have short : lengthOf M.calldata < 2 ^ 64 := Decidable.not_not.mp short
  refine holds_branch (end_iff near short hs)
    (fun out => bad out fun _ hc => (requests_upgradeToAndCall sel hc).2.2.2.2) (fun fits => ?_)
  have fits := Decidable.not_not.mp fits
  have request : Requests M (.upgradeToAndCall (addressOf M.calldata) (bytesOfCall M.calldata)) :=
    ⟨decodes_upgradeToAndCall.mpr ⟨by omega, sel, clean, rfl, near, short, fits, rfl⟩, .inr trivial⟩
  refine holds_branch admin_iff (fun admin => ?_)
    (fun other => delegated_holds hs small (h.delegated ⟨other, .inr ⟨_, request⟩⟩))
  refine upgrade_holds clean (h.upgradeToAndCall admin _ _ request) fun ⟨deep, call⟩ => ?_
  have dest : toAddressMasked ((W.bin .and (.lit 0xffffffffffffffffffffffffffffffffffffffff) arg0).eval M e) =
      addressOf M.calldata := by
    show toAddressMasked (BitVec.ofNat 256 _ &&& calldataWord M.calldata 0) = _
    rw [BitVec.and_comm, mask_arg0 clean]
  have input : bytesOf M e [.src .calldata (.bin .add (.lit 36) arg1) len] = bytesOfCall M.calldata := by
    show bufferBytes M.calldata (BitVec.ofNat 256 36 + arg1.eval M e).toNat (len.eval M e).toNat ++
      ByteArray.empty = _
    have hv : (BitVec.ofNat 256 36 + arg1.eval M e).toNat = 36 + offsetOf M.calldata := by
      rw [BitVec.toNat_add, toNat_arg1, ofNat_toNat (by decide)]
      omega
    rw [ByteArray.append_empty, hv, eval_len near]
  refine ⟨fun oc sends is _ flag out => ?_, fun full flag out => ?_⟩
  · rw [dest, input] at sends
    obtain ⟨h1, h2, h3⟩ := call oc sends is
    have both : (Tree.branch (.var 2) (.stop []) nothing).holds K Q M log0 e
        ⟨.of oc.ended.state M.currentTarget, #[upgraded M.currentTarget (addressOf M.calldata)] ++
          (if oc.ended.error.isNone then oc.ended.substate.logs else #[]), [] ++ [oc]⟩ := by
      refine holds_branch (flag_iff flag) (fun ok => ?_) (fun bad => holds_revert fun b hb => h3 bad b hb)
      refine holds_stop fun b hb => h2 ok b ?_
      refine ⟨hb.stopped, hb.error, hb.output, hb.world, hb.logged.trans ?_⟩
      show log0 ++ (_ ++ (if oc.ended.error.isNone then _ else _)) = _
      rw [ok]
      rfl
    exact ⟨fun s _ => h1 s, fun _ => both, fun _ => both⟩
  · have fails : (Tree.branch (.var 2) (.stop []) nothing).holds K Q M log0 e
        ⟨upgrade w (addressOf M.calldata) true, #[upgraded M.currentTarget (addressOf M.calldata)], []⟩ := by
      refine holds_branch (φ := False) ?_ (fun h => h.elim) (fun _ => holds_revert fun b hb => deep full b hb)
      show e.w 2 ≠ 0 ↔ _
      rw [flag]
      simp
    exact ⟨fun _ => fails, fun _ => fails⟩

/-! ## `initialize`, and all cases together -/

theorem initialize_holds {loop : Tree} (init : CallsInitialize M) (h : Usual Q M w log0)
    (first : ¬HasImplementation w → (firstTree loop).holds K Q M log0 e ⟨w, #[], []⟩) :
    (initializeTree loop).holds K Q M log0 e ⟨w, #[], []⟩ := by
  have bad : ∀ {out : List Piece}, (Tree.revert out).holds K Q M log0 e ⟨w, #[], []⟩ :=
    holds_revert fun b hb => h.initializes init b _ hb
  refine ⟨fun _ => bad, fun _ => ⟨fun _ => ⟨fun _ => bad, fun _ => ⟨fun _ => ⟨fun _ => bad, fun _ =>
    ⟨fun _ => bad, fun _ => ⟨fun _ => bad, fun _ => ?_⟩⟩⟩, fun _ => bad⟩⟩, fun _ => bad⟩⟩
  intro read
  exact holds_branch (noImplementation_iff read) first (fun _ => bad)

/-- A goal that has what it needs in each case holds of all that the code of the proxy does. -/
theorem proxyTree_holds_of {loop : Tree} (hs : M.calldata.size < 2 ^ 255) (small : ∀ k, (e.b k).size < 2 ^ 256)
    (h : Usual Q M w log0) (first : CallsInitialize M → ¬HasImplementation w →
      (firstTree loop).holds K Q M log0 e ⟨w, #[], []⟩) :
    (proxyTree loop).holds K Q M log0 e ⟨w, #[], []⟩ := by
  refine holds_branch (short_iff hs)
    (fun short => fallback_holds hs small (noFunction_of (.inl short)) h) (fun long => ?_)
  have h4 : 4 ≤ M.calldata.size := Nat.le_of_not_lt long
  refine holds_branch (sel_gt_iff (by decide)) (fun low => ?_) (fun high => ?_)
  · refine holds_branch (sel_eq_iff (by decide)) (fun sel => upgradeTo_holds hs small h4 sel h) (fun n1 => ?_)
    refine holds_branch (sel_eq_iff (by decide)) (fun sel => upgradeToAndCall_holds hs small h4 sel h)
      (fun n2 => fallback_holds hs small (noFunction_of (.inr (by omega))) h)
  · refine holds_branch (sel_eq_iff (by decide)) (fun sel => ?_) (fun n1 => ?_)
    · refine holds_branch value_iff (fun v => holds_revert fun b hb =>
        h.malformed (malformed_of h4 sel (by decide) fun call hc => v (requests_implementation sel hc).2) b _ hb)
        (fun v => ?_)
      have request : Requests M .implementation :=
        ⟨decodes_implementation.mpr ⟨h4, sel⟩, .inl (Decidable.not_not.mp v)⟩
      refine holds_branch admin_iff (fun admin => ?_)
        (fun other => delegated_holds hs small (h.delegated ⟨other, .inr ⟨_, request⟩⟩))
      intro read
      have read : e.w 0 = w.storage IMPLEMENTATION_SLOT := read
      refine holds_stop fun b hb => h.implementation admin request b ?_
      have word : (W.bin .and (.var 0) (.lit 0xffffffffffffffffffffffffffffffffffffffff)).eval M e =
          w.implementation.toU256 := by
        apply BitVec.eq_of_toNat_eq
        show (e.w 0 &&& BitVec.ofNat 256 _).toNat = _
        rw [and_mask, read]
        exact (EthLib.Base.toNat_toU256_toAddressMasked _).symm
      rwa [bytesOf_word, word] at hb
    · refine holds_branch (sel_eq_iff (by decide))
        (fun sel => initialize_holds (hasSelector_iff.mpr ⟨h4, sel⟩) h (first (hasSelector_iff.mpr ⟨h4, sel⟩)))
        (fun n2 => ?_)
      refine holds_branch (sel_eq_iff (by decide)) (fun sel => ?_)
        (fun n3 => fallback_holds hs small (noFunction_of (.inr (by omega))) h)
      refine holds_branch value_iff (fun v => holds_revert fun b hb =>
        h.malformed (malformed_of h4 sel (by decide) fun call hc => v (requests_admin sel hc).2) b _ hb)
        (fun v => ?_)
      have request : Requests M .admin := ⟨decodes_admin.mpr ⟨h4, sel⟩, .inl (Decidable.not_not.mp v)⟩
      refine holds_branch admin_iff (fun admin => ?_)
        (fun other => delegated_holds hs small (h.delegated ⟨other, .inr ⟨_, request⟩⟩))
      refine holds_stop fun b hb => h.admin admin request b ?_
      have word : (W.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e).eval M e = PROXY_ADMIN.toU256 := by
        show BitVec.ofNat 256 _ = _
        decide
      rwa [bytesOf_word, word] at hb

theorem proxyTree_holds {loop : Tree} (hs : M.calldata.size < 2 ^ 255) (small : ∀ k, (e.b k).size < 2 ^ 256)
    (h : Cases Q M w log0) : (proxyTree loop).holds K Q M log0 e ⟨w, #[], []⟩ :=
  proxyTree_holds_of hs small h.toUsual fun init no => absurd (h.hasImplementation init) no

/-- A goal that asks for less, except perhaps of a write in a static call. -/
theorem Cases.mono {Q' : Goal} (h : Cases Q M w log0)
    (stop : ∀ calls b, b.error = none ∨ b.error = some .revert → Q.stop calls b → Q'.stop calls b)
    (sent : ∀ calls s, Q.sent calls s → Q'.sent calls s) (wrote : ∀ s s', Q.wrote [] s s' → Q'.wrote [] s s')
    (static : M.isStatic = true → M.caller = PROXY_ADMIN → ∀ i,
      Requests M (.upgradeTo i) ∨ (∃ d, Requests M (.upgradeToAndCall i d)) → Q'.static) : Cases Q' M w log0 where
  malformed bad b out hb := stop _ _ (.inr hb.error) (h.malformed bad b out hb)
  hasImplementation := h.hasImplementation
  initializes init b out hb := stop _ _ (.inr hb.error) (h.initializes init b out hb)
  fallback admin free b hb := stop _ _ (.inr hb.error) (h.fallback admin free b hb)
  delegated d := ⟨fun deep b hb => stop _ _ (.inr hb.error) ((h.delegated d).deep deep b hb), fun oc sends is =>
    have := (h.delegated d).sent oc sends is
    ⟨fun s => sent _ s (this.1 s), fun ok b hb => stop _ _ (.inl hb.error) (this.2.1 ok b hb),
      fun bad b hb => stop _ _ (.inr hb.error) (this.2.2 bad b hb)⟩⟩
  admin admin r b hb := stop _ _ (.inl hb.error) (h.admin admin r b hb)
  implementation admin r b hb := stop _ _ (.inl hb.error) (h.implementation admin r b hb)
  upgradeTo admin i r :=
    have u := h.upgradeTo admin i r
    ⟨fun no b out hb => stop _ _ (.inr hb.error) (u.noCode no b out hb), fun _ hs => static hs admin i (.inl r),
      fun has live s s' h1 h2 => (u.wrote has live s s' h1 h2).imp (wrote _ _) (sent _ _),
      fun has live b hb => stop _ _ (.inl hb.error) (u.rest has live b hb)⟩
  upgradeToAndCall admin i data r :=
    have u := h.upgradeToAndCall admin i data r
    ⟨fun no b out hb => stop _ _ (.inr hb.error) (u.noCode no b out hb),
      fun _ hs => static hs admin i (.inr ⟨data, r⟩),
      fun has live s s' h1 h2 => (u.wrote has live s s' h1 h2).imp (wrote _ _) (sent _ _),
      fun has live => ⟨fun deep b hb => stop _ _ (.inr hb.error) ((u.rest has live).1 deep b hb),
        fun oc sends is =>
          have := (u.rest has live).2 oc sends is
          ⟨fun s => sent _ s (this.1 s), fun ok b hb => stop _ _ (.inl hb.error) (this.2.1 ok b hb),
            fun bad b hb => stop _ _ (.inr hb.error) (this.2.2 bad b hb)⟩⟩⟩

end AaveV3EthereumVerify.Proofs.Proxy
