import AaveV3EthereumVerify.Proofs.Proxy.Safety

/-!
# Who may change the implementation (`AaveV3EthereumVerify.Proofs.Proxy.Upgrade`)

The locked obligation `i1_upgrade_authority` of `Spec/AavePoolEth.lean`. It speaks about every step of every run,
also of an `initialize` that stores a first implementation and then copies its argument in a loop. The loop rule
of `Proofs/Sym/Loop.lean` shows that nothing is written from there on.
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

variable {M : Msg} {s s' : TransactionState} {w : World} {log0 : Array Log} {a i : Address}

/-! ## The same state, seen as another world -/

/-- A write to the world `w` is the same write to the state that `w` describes. -/
theorem is_store_of {k v : U256} (h : w.Is a s) (h' : (w.store k v).Is a s') : ((World.of s a).store k v).Is a s' where
  storage slot := by
    refine (h'.storage slot).trans ?_
    show (if slot = k then v else w.storage slot) = if slot = k then v else storageOf s a slot
    rw [h.storage slot]
  transient slot := (h'.transient slot).trans (h.transient slot).symm
  otherStorage o key ho := (h'.otherStorage o key ho).trans (h.otherStorage o key ho).symm
  otherTransient o key ho := (h'.otherTransient o key ho).trans (h.otherTransient o key ho).symm
  accounts o := (h'.accounts o).trans (h.accounts o).symm
  codes x := (h'.codes x).trans (h.codes x).symm

theorem hasImplementation_of (h : w.Is a s) (has : HasImplementation (.of s a)) : HasImplementation w := by
  unfold HasImplementation at has ⊢
  rwa [← h.storage]

theorem hasCodeHash_of (h : w.Is a s) (has : HasCodeHash w.base i) : HasCodeHash s i := by
  have : s.getAccount i = w.base.getAccount i := by
    unfold TransactionState.getAccount
    rw [h.accounts i]
  unfold HasCodeHash at has ⊢
  rwa [this]

/-! ## The goal -/

/-- Every write is an upgrade that the admin asked for, unless there is no implementation. -/
def authorised (M : Msg) : Goal where
  stop _ _ := True
  sent _ _ := True
  wrote _ s s' := HasImplementation (.of s M.currentTarget) → ∃ w', AuthorisedUpgrade M (.of s M.currentTarget) w' ∧
    w'.Is M.currentTarget s'

theorem free_authorised : (authorised M).Free := ⟨fun _ _ => trivial, fun _ _ => trivial, trivial⟩

theorem wrote_authorised (admin : M.caller = PROXY_ADMIN)
    (asked : Requests M (.upgradeTo i) ∨ ∃ data, Requests M (.upgradeToAndCall i data))
    (coded : HasCodeHash w.base i) (h1 : w.Is M.currentTarget s) (h2 : (upgrade w i true).Is M.currentTarget s') :
    (authorised M).wrote [] s s' := fun _ =>
  ⟨upgrade (.of s M.currentTarget) i true, ⟨admin, i, .inr (hasCodeHash_of h1 coded), asked, true, rfl⟩,
    is_store_of h1 h2⟩

theorem usual_authorised : Usual (authorised M) M w log0 where
  malformed _ _ _ _ := trivial
  initializes _ _ _ _ := trivial
  fallback _ _ _ _ := trivial
  delegated _ := ⟨fun _ _ _ => trivial, fun _ _ _ => ⟨fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial⟩⟩
  admin _ _ _ _ := trivial
  implementation _ _ _ _ := trivial
  upgradeTo admin _ r := ⟨fun _ _ _ _ => trivial, fun _ _ => trivial,
    fun coded _ _ _ h1 h2 => ⟨wrote_authorised admin (.inl r) coded h1 h2, trivial⟩, fun _ _ _ _ => trivial⟩
  upgradeToAndCall admin _ _ r := ⟨fun _ _ _ _ => trivial, fun _ _ => trivial,
    fun coded _ _ _ h1 h2 => ⟨wrote_authorised admin (.inr ⟨_, r⟩) coded h1 h2, trivial⟩,
    fun _ _ => ⟨fun _ _ _ => trivial, fun _ _ _ => ⟨fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial⟩⟩⟩

/-- The first implementation is stored where there was none. -/
theorem first_holds {K : SFrame → Cfg → Prop} {e : Env} (no : ¬HasImplementation w) :
    (firstTree (.stop [])).holds K (authorised M) M log0 e ⟨w, #[], []⟩ :=
  fun _ => ⟨fun _ _ _ _ _ => trivial, fun _ => ⟨fun _ => ⟨fun _ => trivial, fun _ =>
    ⟨fun _ _ h1 _ => ⟨fun has => absurd (hasImplementation_of h1 has) no, trivial⟩,
      fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩⟩, fun _ _ _ _ _ => trivial⟩⟩

/-! ## I-1 -/

theorem i1_upgrade_authority : AavePoolEth.i1_upgrade_authority := by
  intro M state substate calls evm after call visits has running next
  obtain ⟨entry, entrySubstate, entered, path⟩ := visits
  have closed : Place.closed openSize [copyLoop] STEPS = true := by
    unfold STEPS
    exact closed_loop
  have tree : ((explore openSize (fun s => Nat.beq s.pc 0x8f6) STEPS {}).bind (Place.reached [copyLoop])).Meets openSize
      M (authorised M) entry entrySubstate.logs := by
    unfold STEPS
    rw [explore_open]
    intro e hold
    exact proxyTree_holds_of call.calldata (fun k => Nat.lt_of_le_of_lt (hold.reply k) (by decide)) usual_authorised
      fun _ no => first_holds no
  have good := writes_of_path (p := openSize) ⟨by rw [call.code]; exact prog_is, call.gas⟩
    ⟨Nat.le_sub_one_of_lt call.calldata, by decide, by decide⟩ (by decide) (by decide +kernel) free_authorised closed tree path
    (calls_real (p := openSize) (by decide) call.gas path)
  exact (good.wrote running after next).imp_right fun wrote => wrote has

end AaveV3EthereumVerify.Proofs.Proxy
