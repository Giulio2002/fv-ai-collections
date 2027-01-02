import AaveV3EthereumVerify.Proofs.Proxy.Upgrade

/-!
# Where the proxy delegates to (`AaveV3EthereumVerify.Proofs.Proxy.Target`)

Each message of the proxy is a DELEGATECALL to the address that is in the implementation slot at that moment. This
also holds of an `initialize` that stores a first implementation, copies its argument in a loop, and then delegates.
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

variable {M : Msg} {w : World} {log0 : Array Log} {i : Address} {entry : TransactionState} {entrySubstate : Substate}
  {calls : List OutCall} {last : Frame} {runChild : MessageRunner F Nat M.gas} {oc : OutCall}

/-! ## The loop -/

/-- The stack at the first turn of the loop. The word in place 6 is the new implementation. -/
def firstStack : List W :=
  [.lit 0, len, .lit 0, .bin .add (.lit 128) (.bin .and (.bin .add (.lit 63) (.bin .and
      (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0) (.bin .add (.lit 31) len)))
      (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)), .lit 128, .lit 0x3a5,
    .bin .and (.lit 0xffffffffffffffffffffffffffffffffffffffff) arg0, .lit 0, .lit 128, arg0, .lit 0x62, sel]

/-- After the loop: the proxy delegates to the word in place 6. -/
def afterLoop : Tree :=
  .call .delegatecall (.var 6) [.src (.ret 2) (.lit 0) (.bin .sub (.bin .add (.var 1) (.var 3)) (.var 13))] 15 3
    (.branch (.bin .eq (.rsize 3) (.lit 0)) (.branch (.var 15) (.stop []) nothing) (.branch (.var 15) (.stop []) nothing))

/-- One turn of the loop. -/
def turn : Tree :=
  .branch (.bin .lt (.var 0) (.var 1))
    (.goto 0 [.bin .add (.lit 32) (.var 0), .var 1, .lit 0, .var 3, .var 4, .lit 0x3a5, .var 6, .lit 0, .var 8, .var 9,
      .lit 0x62, .var 11])
    (.branch (.bin .gt (.var 0) (.var 1)) afterLoop afterLoop)

set_option maxRecDepth 100000 in
theorem explore_arrive : (explore openSize (fun s => Nat.beq s.pc 0x8f6) 3000 {}).bind (Place.arrive [copyLoop] none) =
    proxyTree (.goto 0 firstStack) := Tree.eq_of_same (by decide +kernel)

set_option maxRecDepth 100000 in
theorem explore_turn : Place.tree openSize [copyLoop] 3000 copyLoop = turn := Tree.eq_of_same (by decide +kernel)

theorem dests_loop : Place.dests openSize [copyLoop] = true := by decide +kernel

/-! ## The goal -/

/-- The call goes to the address in the implementation slot of its caller. -/
def ToStored (M : Msg) (oc : OutCall) : Prop :=
  ∃ input, oc.Sends M .delegatecall (World.of oc.caller.state M.currentTarget).implementation input

def delegating (M : Msg) : Goal where
  stop _ _ := True
  sent calls _ := ∀ oc ∈ calls, ToStored M oc
  wrote _ _ _ := True

theorem toStored_of {input : ByteArray} {a : Address} (sends : oc.Sends M .delegatecall a input)
    (is : w.Is M.currentTarget oc.caller.state) (same : w.implementation = a) : ToStored M oc := by
  refine ⟨input, ?_⟩
  have : (World.of oc.caller.state M.currentTarget).implementation = a := by
    rw [← same]
    exact congrArg toAddressMasked (is.storage _)
  rwa [this]

theorem sent_one (h : ToStored M oc) : ∀ c ∈ [oc], ToStored M c := fun c hc => by
  rw [List.mem_singleton.mp hc]
  exact h

theorem implementation_upgrade : (upgrade w i true).implementation = i := by
  show toAddressMasked (if IMPLEMENTATION_SLOT = IMPLEMENTATION_SLOT then i.toU256 else w.storage IMPLEMENTATION_SLOT) = i
  rw [ite_eq_left rfl]
  exact EthLib.Base.toAddressMasked_toU256 _

theorem usual_delegating : Usual (delegating M) M w log0 where
  malformed _ _ _ _ := trivial
  initializes _ _ _ _ := trivial
  fallback _ _ _ _ := trivial
  delegated _ := ⟨fun _ _ _ => trivial, fun _ sends is =>
    ⟨fun _ => sent_one (toStored_of sends is rfl), fun _ _ _ => trivial, fun _ _ _ => trivial⟩⟩
  admin _ _ _ _ := trivial
  implementation _ _ _ _ := trivial
  upgradeTo _ _ _ := ⟨fun _ _ _ _ => trivial, fun _ _ => trivial,
    fun _ _ _ _ _ _ => ⟨trivial, fun _ h => nomatch h⟩, fun _ _ _ _ => trivial⟩
  upgradeToAndCall _ _ _ _ := ⟨fun _ _ _ _ => trivial, fun _ _ => trivial,
    fun _ _ _ _ _ _ => ⟨trivial, fun _ h => nomatch h⟩,
    fun _ _ => ⟨fun _ _ _ => trivial, fun _ sends is =>
      ⟨fun _ => sent_one (toStored_of sends is implementation_upgrade), fun _ _ _ => trivial, fun _ _ _ => trivial⟩⟩⟩

/-! ## The loop keeps the address -/

/-- At the loop nothing was sent, and the word in place 6 is the address that was stored. -/
def AtLoop (l : List U256) (c : Cfg) : Prop := c.done = [] ∧ ∃ v, l[6]? = some v ∧ toAddressMasked v = c.w.implementation

theorem low_address (x : U256) :
    toAddressMasked (BitVec.ofNat 256 0xffffffffffffffffffffffffffffffffffffffff &&& x) = toAddressMasked x := by
  refine EthLib.Base.Address.toU256_injective (BitVec.eq_of_toNat_eq ?_)
  rw [EthLib.Base.toNat_toU256_toAddressMasked, EthLib.Base.toNat_toU256_toAddressMasked, BitVec.and_comm, and_mask,
    Nat.mod_mod]

theorem first_delegating {e : Env} :
    (firstTree (.goto 0 firstStack)).holds (fun s c => AtLoop (s.stack.map (W.eval M e)) c) (delegating M) M log0 e
      ⟨w, #[], []⟩ :=
  fun _ => ⟨fun _ _ _ _ _ => trivial, fun _ => ⟨fun _ => ⟨fun _ => trivial, fun _ =>
    ⟨fun _ _ _ _ => ⟨trivial, fun _ h => nomatch h⟩, fun _ => ⟨rfl, _, rfl, by
      show toAddressMasked (BitVec.ofNat 256 _ &&& calldataWord M.calldata 0) =
        toAddressMasked (if IMPLEMENTATION_SLOT = IMPLEMENTATION_SLOT then calldataWord M.calldata 0 else
          w.storage IMPLEMENTATION_SLOT)
      rw [ite_eq_left rfl, low_address]⟩, fun _ _ _ _ _ _ _ => trivial⟩⟩, fun _ _ _ _ _ => trivial⟩⟩

theorem turn_delegating {e : Env} {c : Cfg} (inv : AtLoop (copyLoop.vars e) c) :
    turn.holds (fun s c => AtLoop (s.stack.map (W.eval M e)) c) (delegating M) M log0 e c := by
  obtain ⟨none, v, hv, same⟩ := inv
  have hv : e.w 6 = v := Option.some.inj hv
  have out : afterLoop.holds (fun s c => AtLoop (s.stack.map (W.eval M e)) c) (delegating M) M log0 e c := by
    have ends : ∀ c', (Tree.branch (.bin .eq (.rsize 3) (.lit 0)) (.branch (.var 15) (.stop []) nothing)
        (.branch (.var 15) (.stop []) nothing)).holds (fun s c => AtLoop (s.stack.map (W.eval M e)) c) (delegating M) M
          log0 e c' := fun _ =>
      ⟨fun _ => ⟨fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩,
        fun _ => ⟨fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩⟩
    refine ⟨fun oc sends is _ _ _ => ⟨fun _ _ => ?_, ends _⟩, fun _ _ _ => ends _⟩
    rw [none]
    have sends : oc.Sends M .delegatecall (toAddressMasked (e.w 6)) _ := sends
    exact sent_one (toStored_of sends is (by rw [hv, same]))
  exact ⟨fun _ => ⟨none, v, by rw [← hv]; rfl, same⟩, fun _ => ⟨fun _ => out, fun _ => out⟩⟩

/-- Each message of the proxy is a DELEGATECALL to the address in the implementation slot at that moment. -/
theorem sent_to_stored (call : CallOf CODE M) (path : Path runChild (firstFrame M entry entrySubstate) calls last)
    (real : ∀ oc ∈ calls, RealCall openSize.L oc) : ∀ oc ∈ calls, ToStored M oc := by
  refine (good_of_places (p := openSize) (Q := delegating M) (F0 := []) (hs := [copyLoop]) (n := STEPS) (m := STEPS)
    (stops := fun s => Nat.beq s.pc 0x8f6) (I := fun _ l c => AtLoop l c) ⟨by rw [call.code]; exact prog_is, call.gas⟩
    ⟨Nat.le_sub_one_of_lt call.calldata, by decide, by decide⟩ (by decide) (by decide +kernel) dests_loop
    (fun i h hi e c _ _ inv => ?_) (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun e hold => ?_) path real).sent
  · match i, hi with
    | 0, hi =>
      cases hi
      have tree : Place.tree openSize [copyLoop] STEPS copyLoop = turn := by
        unfold STEPS
        exact explore_turn
      rw [tree]
      exact turn_delegating inv
  · have tree : (explore openSize (fun s => Nat.beq s.pc 0x8f6) STEPS {}).bind (Place.arrive [copyLoop] none) =
        proxyTree (.goto 0 firstStack) := by
      unfold STEPS
      exact explore_arrive
    show ((explore openSize (fun s => Nat.beq s.pc 0x8f6) STEPS {}).bind (Place.arrive [copyLoop] none)).holds _ _ _ _ _ _
    rw [tree]
    exact proxyTree_holds_of call.calldata (fun k => Nat.lt_of_le_of_lt (hold.reply k) (by decide)) usual_delegating
      fun _ _ => first_delegating

end AaveV3EthereumVerify.Proofs.Proxy
