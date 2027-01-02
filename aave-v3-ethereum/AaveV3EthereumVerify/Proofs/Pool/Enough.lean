import AaveV3EthereumVerify.Proofs.Sym.Budget
import AaveV3EthereumVerify.Proofs.Pool.Mint

/-!
# Functions with loops get to their end (`AaveV3EthereumVerify.Proofs.Pool.Enough`)

`mintToTreasury` copies an array before it calls its library. With calldata of at most `2 ^ 16` bytes the array has less than
`2 ^ 11` elements, and each turn of the loop costs at most 200 gas. So 14,500,000 gas is enough, even if the library uses all the
gas that it gets.
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Base (U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.AavePoolEthImpl
open AaveV3EthereumVerify.Proofs.Sym
open AaveV3EthereumVerify.Code.AavePoolEthImpl

variable {M : Msg} {e : Env}

/-- The limits for loops: calldata and replies of at most 64 KiB, and little gas between two heads of loops. What memory
holds may be unknown. -/
def paced (A B : Nat) : Par := { pr := prog, L := ⟨2 ^ 16, 2 ^ 138, some (2 ^ 16)⟩, A, B, loose := true }

theorem paced_fits (call : CallOf CODE M) {A B : Nat} : (paced A B).Fits M :=
  ⟨by rw [call.code]; exact prog_is, call.gas⟩

theorem paced_holds {A B : Nat} (small : M.calldata.size ≤ 2 ^ 16) : (paced A B).Holds M :=
  ⟨small, by show 2 ^ 138 < P; decide, by show 2 ^ 16 < P; decide⟩

/-- The calls of a run whose replies have at most 64 KiB. -/
theorem paced_calls {entry : TransactionState} {entrySubstate : Substate} {calls : List OutCall} {last : Frame} {A B : Nat}
    (path : Path (processRunner F M.gas) (firstFrame M entry entrySubstate) calls last)
    (replies : ∀ oc ∈ calls, oc.ended.output.size ≤ 2 ^ 16) : ∀ oc ∈ calls, RealCall (paced A B).L oc :=
  calls_real_of path (fun oc hoc => Nat.le_trans (replies oc hoc) (by show 2 ^ 16 ≤ 2 ^ 138; decide))
    fun oc hoc n hn => by
      cases hn
      exact replies oc hoc

/-- A run with enough gas ends with STOP, RETURN or REVERT, when the executor finds so from the start and from the heads of
the loops. It may use the facts of `ks` about the words that the code reads, if they hold in each world with `J`. The code
writes only to the slots `keys` before it reads them. -/
theorem ends_well_knowing {quiet : List OutCall → Prop} {hs : List Paced} {A B total top : Nat} {writes late : Bool}
    {F0 : Facts} {keys : List W} {J : World → Prop} {ks : List Known} {entry : TransactionState} {entrySubstate : Substate}
    (call : CallOf CODE M) (small : M.calldata.size ≤ 2 ^ 16) (enough : 14500000 ≤ M.gas)
    (live : writes = true → M.isStatic = false) (most : ∀ calls, quiet calls → uses calls.dropLast ≤ 2 ^ 22)
    (every : late = true → ∀ calls, quiet calls → uses calls ≤ 2 ^ 22)
    (replies : ∀ calls, quiet calls → ∀ oc ∈ calls, oc.ended.output.size ≤ 2 ^ 16)
    (gas : total + A + (bif late then B else 64 * B + 64) + 2 ^ 22 ≤ 14500000) (room : memoryGasCost top < A + B)
    (made : Paced.made (paced A B) hs = true)
    (first : Paced.learnTest (paced A B) hs STEPS total top writes late keys ks { facts := F0 } = true)
    (turns : ∀ i < hs.length, Paced.turnTest (paced A B) hs STEPS top writes late i = true)
    (facts : ∀ e, (paced A B).L.Hold M e → F0.Hold M e)
    (stored : ∀ e w, J w → ∀ key ∈ keys, ∀ v, J (w.store (key.eval M e) v)) (kept : ∀ w k v, J w → J (w.tstore k v))
    (known : ∀ k ∈ ks, ∀ e w i, J w → e.w i = k.read.value M e w → (k.facts i).Hold M e) (hJ : J (.of entry M.currentTarget))
    {calls : List OutCall} {last : Frame}
    (path : Path (processRunner F M.gas) (firstFrame M entry entrySubstate) calls last) (halted : last.running = false)
    (hq : quiet calls) : last.error = none ∨ last.error = some .revert :=
  Paced.ends_of_test (m := STEPS) (n := STEPS) (total := total) (top := top)
    ⟨paced_fits call, Nat.le_refl _, made, live, turns, room, most, every, Nat.le_trans gas enough⟩ (paced_holds small) stored kept known
    hJ facts first path (paced_calls path (replies calls hq)) halted hq

/-- The same, when nothing is known of the storage. -/
theorem ends_well {quiet : List OutCall → Prop} {hs : List Paced} {A B total top : Nat} {writes late : Bool} {F0 : Facts}
    {entry : TransactionState} {entrySubstate : Substate} (call : CallOf CODE M) (small : M.calldata.size ≤ 2 ^ 16)
    (enough : 14500000 ≤ M.gas) (live : writes = true → M.isStatic = false)
    (most : ∀ calls, quiet calls → uses calls.dropLast ≤ 2 ^ 22)
    (every : late = true → ∀ calls, quiet calls → uses calls ≤ 2 ^ 22)
    (replies : ∀ calls, quiet calls → ∀ oc ∈ calls, oc.ended.output.size ≤ 2 ^ 16)
    (gas : total + A + (bif late then B else 64 * B + 64) + 2 ^ 22 ≤ 14500000) (room : memoryGasCost top < A + B)
    (made : Paced.made (paced A B) hs = true) (first : Paced.startTest (paced A B) hs STEPS total top writes late F0 = true)
    (turns : ∀ i < hs.length, Paced.turnTest (paced A B) hs STEPS top writes late i = true)
    (facts : ∀ e, (paced A B).L.Hold M e → F0.Hold M e) {calls : List OutCall} {last : Frame}
    (path : Path (processRunner F M.gas) (firstFrame M entry entrySubstate) calls last) (halted : last.running = false)
    (hq : quiet calls) : last.error = none ∨ last.error = some .revert :=
  ends_well_knowing (keys := []) (J := fun _ => True) (ks := []) call small enough live most every replies gas room made first
    turns facts (fun _ _ _ _ h => nomatch h) (fun _ _ _ _ => trivial) (fun _ h => nomatch h) trivial path halted hq

/-- In calldata of at most 64 KiB, an array has at most `2 ^ 11` words. -/
theorem array_few {values : List U256} {at_ : U256} {a : W} (B : ArrayAt M.calldata 4 at_ values) (ha : a.eval M e = at_)
    (small : M.calldata.size ≤ 2 ^ 16) : ((W.cdload (plus 4 a)).eval M e).toNat ≤ 2048 := by
  have short := B.short
  have fits := B.fits
  rw [array_length B ha, toNat_natWord short]
  omega

/-! ## `mintToTreasury(address[])` -/

/-- The loop that copies the array. Variable 1 is the address of the next element in the input of the library. -/
def mintLoop : Paced where
  point := {
    pc := 0x5149
    stack := [.var 0, .var 1, .var 2, .lit 0, .lit 0x84, .var 5, .var 6, .lit 0x34, .lit 0x1de1, .lit 0x48c2ca8c,
      .lit 0xd70593841c57cbaa04957cc3eace95708e48853b, .var 11, .var 12, .lit 0x40c, .var 14]
    facts := [notBelow 0xe4 (.var 1)]
    cells := [(.lit 0x40, .word (.lit 0x80))] }
  counter := .var 0
  limit := .var 5
  most := 2048
  each := 200
  rest := 0
  ramps := [(.var 1, 0xe4, 0x20)]

/-- What the executor may use of the message. -/
def mintFacts : Facts := notAbove 2048 (.cdload (plus 4 (cd 4))) :: known 0x9cd19996

theorem mint_made : Paced.made (paced (2 ^ 20) (2 ^ 16)) [mintLoop] = true := by decide +kernel

theorem mint_first : Paced.startTest (paced (2 ^ 20) (2 ^ 16)) [mintLoop] STEPS 500000 70000 true false mintFacts = true := by
  decide +kernel

theorem mint_turns : Paced.turnTest (paced (2 ^ 20) (2 ^ 16)) [mintLoop] STEPS 70000 true false 0 = true := by
  decide +kernel

theorem mint_enough : EnoughFor Modest 17 := by
  refine lively_of_lasts
    (fun _ _ _ _ _ _ _ call entered ⟨hn, wf, _⟩ completed => mint_follows call entered hn wf completed) ?_
  rintro ⟨request, label⟩ M state entry substate entrySubstate call enough small entered ⟨hn, wf, affordable⟩ calls last path
    halted modest
  cases request with
  | mintToTreasury assets =>
    obtain ⟨at_, A, B⟩ := wf.decodes
    have live : M.isStatic = false := affordable
    refine ends_well (late := false) (total := 500000) (top := 70000) call small enough (fun _ => live) (fun _ h => h.gas)
      (fun h => nomatch h) (fun _ h => h.replies) (by decide) (by decide) mint_made mint_first (fun i hi => ?_) (fun e _ => ?_)
      path halted modest
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      exact mint_turns
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact Sym.gt_false (by decide) (array_few B (args_word A 0 rfl) small)
      · exact known_hold (by decide) call wf.value (has_of_args A) f hf
  | view v => cases v <;> cases hn
  | _ => cases hn

theorem f17_mint_to_treasury_complete : AavePoolEthImpl.f17_mint_to_treasury_complete := mint_enough.finishes

end AaveV3EthereumVerify.Proofs.Pool
