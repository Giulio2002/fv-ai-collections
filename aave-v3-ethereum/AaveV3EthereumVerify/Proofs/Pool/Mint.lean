import AaveV3EthereumVerify.Proofs.Pool.FlashSimple
import AaveV3EthereumVerify.Proofs.Pool.Elements
import AaveV3EthereumVerify.Proofs.Pool.Points

/-!
# F-17: `mintToTreasury` (`AaveV3EthereumVerify.Proofs.Pool.Mint`)

The code copies the array of its caller word by word from the calldata into the input of the library. The first part says
what the code finds in the calldata where `ArrayAt` holds. The invariant of the loop says which words are already copied.
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Base (U256 Address toAddressMasked byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.AavePoolEthImpl
open AaveV3EthereumVerify.Proofs.Sym
open AaveV3EthereumVerify.Code.AavePoolEthImpl

variable {K : SFrame → Cfg → Prop} {static : Prop} {M : Msg} {state : TransactionState} {substate : Substate}
  {whole : Script} {e : Env} {c : Cfg} {F : Facts} {label : ByteArray} {w : World}

/-! ## Arrays in the calldata -/

variable {values : List U256} {at_ : U256} {a : W}

/-- The length of the array that the head `a` points to. -/
theorem array_length (B : ArrayAt M.calldata 4 at_ values) (ha : a.eval M e = at_) :
    (W.cdload (plus 4 a)).eval M e = natWord values.length := by
  have near := B.near
  show loadWord M.calldata ((plus 4 a).eval M e).toNat 32 = _
  rw [toNat_plus (congrArg BitVec.toNat ha) (by omega)]
  exact BitVec.eq_of_toNat_eq (B.count.trans (toNat_natWord B.short).symm)

/-- The checks that the decoder makes of such an array. -/
theorem array_near (B : ArrayAt M.calldata 4 at_ values) (ha : a.eval M e = at_) :
    (W.bin .gt a (.lit 0xffffffffffffffff)).eval M e = 0 := by
  have near := B.near
  refine ite_eq_right ?_
  show ¬(BitVec.ofNat 256 0xffffffffffffffff).toNat < (a.eval M e).toNat
  rw [ha, ofNat_toNat (by decide)]
  omega

theorem array_start (B : ArrayAt M.calldata 4 at_ values) (ha : a.eval M e = at_) (small : M.calldata.size < 2 ^ 255) :
    (W.bin .slt (plus 0x23 a) size).eval M e ≠ 0 := by
  have near := B.near
  have fits := B.fits
  have h1 : ((plus 0x23 a).eval M e).toNat = 0x23 + at_.toNat := toNat_plus (congrArg BitVec.toNat ha) (by omega)
  refine (W.true_iff _).mp ?_
  show EthLib.Base.U256.toSigned _ < EthLib.Base.U256.toSigned (size.eval M e)
  rw [toSigned_of_lt (by omega), toSigned_of_lt (by rw [eval_size small]; exact small), h1, eval_size small]
  omega

theorem array_short (B : ArrayAt M.calldata 4 at_ values) (ha : a.eval M e = at_) :
    (W.bin .gt (.cdload (plus 4 a)) (.lit 0xffffffffffffffff)).eval M e = 0 := by
  have short := B.short
  refine ite_eq_right ?_
  show ¬(BitVec.ofNat 256 0xffffffffffffffff).toNat < ((W.cdload (plus 4 a)).eval M e).toNat
  rw [array_length B ha, toNat_natWord short, ofNat_toNat (by decide)]
  omega

/-- The bytes of the elements. -/
theorem array_bytes (B : ArrayAt M.calldata 4 at_ values) (ha : a.eval M e = at_) :
    ((W.bin .shl (.lit 5) (.cdload (plus 4 a))).eval M e).toNat = 32 * values.length := by
  have short := B.short
  show ((W.cdload (plus 4 a)).eval M e <<< (BitVec.ofNat 256 5).toNat).toNat = _
  rw [array_length B ha, BitVec.toNat_shiftLeft, toNat_natWord short, ofNat_toNat (by decide), Nat.shiftLeft_eq]
  omega

theorem array_inside (B : ArrayAt M.calldata 4 at_ values) (ha : a.eval M e = at_) (small : M.calldata.size < 2 ^ 255) :
    (W.bin .gt (plus 0x24 (.bin .add a (.bin .shl (.lit 5) (.cdload (plus 4 a))))) size).eval M e = 0 := by
  have near := B.near
  have short := B.short
  have fits := B.fits
  have sum : ((W.bin .add a (.bin .shl (.lit 5) (.cdload (plus 4 a)))).eval M e).toNat =
      at_.toNat + 32 * values.length := by
    show (a.eval M e + (W.bin .shl (.lit 5) (.cdload (plus 4 a))).eval M e).toNat = _
    rw [BitVec.toNat_add, array_bytes B ha, ha]
    exact Nat.mod_eq_of_lt (by omega)
  refine ite_eq_right ?_
  show ¬(size.eval M e).toNat < ((plus 0x24 (.bin .add a (.bin .shl (.lit 5) (.cdload (plus 4 a))))).eval M e).toNat
  rw [toNat_plus sum (by omega), eval_size small]
  omega

/-! ## Words, one after the other -/

theorem joined_append : ∀ as bs : List U256, joined (as ++ bs) = joined as ++ joined bs
  | [], _ => ByteArray.empty_append.symm
  | a :: as, bs => by
    show wordBytes a ++ joined (as ++ bs) = (wordBytes a ++ joined as) ++ _
    rw [joined_append as bs, ByteArray.append_assoc]

theorem size_joined : ∀ vs : List U256, (joined vs).size = 32 * vs.length
  | [] => rfl
  | v :: vs => by
    show (wordBytes v ++ joined vs).size = 32 * (vs.length + 1)
    rw [ByteArray.size_append, size_wordBytes, size_joined vs]
    omega

/-- One more word is copied. -/
theorem joined_next {k : Nat} (h : k < values.length) :
    joined (values.take (k + 1)) = joined (values.take k) ++ (wordBytes values[k] ++ .empty) := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, joined_append]
  rfl

/-- The input of a library that gets one word and an array of words. -/
theorem encode_list (n : Nat) (slot : U256) (values : List U256) :
    encodeCall n [.word slot, .list (words values)] =
      selectorBytes n ++ (joined [slot, natWord 0x40, natWord values.length] ++ joined values) := by
  have whole : Abi.heads (32 * (words values).length) (words values) ++ Abi.tails (words values) = joined values :=
    encodeArgs_words values
  show selectorBytes n ++ (wordBytes slot ++ (wordBytes (natWord 0x40) ++ ByteArray.empty) ++
    (wordBytes (natWord (words values).length) ++ (Abi.heads _ (words values) ++ Abi.tails (words values)) ++
      ByteArray.empty)) = _
  rw [whole, show (words values).length = values.length from List.length_map ..]
  simp only [joined, ByteArray.append_assoc, ByteArray.append_empty]

/-! ## F-17 -/

/-- From the start to the loop. -/
def mintStart : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  refuse (.bin .gt (cd 4) (.lit 0xffffffffffffffff)) <|
  need (.bin .slt (plus 0x23 (cd 4)) size) <|
  refuse (.bin .gt (.cdload (plus 4 (cd 4))) (.lit 0xffffffffffffffff)) <|
  refuse (.bin .gt (plus 0x24 (.bin .add (cd 4) (.bin .shl (.lit 5) (.cdload (plus 4 (cd 4)))))) size) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .cut { pc := 0, out := [[]], stack := [.lit 0, .lit 0xe4, plus 0x24 (cd 4), .lit 0, .lit 0x84, .cdload (plus 4 (cd 4)),
      plus 0x24 (cd 4), .lit 0x34, .lit 0x1de1, .lit 0x48c2ca8c, .lit 0xd70593841c57cbaa04957cc3eace95708e48853b,
      .cdload (plus 4 (cd 4)), plus 0x24 (cd 4), .lit 0x40c, .bin .shr (.lit 0xe0) (cd 0)] }

/-- The elements that are already copied. -/
abbrev copied : Piece := .src (.ret 2) (.lit 0) (plus (2 ^ 256 - 0xe4) (.var 1))

/-- From the loop to its next turn, or to the library and the end. -/
def mintTurn : Tree :=
  .branch (.bin .lt (.var 0) (.var 5)) (
    need (fits (.cdload (.var 2)) B160) <|
    .cut { pc := 0, out := [[copied, .word (low B160 (.cdload (.var 2)))]], stack := [plus 1 (.var 0),
        plus 0x20 (.var 1), plus 0x20 (.var 2), .lit 0, .lit 0x84, .var 5, .var 6, .lit 0x34, .lit 0x1de1,
        .lit 0x48c2ca8c, .lit 0xd70593841c57cbaa04957cc3eace95708e48853b, .var 11, .var 12, .lit 0x40c, .var 14] }) <|
  .read (.codesize (.lit 0xd70593841c57cbaa04957cc3eace95708e48853b)) 16 <|
  need (.var 16) <|
  .call .delegatecall (.lit 0xd70593841c57cbaa04957cc3eace95708e48853b)
    [head 0x48c2ca8c, .word (.lit 0x34), .word (.lit 0x40), .word (.var 5), copied] 18 3 <|
  .branch (.var 18) (.tstore G (.lit 0) <| .stop []) <|
  passOn 3

theorem mint_dests : Point.dests anySize mintPoints = true := by decide +kernel

theorem mint_start : (explore anySize (fun s => mintPoints.any fun h => Nat.beq h.pc s.pc) STEPS
    { facts := known 0x9cd19996 }).bind (Point.arrive anySize.L mintPoints none) = mintStart :=
  Tree.eq_of_same (by decide +kernel)

theorem mint_turn : ∀ h ∈ mintPoints, Point.tree anySize mintPoints STEPS h = mintTurn := by
  intro h hh
  rw [List.mem_singleton.mp hh]
  exact Tree.eq_of_same (by decide +kernel)

/-- The address of the word number `k` of an array, as the code counts it. -/
theorem word_address {base n : Nat} {x : U256} (hx : x = BitVec.ofNat 256 n) (h : base + n < 2 ^ 256) :
    (BitVec.ofNat 256 base + x).toNat = base + n := by
  rw [hx, BitVec.toNat_add, ofNat_toNat (by omega), ofNat_toNat (by omega)]
  exact Nat.mod_eq_of_lt h

/-- What holds at the loop: the first `k` elements are copied, and the library call is still to come. -/
def Minting (M : Msg) (state : TransactionState) (substate : Substate) (w : World) (at_ : U256) (values : List U256)
    (l : List U256) (blocks : List ByteArray) (c : Cfg) : Prop :=
  ∃ k, k ≤ values.length ∧ l[0]? = some (BitVec.ofNat 256 k) ∧ l[1]? = some (BitVec.ofNat 256 (0xe4 + 32 * k)) ∧
    l[2]? = some (BitVec.ofNat 256 (4 + at_.toNat + 32 + 32 * k)) ∧ l[5]? = some (natWord values.length) ∧
    blocks = [joined (values.take k)] ∧ c.w = w.enter ∧ c.logs = #[] ∧
    Left M state substate (guarded w fun w => library w POOL_LOGIC 0x48c2ca8c [.word RESERVES, .list (words values)]
      (closing #[])) c.done (library w.enter POOL_LOGIC 0x48c2ca8c [.word RESERVES, .list (words values)] (closing #[]))

variable {log0 : Array Log}

theorem minting_start (A : Args M.calldata 0x9cd19996 [at_]) (B : ArrayAt M.calldata 4 at_ values) (small : Small M e)
    (flag : (w.transient GUARD_SLOT).toNat ≤ 1) {bound : Nat} :
    mintStart.holds (fun s c => ∀ g ≤ bound, Minting M state substate w at_ values (s.stack.map (W.eval M e))
      (s.out.map (bytesOf M e)) c) (doing True M state substate (guarded w fun w =>
        library w POOL_LOGIC 0x48c2ca8c [.word RESERVES, .list (words values)] (closing #[]))) M substate.logs e
      ⟨w, #[], []⟩ := by
  have a0 : (cd 4).eval M e = at_ := args_word A 0 rfl
  have near := B.near
  refine (Does.no (args_long A small rfl) <| .no (array_near B a0) <| .yes (array_start B a0 small.calldata) <|
    .no (array_short B a0) <| .no (array_inside B a0 small.calldata) <| does_guarded (fun _ => trivial) flag ?_) .all
  intro left g _
  refine ⟨0, Nat.zero_le _, rfl, rfl, ?_, congrArg some (array_length B a0), rfl, rfl, rfl, left⟩
  refine congrArg some ?_
  show BitVec.ofNat 256 0x24 + (cd 4).eval M e = _
  rw [a0]
  exact first_word near

theorem minting_turn (B : ArrayAt M.calldata 4 at_ values) (small : Small M e)
    (addresses : ∀ v ∈ values, v.toNat < 2 ^ 160) {bound : Nat} {l : List U256}
    (hl : ∀ i < 15, l[i]? = some (e.w i)) (inv : Minting M state substate w at_ values l [e.b 2] c) :
    mintTurn.holds (fun s c => ∀ g < bound, Minting M state substate w at_ values (s.stack.map (W.eval M e))
      (s.out.map (bytesOf M e)) c) (doing True M state substate (guarded w fun w =>
        library w POOL_LOGIC 0x48c2ca8c [.word RESERVES, .list (words values)] (closing #[]))) M substate.logs e c := by
  obtain ⟨k, hk, h0, h1, h2, h5, hb, world, logs, left⟩ := inv
  have near := B.near
  have short := B.short
  have fit := B.fits
  have big := small.calldata
  have w0 : e.w 0 = BitVec.ofNat 256 k := Option.some.inj ((hl 0 (by decide)).symm.trans h0)
  have w1 : e.w 1 = BitVec.ofNat 256 (0xe4 + 32 * k) := Option.some.inj ((hl 1 (by decide)).symm.trans h1)
  have w2 : e.w 2 = BitVec.ofNat 256 (4 + at_.toNat + 32 + 32 * k) :=
    Option.some.inj ((hl 2 (by decide)).symm.trans h2)
  have w5 : e.w 5 = natWord values.length := Option.some.inj ((hl 5 (by decide)).symm.trans h5)
  have block : e.b 2 = joined (values.take k) := (List.cons.inj hb).1
  have size : (joined (values.take k)).size = 32 * k := by rw [size_joined, List.length_take_of_le hk]
  have done : copied.bytes M e = joined (values.take k) := by
    show bufferBytes (e.b 2) 0 ((plus (2 ^ 256 - 0xe4) (.var 1)).eval M e).toNat = _
    have : ((plus (2 ^ 256 - 0xe4) (.var 1)).eval M e).toNat = 32 * k := by
      show (BitVec.ofNat 256 (2 ^ 256 - 0xe4) + e.w 1).toNat = _
      rw [w1, BitVec.toNat_add, ofNat_toNat (by decide), ofNat_toNat (by omega)]
      omega
    rw [this, block, ← size]
    exact bufferBytes_whole _
  have turn : (W.bin .lt (.var 0) (.var 5)).True M e ↔ k < values.length := by
    show (e.w 0).toNat < (e.w 5).toNat ↔ _
    rw [w0, w5, ofNat_toNat (by omega), toNat_natWord short]
  refine ⟨fun lt => ?_, fun last => ?_⟩
  · have lt := turn.mp lt
    have load : (W.cdload (.var 2)).eval M e = values[k] := by
      show loadWord M.calldata (e.w 2).toNat 32 = _
      rw [w2, ofNat_toNat (by omega)]
      exact B.each k lt
    have address := addresses _ (List.getElem_mem lt)
    refine ⟨fun _ => ?_, fun no => absurd ((W.true_iff _).mpr (fits_iff.mpr (load ▸ address))) no⟩
    intro g _
    refine ⟨k + 1, lt, ?_, ?_, ?_, congrArg some w5, ?_, world, logs, left⟩
    · exact congrArg some ((congrArg (BitVec.ofNat 256 1 + ·) w0).trans (next_number (by omega)))
    · exact congrArg some ((congrArg (BitVec.ofNat 256 0x20 + ·) w1).trans (next_word (by omega)))
    · exact congrArg some ((congrArg (BitVec.ofNat 256 0x20 + ·) w2).trans (next_word (by omega)))
    · show [copied.bytes M e ++ (wordBytes (BitVec.ofNat 256 B160 &&& (W.cdload (.var 2)).eval M e) ++ .empty)] = _
      rw [done, load, BitVec.and_comm, joined_next lt]
      refine congrArg (fun x => [joined (values.take k) ++ (wordBytes x ++ .empty)]) ?_
      have := (W.true_iff _).mpr (fits_iff.mpr (load ▸ address : ((W.cdload (.var 2)).eval M e).toNat < 2 ^ 160))
      have same : (W.cdload (.var 2)).eval M e = (W.cdload (.var 2)).eval M e &&& BitVec.ofNat 256 B160 := this
      rw [load] at same
      exact same.symm
  · have all : k = values.length := Nat.le_antisymm hk (Nat.le_of_not_lt fun h => last (turn.mpr h))
    subst all
    rw [List.take_length] at done
    refine does_library (c := c) small (by decide) ?_ (fun r calls ok reply => ?_) (world.symm ▸ left)
    · rw [encode_list]
      show (head 0x48c2ca8c).bytes M e ++ (wordBytes (BitVec.ofNat 256 0x34) ++ (wordBytes (BitVec.ofNat 256 0x40) ++
        (wordBytes (e.w 5) ++ (copied.bytes M e ++ .empty)))) = _
      rw [Sym.bytes_head (by decide), w5, done]
      simp only [joined, ByteArray.append_assoc, ByteArray.append_empty]
      rfl
    · refine .tstore (fun _ => trivial) ?_
      rw [guard_slot]
      exact .finish rfl (by rw [logs]) rfl

/-- The code does what the script says, whatever the gas. -/
theorem mint_follows {request : Request} {entry : TransactionState} {entrySubstate : Substate} {ended : Frame}
    (call : CallOf CODE M) (entered : Entered Spec.F M state substate entry entrySubstate) (hn : request.call.requirement = 17)
    (wf : WellFormed request M (.of entry M.currentTarget)) (completed : Completed M state substate ended) :
    ∃ calls, Runs M state substate entry calls ended ∧
      Follows M state substate ended (poolScript request M (.of entry M.currentTarget)) calls := by
  obtain ⟨request, label⟩ := request
  obtain ⟨rfl, rfl⟩ := entry_eq entered wf.value
  cases request with
  | mintToTreasury assets =>
    obtain ⟨at_, A, B⟩ := wf.decodes
    have has := has_of_args A
    have addresses : ∀ v ∈ assets.map Address.toU256, v.toNat < 2 ^ 160 := fun v hv => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hv
      exact toNat_address x
    have good : ∀ calls last, Path (processRunner EthLib.Base.Fork.fusaka M.gas) (firstFrame M entry entrySubstate)
        calls last → Good anySize M (doing True M entry entrySubstate
          (poolScript ⟨.mintToTreasury assets, label⟩ M (.of entry M.currentTarget))) calls last := by
      intro calls last path
      refine Point.good (n := STEPS) (m := STEPS) (stops := fun s => mintPoints.any fun h => Nat.beq h.pc s.pc)
        (fits_of call) (holds_of call) (by decide) (by decide +kernel) mint_dests (I := fun _ l blocks _ c =>
          Minting M entry entrySubstate (.of entry M.currentTarget) at_ (assets.map Address.toU256) l blocks c)
        (Point.gives_of_plain (by decide))
        (fun i h hi e c g hold _ _ inv => ?_) (fun e _ => known_hold (by decide) call wf.value has) doing_start
        (fun e hold => ?_) path (by real_calls)
      · have point := List.mem_singleton.mp (List.mem_of_getElem? hi)
        rw [mint_turn h (List.mem_of_getElem? hi)]
        subst point
        exact minting_turn B (small_of call hold (by decide) (by decide)) addresses (fun i hi => by
          show ((List.range 15).map e.w)[i]? = _
          rw [List.getElem?_map, List.getElem?_range hi]
          rfl) inv
      · rw [mint_start]
        exact minting_start A B (small_of call hold (by decide) (by decide)) (flag_of wf has)
    obtain ⟨calls, stopped, runs, sent, ends, why⟩ := outcome_of_good call entered completed good
    exact ⟨calls, runs, follows_of_good sent ends why⟩
  | view v => cases v <;> cases hn
  | _ => cases hn

theorem f17_mint_to_treasury : AavePoolEthImpl.f17_mint_to_treasury :=
  fun _ _ _ _ _ _ _ call entered ⟨hn, wf⟩ completed =>
    let ⟨calls, runs, follows⟩ := mint_follows call entered hn wf completed
    ⟨calls, runs, .inl follows⟩

end AaveV3EthereumVerify.Proofs.Pool
