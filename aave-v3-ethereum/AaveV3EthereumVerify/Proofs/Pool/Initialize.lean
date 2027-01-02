import AaveV3EthereumVerify.Proofs.Pool.Direct

/-!
# I-3: `initialize` works once (`AaveV3EthereumVerify.Proofs.Pool.Initialize`)
-/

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

variable {M : Msg} {e : Env} {c : Cfg} {Q : Goal} {K : SFrame → Cfg → Prop} {log0 : Array Log} {w : World}

/-! ## Steps of trees -/

/-- The goal allows a revert here. -/
abbrev Refusable (Q : Goal) (c : Cfg) : Prop := ∀ b : Frame, b.running = false → b.error = some .revert → Q.stop c.done b

theorem holds_refuse {cond : W} {next : Tree} (stop : Refusable Q c)
    (h : ¬cond.True M e → next.holds K Q M log0 e c) : (refuse cond next).holds K Q M log0 e c :=
  ⟨fun _ b h1 h2 _ => stop b h1 h2, h⟩

theorem holds_need {cond : W} {next : Tree} (stop : Refusable Q c)
    (h : cond.True M e → next.holds K Q M log0 e c) : (need cond next).holds K Q M log0 e c :=
  ⟨h, fun _ b h1 h2 _ => stop b h1 h2⟩

/-- EXTCODESIZE gives 0 exactly for an account without code. -/
theorem codesize_iff {state : TransactionState} {a : Address} : codeSizeWord state a ≠ 0 ↔ HasCode state a := by
  unfold codeSizeWord HasCode
  split <;> simp_all

theorem eval_this : toAddressMasked (this.eval M e) = M.currentTarget := EthLib.Base.toAddressMasked_toU256 _

/-- The lowest byte of a word. -/
theorem field_low (x : U256) : field x 0 1 = BitVec.ofNat 256 0xff &&& x := by
  unfold field byteMask
  rw [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.and_comm]

/-! ## `initialize` again -/

theorem initialize_mem : initializeFn ∈ FUNCTIONS := List.mem_of_getElem? (i := 18) rfl

/-- On an account with code, at revision 12 or higher and outside an initialisation, all paths revert. -/
theorem locked_holds {static : Prop} (code : HasCode c.w.base M.currentTarget) (revision : REVISION ≤ c.w.revision)
    (no : ¬c.w.Initializing) : initializeTree.holds K (refusing static) M log0 e c := by
  have stop : Refusable (refusing static) c := fun _ _ h => h
  refine holds_refuse stop fun _ => holds_need stop fun _ h0 => ⟨fun yes => absurd ?_ no, fun _ h1 =>
    ⟨fun _ h2 => ⟨fun lt => ?_, fun _ _ _ h _ => h⟩, fun none => absurd ?_ none⟩⟩
  · have yes : BitVec.ofNat 256 0xff &&& e.w 0 ≠ 0 := yes
    show field (c.w.storage 1) 0 1 ≠ 0
    rw [field_low, show c.w.storage 1 = e.w 0 from h0.symm]
    exact yes
  · have lt : (e.w 2).toNat < 12 := lt
    rw [show e.w 2 = c.w.storage 0 from h2] at lt
    exact absurd revision (Nat.not_le.mpr lt)
  · show e.w 1 ≠ 0
    rw [show e.w 1 = codeSizeWord c.w.base (toAddressMasked (this.eval M e)) from h1, eval_this]
    exact codesize_iff.mpr code

theorem i3_initialize_locked : AavePoolEthImpl.i3_initialize_locked :=
  rejects_of fun M _ entry _ entrySubstate _ _ call _ ⟨function, code, revision, no⟩ path => ⟨anySize, by
    by_cases free : M.value = 0
    · exact good_of_fn initialize_mem call free function (fun _ _ => rfl) (fun _ _ _ => False)
        (fun _ _ => locked_holds code revision no) (fun i x hx => by simp [initializeFn] at hx) path
    · exact good_of_noFunction call (.inl free) (fun _ _ => rfl) (fun _ _ h => h) path⟩

theorem i3_initialize_reverts : AavePoolEthImpl.i3_initialize_reverts :=
  reverts_of_fn fun M w call ⟨function, code, revision, no⟩ _ => ⟨initializeFn, initialize_mem, function,
    quick_are initialize_mem rfl, fun e log0 state _ hw => by
      subst hw
      exact locked_holds code revision no⟩

/-! ## The flag `initializing` -/

/-- Whoever succeeds leaves this in the byte of `initializing`. -/
def leaving (M : Msg) (byte : U256) : Goal where
  stop _ b := b.error = none → (World.of b.state M.currentTarget).initializingByte = byte
  sent _ _ := True
  wrote _ _ _ := True

theorem byte_of_is {s : TransactionState} (h : w.Is M.currentTarget s) :
    (World.of s M.currentTarget).initializingByte = w.initializingByte :=
  congrArg (fun x => field x 0 1) (h.storage 1)

/-- The two writes of an initialisation, and the end that clears the flag: the byte ends as 0. -/
theorem cleared (x : U256) : field (BitVec.ofNat 256 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00 &&& x) 0 1 = 0 := by
  rw [field_low, ← BitVec.and_assoc, show BitVec.ofNat 256 0xff &&&
    BitVec.ofNat 256 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00 = 0 by decide]
  exact BitVec.zero_and

/-- The writes of an initialisation: the flag is set, the revision becomes 12, and the flag is cleared. -/
def initialising (i j : Nat) : Tree :=
  .read (.sload (.lit 1)) i <|
  .sstore (.lit 1) (.bin .or (.lit 1) (.bin .and (.lit
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00) (.var i))) <|
  .sstore (.lit 0) (.lit 0xc) <|
  .branch (.bin .eq (low B160 (cd 4)) (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e)) (
    .read (.sload (.lit 1)) j <|
    .sstore (.lit 1) (.bin .and (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00) (.var j)) <|
    .stop []) <|
  error 0x3b175b87

theorem initialising_holds {byte : U256} (zero : byte = 0) (i j : Nat) :
    (initialising i j).holds K (leaving M byte) M log0 e c := by
  subst zero
  refine fun _ => ⟨fun _ => trivial, fun _ => ⟨fun _ _ _ _ => ⟨trivial, trivial⟩, fun _ => trivial, fun _ =>
    ⟨fun _ _ _ _ => ⟨trivial, trivial⟩, fun _ => fun _ => ⟨fun _ => trivial, fun _ => ⟨fun _ _ _ _ => ⟨trivial, trivial⟩,
      fun b _ _ _ is _ _ => ?_⟩⟩, fun _ _ _ h _ h' => ?_⟩⟩⟩
  · rw [byte_of_is is]
    exact cleared _
  · rw [h] at h'
    cases h'

/-- Whoever calls `initialize` and succeeds leaves the byte as it was. -/
theorem initialize_leaves : initializeTree.holds K (leaving M c.w.initializingByte) M log0 e c := by
  have stop : Refusable (leaving M c.w.initializingByte) c := fun _ _ h h' => by rw [h] at h'; cases h'
  have fails : ∀ out : List Piece, (Tree.revert out).holds K (leaving M c.w.initializingByte) M log0 e c :=
    fun _ b h1 h2 _ => stop b h1 h2
  have same : (Tree.stop []).holds K (leaving M c.w.initializingByte) M log0 e c :=
    fun _ _ _ _ is _ _ => byte_of_is is
  have zero : ∀ {i : Nat}, e.w i = c.w.storage 1 → ¬(low 0xff (.var i)).True M e → c.w.initializingByte = 0 :=
    fun {i} read no => by
      have no : ¬BitVec.ofNat 256 0xff &&& e.w i ≠ 0 := no
      show field (c.w.storage 1) 0 1 = 0
      rw [field_low, ← read]
      exact Classical.not_not.mp no
  exact holds_refuse stop fun _ => holds_need stop fun _ h0 =>
    ⟨fun _ h1 => ⟨fun _ => ⟨fun _ => same, fun _ => fails _⟩, fun no => initialising_holds (zero h1 no) 2 3⟩,
      fun _ _ => ⟨fun _ _ => ⟨fun _ h3 => ⟨fun _ => ⟨fun _ => same, fun _ => fails _⟩,
          fun no => initialising_holds (zero h3 no) 4 5⟩, fun _ => fails _⟩,
        fun _ h2 => ⟨fun _ => ⟨fun _ => same, fun _ => fails _⟩, fun no => initialising_holds (zero h2 no) 3 4⟩⟩⟩

theorem i3_initializing_ends_as_it_began : AavePoolEthImpl.i3_initializing_ends_as_it_began := by
  intro M state substate ended call function completed before after _
  have reads : ended.state.ReadsAs state → after.initializingByte = before.initializingByte := fun h =>
    byte_of_is ((World.of_is state M.currentTarget).of_readsAs h)
  have early : ∀ {Q : Goal} {calls : List OutCall} {stopped : Frame}, Early anySize M Q calls stopped →
      Ends state stopped ended → ended.state.ReadsAs state := fun early ends => (StoppedEarly.of_early early ends).undone
  obtain ⟨entry, entrySubstate, entered⟩ : ∃ entry entrySubstate, Entered F M state substate entry entrySubstate := by
    obtain ⟨entry, _, sub, _, entered, _⟩ := runs_of_completed call.noPrecompile completed
    exact ⟨entry, sub, entered⟩
  by_cases free : M.value = 0
  · obtain ⟨rfl, rfl⟩ := entry_eq entered free
    obtain ⟨_, _, _, _, ends, why⟩ := outcome_of_good
      (Q := leaving M (World.of entry M.currentTarget).initializingByte) call entered completed fun _ _ path =>
        good_of_fn initialize_mem call free function (fun _ _ => trivial) (fun _ _ _ => False)
          (fun _ _ => initialize_leaves) (fun i x hx => by simp [initializeFn] at hx) path
    rcases why with h | stop
    · exact reads (early h ends)
    · rcases ends with ⟨h, rfl⟩ | ⟨_, _, _, _, h⟩
      · exact stop h
      · exact reads h
  · obtain ⟨_, _, _, _, ends, why⟩ := outcome_of_good (Q := refusing True) call entered completed fun _ _ path =>
      good_of_noFunction call (.inl free) (fun _ _ => rfl) (fun _ _ h => h) path
    rcases why with h | stop
    · exact reads (early h ends)
    · exact reads (reverted_of_ends stop ends).undone

end AaveV3EthereumVerify.Proofs.Pool
