import AaveV3EthereumVerify.Proofs.Pool.Calls
import AaveV3EthereumVerify.Proofs.Pool.Points

/-!
# I-5: nobody acts for somebody else (`AaveV3EthereumVerify.Proofs.Pool.Consent`)

The libraries take the caller of the Pool, and the user whose position they change, from their input. The tests here
look at these words of every input that the code sends.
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

variable {M : Msg} {e : Env} {k : Know} {c : Cfg} {S : Setting} {log0 : Array Log}

/-! ## Words at given places of an input -/

/-- Every place of the list that belongs to the selector of the input passes the test. A `multicall` is left out. -/
def atPlaces (places : List (Nat × Nat)) (test : Know → (Nat → Option W) → Nat → Bool) (k : Know) (_ : CallKind) (_ : W)
    (input : List Piece) : Bool :=
  hasSelector k MULTICALL || match input with
    | .part (.lit n) 0 4 :: ps => Nat.beq (n / 2 ^ 224 * 2 ^ 224) n && (Nat.blt (n / 2 ^ 224) (2 ^ 32) &&
        places.all fun place => !Nat.beq place.1 (n / 2 ^ 224) || test k (wordAt ps) place.2)
    | _ => false

/-- What the words of an input are. -/
theorem atPlaces_sound {places : List (Nat × Nat)} {test : Know → (Nat → Option W) → Nat → Bool} {kind : CallKind}
    {dest : W} {input : List Piece} {dst : Address} {oc : OutCall} (known : Knows S M k e c)
    (single : ¬HasSelector M.calldata MULTICALL) (h : atPlaces places test k kind dest input = true)
    (sends : oc.Sends M kind dst (bytesOf M e input)) :
    ∀ place ∈ places, HasSelector oc.message.calldata place.1 → ∃ at_, test k at_ place.2 = true ∧
      ∀ i v, at_ i = some v → calldataWord oc.message.calldata i = v.eval M e := by
  intro place mem has
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact absurd (hasSelector_sound known h) single
  · split at h
    · rename_i n ps _
      obtain ⟨whole, h⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨small, h⟩ := Bool.and_eq_true_iff.mp h
      have h := List.all_eq_true.mp h place mem
      have same : bytesOf M e (.part (.lit n) 0 4 :: ps) = selectorBytes (n / 2 ^ 224) ++ bytesOf M e ps := by
        show Piece.bytes M e _ ++ bytesOf M e ps = _
        rw [← bytes_head (M := M) (e := e) (Nat.le_of_ble_eq_true small), Nat.eq_of_beq_eq_true whole]
      rw [sends.calldata] at has ⊢
      have sel : n / 2 ^ 224 = place.1 := by
        rw [← has.same, same]
        exact (calldataSelector_append (Nat.le_of_ble_eq_true small) _).symm
      rw [sel, Nat.beq_refl] at h
      exact ⟨wordAt ps, h, fun i v hv => calldataWord_of hv⟩
    · cases h

/-! ## The caller -/

/-- The word is the caller. -/
def theCaller (k : Know) (at_ : Nat → Option W) (i : Nat) : Bool :=
  match at_ i with
  | some v => v.like k.facts caller
  | none => false

/-- The library is told of the caller. -/
def NamesCaller (M : Msg) (oc : OutCall) : Prop :=
  ∀ place ∈ CALLER_WORDS, HasSelector oc.message.calldata place.1 →
    calldataWord oc.message.calldata place.2 = M.caller.toU256

theorem namesCaller_of {kind : CallKind} {dest : W} {input : List Piece} {dst : Address} {oc : OutCall}
    (known : Knows S M k e c) (single : ¬HasSelector M.calldata MULTICALL)
    (h : atPlaces CALLER_WORDS theCaller k kind dest input = true)
    (sends : oc.Sends M kind dst (bytesOf M e input)) : NamesCaller M oc := by
  intro place mem has
  obtain ⟨at_, test, value⟩ := atPlaces_sound known single h sends place mem has
  unfold theCaller at test
  split at test
  · rename_i v hv
    rw [value _ _ hv, W.like_sound known.facts test]
    rfl
  · cases test

/-! ## The user -/

/-- The path has read the byte that makes the caller a manager of `u`, and it is not 0. -/
def managed (k : Know) (u : W) : Bool :=
  (k.facts.find (fits u B160) == some true) &&
    k.reads.any fun r => r.1.like k.facts (.hash2 caller (.hash2 u (.lit 0x3c))) &&
      (k.facts.find (low 0xff (.var r.2)) == some true)

/-- The words are a user and its configuration slot, and the user is the caller or has made it a manager. -/
def theUser (k : Know) (at_ : Nat → Option W) (i : Nat) : Bool :=
  match at_ i, at_ (i + 1) with
  | some s, some v =>
    (v.like k.facts caller && s.like k.facts (.hash2 caller (.lit 0x35))) ||
      (match v.tidy k.facts with
        | .cdload (.lit n) => s.like k.facts (.hash2 (cd n) (.lit 0x35)) && managed k (cd n)
        | _ => false)
  | _, _ => false

/-- The user whose position changes is the caller, or has made the caller a manager. -/
def NamesUser (M : Msg) (oc : OutCall) : Prop :=
  ∀ place ∈ USER_WORDS, HasSelector oc.message.calldata place.1 →
    ∃ user, calldataWord oc.message.calldata place.2 = userConfigSlot user ∧
      calldataWord oc.message.calldata (place.2 + 1) = user.toU256 ∧
      (user = M.caller ∨ (World.of oc.caller.state M.currentTarget).Manages user M.caller)

theorem slot_of_user {u : W} {x : Address} (h : u.eval M e = x.toU256) :
    (W.hash2 u (.lit 0x35)).eval M e = userConfigSlot x := by
  show keccak (wordBytes (u.eval M e) ++ _) = _
  rw [h]
  rfl

theorem managed_sound (known : Knows S M k e c) {u : W} (h : managed k u = true) :
    u.eval M e = (toAddressMasked (u.eval M e)).toU256 ∧
      c.w.managerByte (toAddressMasked (u.eval M e)) M.caller ≠ 0 := by
  obtain ⟨clean, h⟩ := Bool.and_eq_true_iff.mp h
  have clean := fits_iff.mp ((Facts.find_sound known.facts (beq_iff_eq.mp clean)).mpr rfl)
  have user : u.eval M e = (toAddressMasked (u.eval M e)).toU256 := by
    refine BitVec.eq_of_toNat_eq ?_
    rw [EthLib.Base.toNat_toU256_toAddressMasked, Nat.mod_eq_of_lt clean]
  refine ⟨user, ?_⟩
  obtain ⟨r, mem, h⟩ := List.any_eq_true.mp h
  obtain ⟨slot, set⟩ := Bool.and_eq_true_iff.mp h
  have at_ : r.1.eval M e = managerSlot (toAddressMasked (u.eval M e)) M.caller := by
    rw [W.like_sound known.facts slot]
    show keccak (wordBytes M.caller.toU256 ++ wordBytes (keccak (wordBytes (u.eval M e) ++ wordBytes (BitVec.ofNat 256 0x3c)))) = _
    rw [user, EthLib.Base.toAddressMasked_toU256]
    rfl
  have read := known.reads r mem
  rw [at_] at read
  have set := (Facts.find_sound known.facts (beq_iff_eq.mp set)).mpr rfl
  intro zero
  refine set ?_
  show BitVec.ofNat 256 0xff &&& e.w r.2 = 0
  rw [read, BitVec.and_comm]
  refine Eq.trans ?_ zero
  unfold World.managerByte field byteMask
  rw [show 8 * 0 = 0 from rfl, BitVec.ushiftRight_zero]

theorem namesUser_of {kind : CallKind} {dest : W} {input : List Piece} {dst : Address} {oc : OutCall}
    (known : Knows S M k e c) (single : ¬HasSelector M.calldata MULTICALL)
    (h : atPlaces USER_WORDS theUser k kind dest input = true)
    (sends : oc.Sends M kind dst (bytesOf M e input)) (world : c.w.Is M.currentTarget oc.caller.state) :
    NamesUser M oc := by
  intro place mem has
  obtain ⟨at_, test, value⟩ := atPlaces_sound known single h sends place mem has
  have storage : (World.of oc.caller.state M.currentTarget).storage = c.w.storage := funext world.storage
  unfold theUser at test
  split at test
  · rename_i s v hs hv
    rcases Bool.or_eq_true_iff.mp test with test | test
    · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp test
      refine ⟨M.caller, ?_, ?_, .inl rfl⟩
      · rw [value _ _ hs, W.like_sound known.facts h2]
        exact slot_of_user rfl
      · rw [value _ _ hv, W.like_sound known.facts h1]
        rfl
    · split at test
      · rename_i n hn
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp test
        obtain ⟨user, manages⟩ := managed_sound known h2
        refine ⟨toAddressMasked ((cd n).eval M e), ?_, ?_, .inr ?_⟩
        · rw [value _ _ hs, W.like_sound known.facts h1]
          exact slot_of_user user
        · rw [value _ _ hv, ← W.tidy_eval known.facts v, hn]
          exact user
        · unfold World.Manages World.managerByte
          rw [storage]
          exact manages
      · cases test
  · cases test

/-! ## All functions -/

/-- Both tests, on every call. -/
def consent : Plan where
  call k kind dest input := atPlaces CALLER_WORDS theCaller k kind dest input && atPlaces USER_WORDS theUser k kind dest input

/-- What both tests prove of a call. -/
def Consents (M : Msg) (oc : OutCall) : Prop := NamesCaller M oc ∧ NamesUser M oc

/-- All calls are as they must be. -/
def AllConsent (M : Msg) (calls : List OutCall) : Prop := ∀ oc ∈ calls, Consents M oc

theorem consent_fits {start : World} (single : ¬HasSelector M.calldata MULTICALL) :
    consent.Fits { slot := 0, start, inv := AllConsent M } (calling (AllConsent M)) M log0 where
  slot := rfl
  sstore _ _ _ _ _ _ _ inv := ⟨fun _ _ _ _ => trivial, fun _ _ => inv⟩
  tstore _ _ _ _ _ _ _ inv := ⟨fun _ _ _ _ => trivial, fun _ _ => inv⟩
  call k kind dest input e c oc h known inv sends world _ := by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have now : AllConsent M (c.done ++ [oc]) := fun oc' mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact inv oc' mem
      · rw [List.mem_singleton.mp mem]
        exact ⟨namesCaller_of known single h1 sends, namesUser_of known single h2 sends world⟩
    exact ⟨now, fun _ _ => now⟩

/-- The two functions whose input is written in loops. -/
def MINT : Nat := 0x9cd19996
def FLASH : Nat := 0xab9c4b5d

theorem consent_passes : (FUNCTIONS.all fun f => (Nat.beq f.selector MINT || Nat.beq f.selector FLASH) ||
    f.passes consent (nothingHeld f.selector) none) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem consent_mint : pointTest MINT mintPoints consent = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem consent_flash : pointTest FLASH flashPoints consent = true := by decide +kernel

/-- Every call that a run has sent, except in a `multicall`. -/
theorem consent_of_visits {state : TransactionState} {substate : Substate} {calls : List OutCall} {evm : Frame}
    (call : CallOf CODE M) (single : ¬HasSelector M.calldata MULTICALL)
    (visits : Visits M state substate calls evm) : AllConsent M calls := by
  obtain ⟨entry, entrySubstate, -, path⟩ := visits
  have empty : AllConsent M [] := fun _ h => nomatch h
  have good : Good anySize M (calling (AllConsent M)) calls evm := by
    by_cases free : M.value = 0
    · by_cases mint : HasSelector M.calldata MINT
      · exact good_of_points (by decide) call free mint (consent_fits (start := .of entry M.currentTarget) single) rfl empty
          (fun _ _ => empty) consent_mint path
      · by_cases flash : HasSelector M.calldata FLASH
        · exact good_of_points (by decide) call free flash (consent_fits (start := .of entry M.currentTarget) single) rfl
            empty (fun _ _ => empty) consent_flash path
        · refine good_of_tests call nothingHeld (flag := none) (consent_fits (start := .of entry M.currentTarget) single)
            rfl empty (fun _ _ => empty) (fun _ _ _ => trivial) (fun _ _ h => nomatch h) (fun f hf has => ?_) path
          rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp consent_passes f hf) with h | h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · exact absurd (Nat.eq_of_beq_eq_true h ▸ has) mint
            · exact absurd (Nat.eq_of_beq_eq_true h ▸ has) flash
          · exact h
    · exact good_of_noFunction call (.inl free) (fun _ _ => empty) (fun _ _ _ => trivial) path
  exact good.sent

/-- **I-5**: no library is ever told of another caller. -/
theorem i5_caller_is_named : AavePoolEthImpl.i5_caller_is_named :=
  fun _ _ _ _ _ call single visits c mem => (consent_of_visits call single visits c mem).1

/-- **I-5**: where a function changes the position of a user without asking, that user is the caller, or has made the
caller a position manager. -/
theorem i5_user_consents : AavePoolEthImpl.i5_user_consents :=
  fun _ _ _ _ _ call single visits c mem => (consent_of_visits call single visits c mem).2

end AaveV3EthereumVerify.Proofs.Pool
