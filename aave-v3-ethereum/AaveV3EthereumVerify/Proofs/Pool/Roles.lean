import AaveV3EthereumVerify.Proofs.Pool.Flag
import AaveV3EthereumVerify.Proofs.Sym.Encode

/-!
# Role gating (`AaveV3EthereumVerify.Proofs.Pool.Roles`)

Before a restricted function writes or calls a library, its path has asked the provider for the role, and has found
that the caller has it.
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

/-! ## Addresses in words -/

theorem toNat_mask (x : U256) : (x &&& BitVec.ofNat 256 B160).toNat = x.toNat % 2 ^ 160 := by
  rw [BitVec.toNat_and, ofNat_toNat (by decide)]
  exact Nat.and_two_pow_sub_one_eq_mod _ 160

theorem mask_of_lt {x : U256} (h : x.toNat < 2 ^ 160) : x &&& BitVec.ofNat 256 B160 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_mask, Nat.mod_eq_of_lt h]

theorem toNat_address (a : Address) : a.toU256.toNat < 2 ^ 160 := EthLib.Base.Address.toNat_toU256_lt a

theorem mask_address (a : Address) : a.toU256 &&& BitVec.ofNat 256 B160 = a.toU256 := mask_of_lt (toNat_address a)

/-- The path has checked that the word is an address. -/
theorem fits_iff {a : W} : (fits a B160).eval M e ≠ 0 ↔ (a.eval M e).toNat < 2 ^ 160 := by
  rw [← W.true_iff]
  show a.eval M e = a.eval M e &&& BitVec.ofNat 256 B160 ↔ _
  constructor
  · intro h
    rw [h, toNat_mask]
    exact Nat.mod_lt _ (by decide)
  · intro h
    exact (mask_of_lt h).symm

/-- The path has checked that the word is 0 or 1, and that it is not 0. -/
theorem one_of_bool {a : W} (is : (isBool a).eval M e ≠ 0) (yes : a.eval M e ≠ 0) : a.eval M e = 1 := by
  have is : a.eval M e = (flag a).eval M e := (W.true_iff (isBool a)).mpr is
  rw [is]
  show isZero (isZero (a.eval M e)) = 1
  have : isZero (a.eval M e) = 0 := Classical.not_not.mp fun h => yes ((isZero_ne_zero _).mp h)
  rw [this]
  rfl

theorem asAddress_of {r : Reply} {w : U256} (h : r.asWord = some w) (clean : w.toNat < 2 ^ 160) :
    r.asAddress = some (toAddressMasked w) := by
  unfold Reply.asAddress
  rw [h, Option.bind_some, ite_eq_left clean]

theorem asBool_of {r : Reply} (h : r.asWord = some 1) : r.asBool = some true := by
  unfold Reply.asBool
  rw [h, Option.bind_some, ite_eq_left rfl]

/-! ## Questions -/

theorem input_configurator : bytesOf M e [head 0x631adfca] = GET_POOL_CONFIGURATOR := bytesOf_call (by decide) []

theorem input_aclManager : bytesOf M e [head 0x707cd716] = GET_ACL_MANAGER := bytesOf_call (by decide) []

theorem input_priceOracle : bytesOf M e [head 0xfca513a8] = GET_PRICE_ORACLE := bytesOf_call (by decide) []

theorem input_umbrella : bytesOf M e [head 0x21f8a721, .word (.lit 0x554d4252454c4c41000000000000000000000000000000000000000000000000)] =
    getAddressCall UMBRELLA_KEY := by
  refine (bytesOf_call (by decide) [_]).trans ?_
  rw [show UMBRELLA_KEY = BitVec.ofNat 256 0x554d4252454c4c41000000000000000000000000000000000000000000000000 by decide]
  rfl

theorem input_poolAdmin : bytesOf M e [head 0x7be53ca1, .word (low' caller B160)] = isPoolAdminCall M.caller := by
  refine (bytesOf_call (by decide) [_]).trans ?_
  show encodeCall _ [.word (M.caller.toU256 &&& BitVec.ofNat 256 B160)] = _
  rw [mask_address]
  rfl

theorem provider_eq : toAddressMasked (BitVec.ofNat 256 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) = PROVIDER := by
  decide

theorem to_provider : toAddressMasked ((W.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e).eval M e) = PROVIDER :=
  provider_eq

/-- The number of the reply in which the provider answered this question with an address. -/
def _root_.AaveV3EthereumVerify.Proofs.Sym.Know.named (k : Know) (input : List Piece) : Option Nat :=
  match k.answer (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) input with
  | some j => bif k.facts.find (fits (.rload j (.lit 0)) B160) == some true then some j else none
  | none => none

/-- The address in the reply `j`. -/
abbrev addressIn (M : Msg) (e : Env) (j : Nat) : Address := toAddressMasked ((W.rload j (.lit 0)).eval M e)

theorem named_sound (known : Knows S M k e c) {input : List Piece} {j : Nat} (h : k.named input = some j) :
    Answered M c.done PROVIDER (bytesOf M e input) Reply.asAddress (addressIn M e j) := by
  unfold Know.named at h
  split at h
  · rename_i j' hj
    rw [Bool.cond_eq_ite] at h
    split at h
    · rename_i clean
      cases h
      obtain ⟨oc, mem, sends, word⟩ := known.answer hj
      rw [to_provider] at sends
      exact ⟨oc, mem, sends, asAddress_of word (fits_iff.mp ((Facts.find_sound known.facts (beq_iff_eq.mp clean)).mpr rfl))⟩
    · cases h
  · cases h

/-- The path has checked that the address in the reply `j` is the caller. -/
def isCaller (k : Know) (j : Nat) : Bool :=
  k.facts.find (.bin .eq (low B160 (.rload j (.lit 0))) (low B160 caller)) == some true

theorem isCaller_sound (known : Knows S M k e c) {j : Nat} (h : isCaller k j = true) : addressIn M e j = M.caller := by
  have h := (W.true_iff _).mpr ((Facts.find_sound known.facts (beq_iff_eq.mp h)).mpr rfl)
  have h : BitVec.ofNat 256 B160 &&& (W.rload j (.lit 0)).eval M e = BitVec.ofNat 256 B160 &&& M.caller.toU256 := h
  rw [BitVec.and_comm, BitVec.and_comm _ M.caller.toU256, mask_address] at h
  rw [← EthLib.Base.toAddressMasked_toU256 M.caller]
  refine EthLib.Base.Address.toU256_injective (BitVec.eq_of_toNat_eq ?_)
  rw [EthLib.Base.toNat_toU256_toAddressMasked, EthLib.Base.toNat_toU256_toAddressMasked, ← h, toNat_mask, Nat.mod_mod]

/-! ## The roles -/

/-- The provider named the caller in its answer to this question. -/
def namesCaller (input : List Piece) (k : Know) : Bool :=
  match k.named input with
  | some j => isCaller k j
  | none => false

theorem namesCaller_sound (known : Knows S M k e c) {input : List Piece} (h : namesCaller input k = true) :
    Answered M c.done PROVIDER (bytesOf M e input) Reply.asAddress M.caller := by
  unfold namesCaller at h
  split at h
  · rename_i j hj
    rw [← isCaller_sound known h]
    exact named_sound known hj
  · cases h

/-- The ACL manager that the provider named has confirmed that the caller is a pool admin. -/
def isAdmin (k : Know) : Bool :=
  match k.named [head 0x707cd716] with
  | some j => match k.answer (low B160 (.rload j (.lit 0))) [head 0x7be53ca1, .word (low' caller B160)] with
    | some i => (k.facts.find (isBool (.rload i (.lit 0))) == some true) &&
      (k.facts.find (.rload i (.lit 0)) == some true)
    | none => false
  | none => false

theorem isAdmin_sound (known : Knows S M k e c) (h : isAdmin k = true) : ∃ acl,
    Answered M c.done PROVIDER GET_ACL_MANAGER Reply.asAddress acl ∧
      Answered M c.done acl (isPoolAdminCall M.caller) Reply.asBool true := by
  unfold isAdmin at h
  split at h
  · rename_i j hj
    split at h
    · rename_i i hi
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
      refine ⟨_, input_aclManager ▸ named_sound known hj, ?_⟩
      obtain ⟨oc, mem, sends, word⟩ := known.answer hi
      have same : toAddressMasked ((low B160 (.rload j (.lit 0))).eval M e) = addressIn M e j := by
        refine EthLib.Base.Address.toU256_injective (BitVec.eq_of_toNat_eq ?_)
        rw [EthLib.Base.toNat_toU256_toAddressMasked, EthLib.Base.toNat_toU256_toAddressMasked]
        show (BitVec.ofNat 256 B160 &&& _).toNat % _ = _
        rw [BitVec.and_comm, toNat_mask, Nat.mod_mod]
      rw [same, input_poolAdmin] at sends
      refine ⟨oc, mem, sends, asBool_of (word.trans (congrArg some ?_))⟩
      exact one_of_bool ((Facts.find_sound known.facts h.1).mpr rfl) ((Facts.find_sound known.facts h.2).mpr rfl)
    · cases h
  · cases h

theorem answered_append {α : Type} {calls : List OutCall} {oc : OutCall} {dest : Address} {input : ByteArray}
    {decode : Reply → Option α} {answer : α} (h : Answered M calls dest input decode answer) :
    Answered M (calls ++ [oc]) dest input decode answer :=
  h.imp fun _ ⟨mem, rest⟩ => ⟨List.mem_append_left _ mem, rest⟩

theorem authorised_append {calls : List OutCall} {oc : OutCall} : Authorised M calls → Authorised M (calls ++ [oc])
  | .configurator function named => .configurator function (answered_append named)
  | .umbrella function named => .umbrella function (answered_append named)
  | .poolAdmin function acl manager admin => .poolAdmin function acl (answered_append manager) (answered_append admin)

/-! ## The statement -/

/-- Until the caller is authorised, the storage is as at the start, and all calls were static ones. -/
def gated (M : Msg) (start : World) : Goal where
  stop _ _ := True
  sent calls s := ¬Authorised M calls →
    (World.of s M.currentTarget).storage = start.storage ∧ ∀ c ∈ calls, IsStatic M c
  wrote _ _ _ := True

/-- `role` is the test that the caller is authorised. -/
def rolePlan (role : Know → Bool) : Plan where
  mark := role
  sstore k _ _ := k.mark || role k
  tstore k _ _ := k.still || (k.mark || role k)
  call k kind _ _ := (k.mark || role k) || (decide (kind = .staticcall) && k.still)

theorem fits_role {start : World} {role : Know → Bool}
    (is : ∀ k e c, role k = true → Knows { slot := 0, start, marked := Authorised M } M k e c → Authorised M c.done) :
    (rolePlan role).Fits { slot := 0, start, marked := Authorised M } (gated M start) M log0 := by
  have marked : ∀ {k e c}, (k.mark || role k) = true → Knows { slot := 0, start, marked := Authorised M } M k e c →
      Authorised M c.done := fun h known => (Bool.or_eq_true_iff.mp h).elim known.mark fun h => is _ _ _ h known
  refine { slot := rfl, marked := fun _ _ => authorised_append, mark := is, sstore := ?_, tstore := ?_, call := ?_ }
  · intro k slot v e c h known _
    exact ⟨fun _ _ _ _ => trivial, fun _ _ no => absurd (marked h known) no⟩
  · intro k slot v e c h known _
    refine ⟨fun _ _ _ _ => trivial, fun s is no => ?_⟩
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨h1, h2⟩ := known.still h
      exact ⟨(funext is.storage).trans h1, h2⟩
    · exact absurd (marked h known) no
  · intro k kind dest input e c oc h known _ sends _ kept
    refine ⟨trivial, fun s is no => ?_⟩
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact absurd (authorised_append (marked h known)) no
    · rw [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h2⟩ := known.still h.2
      refine ⟨((funext is.storage).trans (kept h.1).storage).trans h1, fun c' hc => ?_⟩
      rcases List.mem_append.mp hc with hc | hc
      · exact h2 c' hc
      · rw [List.mem_singleton.mp hc]
        exact ⟨_, _, h.1 ▸ sends⟩

/-- At every loop of the function the caller is authorised. -/
def markedLoops (k : Nat) : List Held :=
  (FUNCTIONS.find? (·.selector == k)).elim [] fun f => f.loops.map fun _ => { mark := true }

theorem configurator_passes : allPass (rolePlan (namesCaller [head 0x631adfca])) markedLoops CONFIGURATOR_ONLY = true := by
  decide +kernel

theorem umbrella_passes : allPass (rolePlan (namesCaller [head 0x21f8a721,
    .word (.lit 0x554d4252454c4c41000000000000000000000000000000000000000000000000)])) markedLoops [0xa1d2f3c4] = true := by
  decide +kernel

theorem admin_passes : allPass (rolePlan isAdmin) markedLoops [0xcea9d26f] = true := by decide +kernel

theorem i4_role_gating : AavePoolEthImpl.i4_role_gating := by
  intro M state entry substate entrySubstate calls evm call function entered ⟨entry', entrySubstate', entered', path⟩ no
  obtain ⟨h1, h2⟩ := entered'.unique entered
  subst h1 h2
  have sent : ∀ s, (World.of entry M.currentTarget).Is M.currentTarget s →
      (gated M (.of entry M.currentTarget)).sent [] s := fun s is _ =>
    ⟨funext is.storage, fun _ h => nomatch h⟩
  obtain ⟨selector, mem, has⟩ := function
  rcases List.mem_append.mp mem with mem | mem
  · exact (good_of_tests call markedLoops (flag := none) (fits_role (role := namesCaller [head 0x631adfca])
      fun k e c h known => .configurator ⟨selector, mem, has⟩ (input_configurator ▸ namesCaller_sound known h))
      rfl trivial sent (fun _ _ _ => trivial) (fun _ _ h => nomatch h)
      (passes_of_all configurator_passes ⟨selector, mem, has⟩) path).sent no
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact (good_of_tests call markedLoops (flag := none) (fits_role fun k e c h known =>
        .umbrella has (input_umbrella ▸ namesCaller_sound known h))
        rfl trivial sent (fun _ _ _ => trivial) (fun _ _ h => nomatch h)
        (passes_of_all umbrella_passes ⟨_, List.mem_singleton.mpr rfl, has⟩) path).sent no
    · exact (good_of_tests call markedLoops (flag := none) (fits_role (role := isAdmin) fun k e c h known =>
        have ⟨acl, h1, h2⟩ := isAdmin_sound known h
        .poolAdmin has acl h1 h2)
        rfl trivial sent (fun _ _ _ => trivial) (fun _ _ h => nomatch h)
        (passes_of_all admin_passes ⟨_, List.mem_singleton.mpr rfl, has⟩) path).sent no

end AaveV3EthereumVerify.Proofs.Pool
