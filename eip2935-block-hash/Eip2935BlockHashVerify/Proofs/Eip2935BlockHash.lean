import Eip2935BlockHashVerify.Proofs.Eip2935BlockHash.Read
import Eip2935BlockHashVerify.Proofs.Eip2935BlockHash.Submit

set_option autoImplicit false

namespace Eip2935BlockHashVerify.Proofs.Eip2935BlockHash
open EthLib.Base (Fork U256 Address Bytes32)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract
  (equal_SYSTEM_ADDRESS_self equal_SYSTEM_ADDRESS_of_ne extendMemory_word)
open GasCosts
open Eip2935BlockHashVerify.Evm
open Eip2935BlockHashVerify.Code.Eip2935BlockHash
open Eip2935BlockHashVerify.Spec.Eip2935BlockHash hiding Ends

variable {msg : Message TARGET_FORK} {state : TransactionState} {sub : Substate} {gas : Nat}

/-- A run of a code starts at its first byte. -/
theorem at_start {code : ByteArray} (hcode : msg.code = code) :
    At code msg 0 [] .empty gas state sub .empty (startFrame msg state sub gas) := by
  subst hcode
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ends_of_at {Q : Evm TARGET_FORK Nat → Prop} (hcode : msg.code = CODE)
    (h : Spec TARGET_FORK (At CODE msg 0 [] .empty gas state sub .empty) Q) :
    Eip2935BlockHashVerify.Spec.Eip2935BlockHash.Ends msg state sub gas Q :=
  Spec.consequence h (fun evm he => by subst he; exact at_start hcode) (fun _ h => h)

/-! ## Words of the three checks -/

theorem size_word {size : Nat} (h : size < 2 ^ 256) :
    EthLib.Execution.Evm.sub (BitVec.ofNat 256 size) 32#256 = 0 ↔ size = 32 := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simp [EthLib.Execution.Evm.sub, BitVec.toNat_sub, Nat.mod_eq_of_lt h] at this
    omega
  · rintro rfl; rfl

theorem toNat_sub_word {number : Nat} {n : U256} (hle : n.toNat ≤ number) (h : number < 2 ^ 256) :
    (EthLib.Execution.Evm.sub (BitVec.ofNat 256 number) n).toNat = number - n.toNat := by
  simp only [EthLib.Execution.Evm.sub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have := n.isLt
  omega

theorem gt_word (a b : U256) : greaterThan a b = 0 ↔ a.toNat ≤ b.toNat := by
  unfold greaterThan
  split
  · rename_i h; constructor
    · intro e; exact absurd e (by decide)
    · intro e; omega
  · rename_i h; constructor
    · intro _; omega
    · intro _; rfl

theorem high_word {number : Nat} (n : U256) (h1 : 1 ≤ number) (h2 : number < 2 ^ 256) :
    greaterThan n (EthLib.Execution.Evm.sub (BitVec.ofNat 256 number) 1#256) = 0 ↔
      n.toNat ≤ number - 1 := by
  rw [gt_word, toNat_sub_word (by simpa using h1) h2]; rfl

theorem old_word {number : Nat} {n : U256} (hle : n.toNat ≤ number) (h2 : number < 2 ^ 256) :
    greaterThan (EthLib.Execution.Evm.sub (BitVec.ofNat 256 number) n) 8191#256 = 0 ↔
      number - n.toNat ≤ 8191 := by
  rw [gt_word, toNat_sub_word hle h2]; rfl

theorem slot_word (n : U256) : mod n 8191#256 = slotOf n.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [mod, slotOf, N, BitVec.toNat_ofNat]
  split
  · rename_i h; exact absurd h (by decide)
  · simp

/-! ## F-2 -/

/-- A run for anyone but `SYSTEM_ADDRESS` changes nothing, at whatever account the code runs. -/
theorem read_only_anywhere (hcode : msg.code = CODE) (hnum : msg.blockEnv.number < 2 ^ 256)
    (hc : msg.caller ≠ SYSTEM_ADDRESS) :
    Eip2935BlockHashVerify.Spec.Eip2935BlockHash.Ends msg state sub gas (ReadOnly state sub) := by
  refine ends_of_at hcode (read_ends hc hnum ?_ ?_ ?_ ?_ ?_ ?_)
  · rintro evm ⟨e, -, -, -, -, -, hs, hsub⟩ -
    exact ⟨hs ▸ .refl _, by rw [hsub], by rw [hsub], by rw [hsub], by rw [hsub], by rw [hsub]⟩
  · rintro evm ⟨e, -, -, -, -, -, hs, hsub⟩ -
    exact ⟨hs ▸ (TransactionState.ReadsAs.refl _).recordStorageRead _ _,
      by rw [hsub]; rfl, by rw [hsub]; rfl, by rw [hsub]; rfl, by rw [hsub]; rfl, by rw [hsub]; rfl⟩
  · rintro - evm ⟨-, -, -, -, hs, hsub⟩
    exact ⟨hs ▸ .refl _, by rw [hsub], by rw [hsub], by rw [hsub], by rw [hsub], by rw [hsub]⟩
  · rintro - - evm ⟨-, -, -, -, hs, hsub⟩
    exact ⟨hs ▸ .refl _, by rw [hsub], by rw [hsub], by rw [hsub], by rw [hsub], by rw [hsub]⟩
  · rintro - - - evm ⟨-, -, -, -, hs, hsub⟩
    exact ⟨hs ▸ .refl _, by rw [hsub], by rw [hsub], by rw [hsub], by rw [hsub], by rw [hsub]⟩
  · rintro - - - evm s hr - ⟨-, -, -, -, hs, hsub⟩
    exact ⟨hs ▸ hr, by rw [hsub]; rfl, by rw [hsub]; rfl, by rw [hsub]; rfl, by rw [hsub]; rfl,
      by rw [hsub]; rfl⟩

/-- The same for `SYSTEM_ADDRESS` in a static frame, where it cannot write. -/
theorem read_only_unless_write (hcode : msg.code = CODE) (hnum : msg.blockEnv.number < 2 ^ 256)
    (h : msg.caller = SYSTEM_ADDRESS → msg.isStatic ≠ false) :
    Eip2935BlockHashVerify.Spec.Eip2935BlockHash.Ends msg state sub gas (ReadOnly state sub) := by
  by_cases hc : msg.caller = SYSTEM_ADDRESS
  · refine ends_of_at hcode (submit_ends hc hnum (fun hs => absurd hs (h hc)) ?_ ?_ ?_)
    · rintro evm ⟨e, -, -, -, -, -, hs, hsub⟩ -
      exact ⟨hs ▸ .refl _, by rw [hsub], by rw [hsub], by rw [hsub], by rw [hsub], by rw [hsub]⟩
    · rintro evm ⟨e, -, -, -, -, -, hs, hsub⟩ -
      exact ⟨hs ▸ (TransactionState.ReadsAs.refl _).recordStorageRead _ _,
        by rw [hsub]; rfl, by rw [hsub]; rfl, by rw [hsub]; rfl, by rw [hsub]; rfl, by rw [hsub]; rfl⟩
    · exact fun _ _ _ _ hstatic => absurd hstatic (h hc)
  · exact read_only_anywhere hcode hnum hc

theorem f2_read_only : Eip2935BlockHashVerify.Spec.Eip2935BlockHash.f2_read_only :=
  fun _ _ _ _ ⟨hcode, _, _, hnum, _⟩ hc => read_only_anywhere hcode hnum hc

theorem f2_read_sound : Eip2935BlockHashVerify.Spec.Eip2935BlockHash.f2_read_sound := by
  intro msg state sub gas ⟨hcode, htarget, _, hnum, hsize⟩ h1 hc
  refine ends_of_at hcode (read_ends hc hnum ?_ ?_ ?_ ?_ ?_ ?_)
  · rintro evm ⟨e, -, -, he, ho, -⟩ -
    exact ⟨fun h => by simp [he] at h, fun _ => ho⟩
  · rintro evm ⟨e, -, -, he, ho, -⟩ -
    exact ⟨fun h => by simp [he] at h, fun _ => ho⟩
  · rintro - evm ⟨-, he, ho, -⟩
    exact ⟨fun h => by simp [he] at h, fun _ => ho⟩
  · rintro - - evm ⟨-, he, ho, -⟩
    exact ⟨fun h => by simp [he] at h, fun _ => ho⟩
  · rintro - - - evm ⟨-, he, ho, -⟩
    exact ⟨fun h => by simp [he] at h, fun _ => ho⟩
  · rintro hs hg ho evm s - - ⟨-, he, hout, -⟩
    rw [size_word hsize] at hs
    rw [high_word _ h1 hnum] at hg
    rw [old_word (by omega) hnum] at ho
    refine ⟨fun _ => ⟨⟨hs, ?_, hg⟩, ?_⟩, fun h => by simp [he] at h⟩
    · simp only [queried, calldataHead, N]; omega
    · rw [hout, slot_word, htarget]; rfl

theorem f2_rejected_reverts : Eip2935BlockHashVerify.Spec.Eip2935BlockHash.f2_rejected_reverts := by
  intro msg state sub gas ⟨hcode, _, _, hnum, hsize⟩ h1 hc hrej hgas _
  have hgas' : 21000 ≤ gas := hgas
  have hcost := readCost_bounds msg sub
  refine ends_of_at hcode (read_ends hc hnum ?_ ?_ ?_ ?_ ?_ ?_)
  · intro evm _ h; omega
  · intro evm _ h; omega
  · rintro - evm ⟨-, he, ho, -, hs, -⟩
    exact ⟨⟨hs ▸ .refl _, he⟩, ho⟩
  · rintro - - evm ⟨-, he, ho, -, hs, -⟩
    exact ⟨⟨hs ▸ .refl _, he⟩, ho⟩
  · rintro - - - evm ⟨-, he, ho, -, hs, -⟩
    exact ⟨⟨hs ▸ .refl _, he⟩, ho⟩
  · rintro hs hg ho
    exfalso
    rw [size_word hsize] at hs
    rw [high_word _ h1 hnum] at hg
    rw [old_word (by omega) hnum] at ho
    simp only [Rejected, queried, calldataHead, N] at hrej
    omega

theorem f2_accepted_returns : Eip2935BlockHashVerify.Spec.Eip2935BlockHash.f2_accepted_returns := by
  intro msg state sub gas ⟨hcode, htarget, _, hnum, hsize⟩ h1 hc ⟨hs32, hlow, hhigh⟩ hgas _
  have hgas' : 21000 ≤ gas := hgas
  have hcost := readCost_bounds msg sub
  simp only [queried, calldataHead, N] at hlow hhigh
  refine ends_of_at hcode (read_ends hc hnum ?_ ?_ ?_ ?_ ?_ ?_)
  · intro evm _ h; omega
  · intro evm _ h; omega
  · intro hs; exact absurd ((size_word hsize).2 hs32) hs
  · intro _ hg; exact absurd ((high_word _ h1 hnum).2 hhigh) hg
  · intro _ _ ho; exact absurd ((old_word (by omega) hnum).2 (by omega)) ho
  · rintro - - - evm s - - ⟨-, he, hout, -⟩
    exact ⟨he, by rw [hout, slot_word, htarget]; rfl⟩

open EthLib.Execution.State.TransactionState (recordStorageRead_reads getStorage_setStorage_self
  getStorage_setStorage_of_ne getAccountOptional_setStorage getCode_setStorage
  getTransientStorage_setStorage)

theorem submitKey_eq (h1 : 1 ≤ msg.blockEnv.number) (h2 : msg.blockEnv.number < 2 ^ 256) :
    submitKey msg = slotOf (msg.blockEnv.number - 1) := by
  rw [submitKey, slot_word, toNat_sub_word (by simpa using h1) h2]; rfl

/-- What the write leaves, field by field. -/
theorem submitted_of_write {evm : Evm TARGET_FORK Nat} {state' : TransactionState} {refund : Int}
    (h1 : 1 ≤ msg.blockEnv.number) (h2 : msg.blockEnv.number < 2 ^ 256)
    (htarget : msg.currentTarget = DEPLOYED_ADDRESS)
    (hset : (state.recordStorageRead msg.currentTarget (U256.toBeBytes (submitKey msg))).setStorage
      msg.currentTarget (U256.toBeBytes (submitKey msg)) (loadWord msg.calldata 0 32) = .ok state')
    (h : Halted false .empty evm.gas state'
      { touchSlot msg sub (submitKey msg) with refundCounter := refund } evm) :
    Submitted msg state sub evm := by
  obtain ⟨-, he, ho, -, hs, hsub⟩ := h
  rw [submitKey_eq h1 h2, htarget] at hset
  subst hs
  refine ⟨⟨he, ho⟩, ⟨fun slot => ?_, fun other key hne => ?_, fun other => ?_, fun c => ?_⟩,
    fun a k => ?_, by rw [hsub]; rfl, by rw [hsub]; rfl, by rw [hsub]; rfl, by rw [hsub]; rfl⟩
  · unfold storageOf afterSubmit
    split
    · rename_i hs; subst hs; exact getStorage_setStorage_self hset
    · rename_i hs
      exact (getStorage_setStorage_of_ne hset
        (.inr fun e => hs (EthLib.Base.U256.toBeBytes_inj e))).trans rfl
  · exact (getStorage_setStorage_of_ne hset (.inl hne)).trans rfl
  · rw [getAccountOptional_setStorage hset]; rfl
  · rw [getCode_setStorage hset]; rfl
  · rw [getTransientStorage_setStorage hset]; rfl

theorem f1_submit_effect : Eip2935BlockHashVerify.Spec.Eip2935BlockHash.f1_submit_effect := by
  intro msg state sub gas ⟨hcode, htarget, hacc, hnum, _⟩ h1 hc
  refine ends_of_at hcode (submit_ends hc hnum (fun _ => by rw [htarget]; exact hacc) ?_ ?_ ?_)
  · rintro evm ⟨e, -, -, he, -⟩ - h; simp [he] at h
  · rintro evm ⟨e, -, -, he, -⟩ - h; simp [he] at h
  · intro evm state' refund hset _ _ h _
    exact submitted_of_write h1 hnum htarget hset h

theorem f1_submit_succeeds : Eip2935BlockHashVerify.Spec.Eip2935BlockHash.f1_submit_succeeds := by
  intro msg state sub gas ⟨hcode, htarget, hacc, hnum, _⟩ h1 hc hstatic hgas _
  have hgas' : 30000000 ≤ gas := hgas
  have hcost := sstorePrice_le msg state sub
  refine ends_of_at hcode (submit_ends hc hnum (fun _ => by rw [htarget]; exact hacc) ?_ ?_ ?_)
  · intro evm _ h; omega
  · rintro evm - (h | h)
    · rw [hstatic] at h; cases h
    · omega
  · intro evm state' refund hset _ _ h
    exact submitted_of_write h1 hnum htarget hset h

/-- `ReadsAs`, for storage. -/
theorem reads_storage {s : TransactionState} (h : TransactionState.ReadsAs s state) (a : Address)
    (k : Bytes32) : s.getStorage a k = state.getStorage a k :=
  (h.1 a (by simp)).2.1 k

theorem i1_write_authority : Eip2935BlockHashVerify.Spec.Eip2935BlockHash.i1_write_authority := by
  intro msg state sub gas hframe
  by_cases hc : msg.caller = SYSTEM_ADDRESS
  · obtain ⟨hcode, htarget, hacc, hnum, _⟩ := hframe
    exact ends_of_at hcode (submit_ends hc hnum (fun _ => by rw [htarget]; exact hacc)
      (fun _ _ _ _ _ => hc) (fun _ _ _ _ _ => hc) (fun _ _ _ _ _ _ _ _ _ => hc))
  · refine Spec.consequence (f2_read_only msg state sub gas hframe hc) (fun _ h => h) ?_
    intro evm h slot hne
    exact absurd (reads_storage h.1 _ _) hne

theorem i1_write_slot : Eip2935BlockHashVerify.Spec.Eip2935BlockHash.i1_write_slot := by
  intro msg state sub gas hframe h1
  by_cases hc : msg.caller = SYSTEM_ADDRESS
  · obtain ⟨hcode, htarget, hacc, hnum, _⟩ := hframe
    refine ends_of_at hcode (submit_ends hc hnum (fun _ => by rw [htarget]; exact hacc) ?_ ?_ ?_)
    · rintro evm ⟨e, -, -, -, -, -, hs, -⟩ -
      subst hs; exact ⟨fun _ h => absurd rfl h, fun _ _ _ => rfl⟩
    · rintro evm ⟨e, -, -, -, -, -, hs, -⟩ -
      rw [hs]; exact ⟨fun _ h => absurd rfl h, fun _ _ _ => rfl⟩
    · intro evm state' refund hset _ _ h
      have hw := (submitted_of_write (sub := sub) h1 hnum htarget hset h).2.1
      refine ⟨fun slot hne => ?_, hw.2.1⟩
      by_contra hs
      exact hne (by rw [show contractStorage evm.state slot = _ from hw.1 slot, afterSubmit, ite_eq_right hs])
  · refine Spec.consequence (f2_read_only msg state sub gas hframe hc) (fun _ h => h) ?_
    intro evm h
    exact ⟨fun slot hne => absurd (reads_storage h.1 _ _) hne, fun o k _ => reads_storage h.1 _ _⟩

/-! ## I-4 -/

theorem accessed_touch {key : U256} {a : Address} {k : Bytes32}
    (h : Accessed (touchSlot msg sub key) a k) :
    (a = msg.currentTarget ∧ k = U256.toBeBytes key) ∨ Accessed sub a k := by
  obtain ⟨keys, hget, hmem⟩ := h
  simp only [touchSlot, Std.ExtTreeMap.getElem?_insert] at hget
  split at hget
  · rename_i he
    have ha : msg.currentTarget = a := Std.LawfulEqCmp.eq_of_compare he
    subst ha
    cases hget
    rcases Std.ExtTreeSet.mem_insert.1 hmem with hk | hk
    · exact .inl ⟨rfl, (Std.LawfulEqCmp.eq_of_compare hk).symm⟩
    · right
      rw [Std.ExtTreeMap.getD_eq_getD_getElem?] at hk
      cases hg : sub.accessedStorageKeys[msg.currentTarget]? with
      | none => rw [hg] at hk; simp at hk
      | some keys => rw [hg] at hk; exact ⟨keys, hg, hk⟩
  · exact .inr ⟨keys, hget, hmem⟩

theorem mod_lt_N (n : U256) : (mod n 8191#256).toNat < N := by
  rw [slot_word, slotOf, BitVec.toNat_ofNat, N]; omega

theorem touch_in_range {key : U256} (hk : key.toNat < N) (htarget : msg.currentTarget = DEPLOYED_ADDRESS)
    {s : Substate} (hs : s.accessedStorageKeys = (touchSlot msg sub key).accessedStorageKeys)
    (a : Address) (k : Bytes32) (h : Accessed s a k) (hno : ¬Accessed sub a k) :
    a = DEPLOYED_ADDRESS ∧ (U256.fromBeBytes k).toNat < N := by
  have h' : Accessed (touchSlot msg sub key) a k := by rwa [Accessed, ← hs]
  rcases accessed_touch h' with ⟨ha, rfl⟩ | h'
  · exact ⟨ha.trans htarget, by rwa [EthLib.Base.U256.fromBeBytes_toBeBytes]⟩
  · exact absurd h' hno

theorem i4_slot_range : Eip2935BlockHashVerify.Spec.Eip2935BlockHash.i4_slot_range := by
  intro msg state sub gas ⟨hcode, htarget, hacc, hnum, _⟩ _
  by_cases hc : msg.caller = SYSTEM_ADDRESS
  · refine ends_of_at hcode (submit_ends hc hnum (fun _ => by rw [htarget]; exact hacc) ?_ ?_ ?_)
    · rintro evm ⟨e, -, -, -, -, -, -, hs⟩ - a k h hno; rw [hs] at h; exact absurd h hno
    · rintro evm ⟨e, -, -, -, -, -, -, hs⟩ -
      exact touch_in_range (key := submitKey msg) (mod_lt_N _) htarget (by rw [hs])
    · rintro evm state' refund - - - ⟨-, -, -, -, -, hs⟩
      exact touch_in_range (key := submitKey msg) (mod_lt_N _) htarget (by rw [hs])
  · refine ends_of_at hcode (read_ends hc hnum ?_ ?_ ?_ ?_ ?_ ?_)
    · rintro evm ⟨e, -, -, -, -, -, -, hs⟩ - a k h hno; rw [hs] at h; exact absurd h hno
    · rintro evm ⟨e, -, -, -, -, -, -, hs⟩ -
      exact touch_in_range (mod_lt_N _) htarget (by rw [hs])
    · rintro - evm ⟨-, -, -, -, -, hs⟩ a k h hno; rw [hs] at h; exact absurd h hno
    · rintro - - evm ⟨-, -, -, -, -, hs⟩ a k h hno; rw [hs] at h; exact absurd h hno
    · rintro - - - evm ⟨-, -, -, -, -, hs⟩ a k h hno; rw [hs] at h; exact absurd h hno
    · rintro - - - evm s - - ⟨-, -, -, -, -, hs⟩
      exact touch_in_range (mod_lt_N _) htarget (by rw [hs])


theorem pinned_code_size : CODE.size = CODE_SIZE := size_CODE

end Eip2935BlockHashVerify.Proofs.Eip2935BlockHash
