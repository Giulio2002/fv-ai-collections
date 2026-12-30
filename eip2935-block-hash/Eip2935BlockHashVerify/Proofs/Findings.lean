import Eip2935BlockHashVerify.Proofs.System

set_option autoImplicit false

namespace Eip2935BlockHashVerify.Proofs.Findings
open EthLib.Base (Fork U256 Address Bytes32 Hash32)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.State.TransactionState (getStorage_incorporateTxIntoBlock
  getAccount_ofBlock_incorporateTxIntoBlock getAccountOptional_ofBlock_incorporateTxIntoBlock
  getCode_incorporateTxIntoBlock readsAs_restoreTxState)
open EthLib.Execution.Blocks (systemCall SYSTEM_TRANSACTION_GAS)
open EthLib.Execution.Blocks.SystemContract (systemCall_of_spec)
open EthLib.Execution.Transactions (Included Transaction TransactionAll TransactionApart
  TransactionOutput processTransaction)
open GasCosts
open Eip2935BlockHashVerify.Evm
open Eip2935BlockHashVerify.Code.Eip2935BlockHash
open Eip2935BlockHashVerify.Spec.Eip2935BlockHash hiding Ends
open Eip2935BlockHashVerify.Spec.System

open Eip2935BlockHashVerify.Proofs.Eip2935BlockHash Eip2935BlockHashVerify.Proofs.System

variable {hashOf : Nat → Hash32} {m b : Nat} {start : U256 → U256} {block : BlockState}
  {msg : Message TARGET_FORK} {state : TransactionState} {sub : Substate} {gas : Nat}

/-! ### A read of a block that the history never submitted -/

/-- A read of a block of the window that no submission covers succeeds, and returns the word that
was in the slot before the history: zero in a new contract (Q-1), a stale hash after a gap. -/
theorem read_of_unsubmitted (hist : History hashOf m start b block)
    (hread : ReadInBlock b block msg state) (hacc : Accepted b msg.calldata)
    (hlt : queried msg.calldata < m) (hg : READ_GAS ≤ gas) (hg' : gas < 2 ^ 256) :
    Eip2935BlockHashVerify.Spec.Eip2935BlockHash.Ends msg state sub gas
      (ReturnsWord (start (slotOf (queried msg.calldata)))) := by
  obtain ⟨hframe, hshow, hc, hnum, h1⟩ := hread
  subst hnum
  refine Spec.consequence (f2_accepted_returns msg state sub gas hframe h1 hc hacc hg hg')
    (fun _ h => h) ?_
  intro evm h
  rw [answer, hshow.2, (i2_ring_buffer hashOf m start _ block hist).2,
    ring_of_unsubmitted] at h
  · exact h
  · intro j hj hjb same
    obtain ⟨-, low, high⟩ := hacc
    rw [slotOf_eq_iff] at same
    unfold N at *
    omega

/-! ### What the slots hold when calls are missing, or were never made -/

/-- In a contract that started empty, and with every submission since, each answer is the hash of
the block asked for, or zero for a block from before the first submission. So no answer is stale,
even without the condition `m ≤ n`. -/
theorem fresh_contract_answers (hist : History hashOf m (fun _ => 0) b block)
    (hread : ReadInBlock b block msg state) :
    Eip2935BlockHashVerify.Spec.Eip2935BlockHash.Ends msg state sub gas fun evm =>
      evm.error = none →
        evm.output = if m ≤ queried msg.calldata then hashBytes (hashOf (queried msg.calldata))
          else wordBytes 0 := by
  obtain ⟨hframe, hshow, hc, hnum, h1⟩ := hread
  subst hnum
  refine Spec.consequence (f2_read_sound msg state sub gas hframe h1 hc) (fun _ h => h) ?_
  intro evm h herr
  obtain ⟨hacc, hout⟩ := h.1 herr
  rw [hout]
  split
  · exact answer_of_history hist hshow h1 ‹_› hacc
  · rw [answer, hshow.2, (i2_ring_buffer hashOf m _ _ block hist).2, ring_of_unsubmitted]
    intro j hj hjb same
    obtain ⟨-, low, high⟩ := hacc
    rw [slotOf_eq_iff] at same
    unfold N at *
    omega

/-- The slot of a submitted block `n` holds the hash of the newest submitted block with the same
remainder, which is `n` itself exactly as long as `b ≤ n + 8191`. -/
theorem slot_holds_newest (hist : History hashOf m start b block) {n : Nat} (hm : m ≤ n)
    (hn : n < b) :
    contractStorage (.ofBlock block) (slotOf n) =
      U256.fromBeBytes (hashOf (n + (b - 1 - n) / 8191 * 8191)) := by
  have hdiv := Nat.div_add_mod (b - 1 - n) 8191
  have hmod := Nat.mod_lt (b - 1 - n) (show 0 < 8191 by decide)
  have same : slotOf n = slotOf (n + (b - 1 - n) / 8191 * 8191) := by
    rw [slotOf_eq_iff]; unfold N; omega
  rw [(i2_ring_buffer hashOf m start b block hist).2, same]
  refine ring_of_latest hashOf start (by omega) (by omega) fun j hj hjb e => ?_
  rw [slotOf_eq_iff] at e
  unfold N at e
  omega

/-- One missed call. Blocks up to `q` made their calls, block `q + 1` did not, and every block from
`q + 2` to `b` did. While block `q` is in the window, a read of it returns the hash of block
`q - 8191`. -/
theorem missed_call {q : Nat} {before after : BlockState} (hold : m + 8191 ≤ q)
    (hist : History hashOf m start q before)
    (hist' : History hashOf (q + 1) (contractStorage (.ofBlock before)) b after)
    (hread : ReadInBlock b after msg state) (hacc : Accepted b msg.calldata)
    (hq : queried msg.calldata = q) (hg : READ_GAS ≤ gas) (hg' : gas < 2 ^ 256) :
    Eip2935BlockHashVerify.Spec.Eip2935BlockHash.Ends msg state sub gas fun evm =>
      evm.error = none ∧ evm.output = hashBytes (hashOf (q - 8191)) := by
  refine Spec.consequence (read_of_unsubmitted hist' hread hacc (by omega) hg hg')
    (fun _ h => h) ?_
  rintro evm ⟨herr, hout⟩
  refine ⟨herr, ?_⟩
  have same : slotOf q = slotOf (q - 8191) := by rw [slotOf_eq_iff]; unfold N; omega
  rw [hout, hq, same, slot_holds_newest hist (by omega) (by omega),
    show (q - 1 - (q - 8191)) / 8191 = 0 by omega, Nat.zero_mul, Nat.add_zero, (hashBytes_spec _).2]

/-! ### I-3 as the docs write it -/

/-- A run ends in one way, so two claims about its end hold together. -/
theorem ends_together {P Q : Evm TARGET_FORK Nat → Prop}
    (h1 : Eip2935BlockHashVerify.Spec.Eip2935BlockHash.Ends msg state sub gas P)
    (h2 : Eip2935BlockHashVerify.Spec.Eip2935BlockHash.Ends msg state sub gas Q) :
    ∃ evm, P evm ∧ Q evm := by
  obtain ⟨s1, r1, p⟩ := Spec.runFrame h1 (bound := gas) (runChild := processRunner TARGET_FORK gas)
    (evm := startFrame msg state sub gas) rfl (Nat.le_refl _)
  obtain ⟨s2, r2, q⟩ := Spec.runFrame h2 (bound := gas) (runChild := processRunner TARGET_FORK gas)
    (evm := startFrame msg state sub gas) rfl (Nat.le_refl _)
  obtain rfl : s1 = s2 := Except.ok.inj (r1.symm.trans r2)
  exact ⟨s1, p, q⟩

/-- Block 8193 starts without its system call. Blocks 2 to 8192 made theirs. A read of block 8192
then succeeds, and returns the hash of block 1. -/
theorem i3_as_written_is_false :
    -- I-3 read literally: "with `n` in range", without the `m ≤ n` that I-2 has in its conclusion.
    ¬(∀ (hashOf : Nat → Hash32) (m : Nat) (start : U256 → U256) (b : Nat) (block : BlockState)
    (msg : Message TARGET_FORK) (state : TransactionState) (sub : Substate) (gas stale : Nat),
    History hashOf m start b block → ReadInBlock b block msg state →
    Accepted b msg.calldata →
    stale + N = queried msg.calldata ∨ stale = queried msg.calldata + N →
    hashOf stale ≠ hashOf (queried msg.calldata) →
    Eip2935BlockHashVerify.Spec.Eip2935BlockHash.Ends msg state sub gas
      fun evm => evm.error = none → evm.output ≠ hashBytes (hashOf stale)) := by
  intro h
  let hashOf : Nat → Hash32 := fun n => U256.toBeBytes (BitVec.ofNat 256 n)
  -- The submissions of the hashes of blocks 1 to 8191.
  obtain ⟨block1, hist1⟩ := i2_not_vacuous.2.1 hashOf 1 8192 deployedBlock
    deployedBlock_deployed (by decide) (by decide)
  obtain ⟨hdep, hring⟩ := i2_ring_buffer hashOf 1 _ 8192 block1 hist1
  -- Block 8193: the premise of I-2 holds from `m = 8193`.
  have hist2 : History hashOf 8193 (contractStorage (.ofBlock block1)) 8193 block1 :=
    .start hdep fun _ => rfl
  obtain ⟨msg, state, hread, hdata⟩ := i2_not_vacuous.2.2 8193 block1 (queryBytes 8192) hdep
    (by decide) (by decide) (by rw [(queryBytes_spec (by decide)).1]; decide)
  have hq : queried msg.calldata = 8192 := by rw [hdata]; exact (queryBytes_spec (by decide)).2
  have hacc : Accepted 8193 msg.calldata := by
    rw [hdata, accepted_queryBytes (by decide) (by decide)]; decide
  -- The slot of block 8192 still holds the hash of block 1.
  have hold : contractStorage (.ofBlock block1) (slotOf 8192) = U256.fromBeBytes (hashOf 1) := by
    rw [hring, show slotOf 8192 = slotOf 1 from slotOf_eq_iff.2 (by decide)]
    refine ring_of_latest hashOf _ (by decide) (by decide) fun j hj hjb same => ?_
    rw [slotOf_eq_iff] at same
    unfold N at same
    omega
  have hne : hashOf 1 ≠ hashOf (queried msg.calldata) := by
    rw [hq]; intro e; exact absurd (U256.toBeBytes_inj e) (by decide)
  obtain ⟨evm, ⟨herr, hout⟩, hclaim⟩ := ends_together (sub := Substate.empty) (gas := READ_GAS)
    (read_of_unsubmitted hist2 hread hacc (by rw [hq]; decide) (Nat.le_refl _) (by decide))
    (h hashOf 8193 _ 8193 block1 msg state Substate.empty READ_GAS 1 hist2 hread hacc
      (.inl (by rw [hq]; rfl)) hne)
  refine hclaim herr ?_
  rw [hout, hq, hold, (hashBytes_spec _).2]

/-! ### The length of the initial fill (Q-1) -/

/-- The first submission is the hash of block `m`, in block `m + 1`. In block `b` some accepted read
asks for a block before `m` exactly up to block `m + 8190`: in every block before the first call, and
in 8190 blocks from the first call on. -/
theorem fill_length (hm : 1 ≤ m) (h1 : 1 ≤ b) (hb : b < 2 ^ 256) :
    (∃ n, n < m ∧ Accepted b (queryBytes n)) ↔ b ≤ m + 8190 := by
  constructor
  · rintro ⟨n, hn, hacc⟩
    rcases Nat.lt_or_ge n (2 ^ 256) with small | big
    · rw [accepted_queryBytes h1 small] at hacc
      unfold N at hacc; omega
    · omega
  · intro h
    refine ⟨min (m - 1) (b - 1), by omega, ?_⟩
    rw [accepted_queryBytes h1 (by omega)]
    unfold N; omega

/-! ### Exact gas -/

/-- A slot is warm exactly when the record of accessed keys has it. -/
theorem warm_iff (sub : Substate) (a : Address) (k : Bytes32) :
    AccessKind.of k (sub.accessedStorageKeys.getD a ∅) = .warm ↔ Accessed sub a k := by
  unfold AccessKind.of Accessed
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?]
  cases h : sub.accessedStorageKeys[a]? <;> simp

theorem cold_of_not_accessed {a : Address} {k : Bytes32} (h : ¬Accessed sub a k) :
    AccessKind.of k (sub.accessedStorageKeys.getD a ∅) = .cold := by
  cases hk : AccessKind.of k (sub.accessedStorageKeys.getD a ∅) with
  | cold => rfl
  | warm => exact absurd ((warm_iff sub a k).1 hk) h

theorem sloadPrice_warm {key : U256} (h : Accessed sub msg.currentTarget (U256.toBeBytes key)) :
    sloadPrice msg sub key = 100 := by
  rw [sloadPrice, (warm_iff sub _ _).2 h]; rfl

theorem sloadPrice_cold {key : U256} (h : ¬Accessed sub msg.currentTarget (U256.toBeBytes key)) :
    sloadPrice msg sub key = 2100 := by
  rw [sloadPrice, cold_of_not_accessed h]; rfl

/-- **A read that F-2 accepts** uses 225 gas on a warm slot and 2225 on a cold one. With one unit
less it fails. -/
theorem gas_read_accepted {price : Nat} (hframe : ContractFrame msg state)
    (h1 : 1 ≤ msg.blockEnv.number) (hc : msg.caller ≠ SYSTEM_ADDRESS)
    (hacc : Accepted msg.blockEnv.number msg.calldata)
    (hprice :
      Accessed sub DEPLOYED_ADDRESS (U256.toBeBytes (slotOf (queried msg.calldata))) ∧ price = 225 ∨
      ¬Accessed sub DEPLOYED_ADDRESS (U256.toBeBytes (slotOf (queried msg.calldata))) ∧
        price = 2225) :
    Eip2935BlockHashVerify.Spec.Eip2935BlockHash.Ends msg state sub gas fun evm =>
      (price ≤ gas → evm.error = none ∧ evm.gas = gas - price) ∧
      (gas < price → evm.error ≠ none ∧ evm.gas = 0) := by
  obtain ⟨hcode, htarget, -, hnum, hsize⟩ := hframe
  obtain ⟨hs32, hlow, hhigh⟩ := hacc
  have hkey : mod (loadWord msg.calldata 0 32) 8191#256 = slotOf (queried msg.calldata) :=
    slot_word _
  have hload : 125 + sloadPrice msg sub (mod (loadWord msg.calldata 0 32) 8191#256) = price := by
    rw [hkey]
    rcases hprice with ⟨hw, rfl⟩ | ⟨hw, rfl⟩
    · rw [sloadPrice_warm (by rw [htarget]; exact hw)]
    · rw [sloadPrice_cold (by rw [htarget]; exact hw)]
  simp only [queried, calldataHead, N] at hlow hhigh
  have hs := (size_word hsize).2 hs32
  have hg := (high_word (loadWord msg.calldata 0 32) h1 hnum).2 hhigh
  have ho := (old_word (n := loadWord msg.calldata 0 32) (by omega) hnum).2 (by omega)
  have hcost : readCost msg sub = price := by
    rw [← hload]; simp only [readCost, hs, hg, ho, ↓reduceIte]
  refine ends_of_at hcode (read_ends hc hnum ?_ ?_ ?_ ?_ ?_ ?_)
  · rintro evm ⟨e, -, -, he, -, hgas, -⟩ hlt
    exact ⟨fun h => by omega, fun _ => ⟨by simp [he], hgas⟩⟩
  · rintro evm ⟨e, -, -, he, -, hgas, -⟩ hlt
    exact ⟨fun h => by omega, fun _ => ⟨by simp [he], hgas⟩⟩
  · intro h; exact absurd hs h
  · intro _ h; exact absurd hg h
  · intro _ _ h; exact absurd ho h
  · rintro - - - evm s - hle ⟨-, he, -, hgas, -⟩
    rw [hload] at hle hgas
    exact ⟨fun _ => ⟨he, hgas⟩, fun h => by omega⟩

/-- **A read that F-2 rejects** uses 47 gas for a wrong size, 79 for a block that is not past, and
106 for a block that is too old. With one unit less it still fails, and uses all its gas. -/
theorem gas_read_rejected {price : Nat} (hframe : ContractFrame msg state)
    (h1 : 1 ≤ msg.blockEnv.number) (hc : msg.caller ≠ SYSTEM_ADDRESS)
    (hprice : msg.calldata.size ≠ 32 ∧ price = 47 ∨
      msg.calldata.size = 32 ∧ msg.blockEnv.number ≤ queried msg.calldata ∧ price = 79 ∨
      msg.calldata.size = 32 ∧ queried msg.calldata + 8191 < msg.blockEnv.number ∧ price = 106) :
    Eip2935BlockHashVerify.Spec.Eip2935BlockHash.Ends msg state sub gas fun evm =>
      (price ≤ gas → evm.error = some .revert ∧ evm.gas = gas - price) ∧
      (gas < price → evm.error ≠ none ∧ evm.gas = 0) := by
  obtain ⟨hcode, -, -, hnum, hsize⟩ := hframe
  have hsw := size_word hsize
  have hgw := high_word (loadWord msg.calldata 0 32) h1 hnum
  have how := fun h : (loadWord msg.calldata 0 32).toNat ≤ msg.blockEnv.number =>
    old_word (n := loadWord msg.calldata 0 32) h hnum
  simp only [queried, calldataHead] at hprice
  -- What the run needs is the price of the check that fails.
  have hcost : readCost msg sub = price := by
    unfold readCost
    split
    · rename_i hs
      rw [hsw] at hs
      split
      · rename_i hg
        rw [hgw] at hg
        split
        · rename_i ho
          rw [how (by omega)] at ho
          omega
        · omega
      · rename_i hg
        rw [hgw] at hg
        omega
    · rename_i hs
      rw [hsw] at hs
      omega
  refine ends_of_at hcode (read_ends hc hnum ?_ ?_ ?_ ?_ ?_ ?_)
  · rintro evm ⟨e, -, -, he, -, hgas, -⟩ hlt
    exact ⟨fun h => by omega, fun _ => ⟨by simp [he], hgas⟩⟩
  · rintro evm ⟨e, -, -, he, -, hgas, -⟩ hlt
    exact ⟨fun h => by omega, fun _ => ⟨by simp [he], hgas⟩⟩
  · rintro hs evm ⟨-, he, -, hgas, -⟩
    have : readCost msg sub = 47 := by simp only [readCost, hs, ↓reduceIte]
    exact ⟨fun _ => ⟨he, by omega⟩, fun _ => ⟨by simp [he], by omega⟩⟩
  · rintro hs hg evm ⟨-, he, -, hgas, -⟩
    have : readCost msg sub = 79 := by simp only [readCost, hs, hg, ↓reduceIte]
    exact ⟨fun _ => ⟨he, by omega⟩, fun _ => ⟨by simp [he], by omega⟩⟩
  · rintro hs hg ho evm ⟨-, he, -, hgas, -⟩
    have : readCost msg sub = 106 := by simp only [readCost, hs, hg, ho, ↓reduceIte]
    exact ⟨fun _ => ⟨he, by omega⟩, fun _ => ⟨by simp [he], by omega⟩⟩
  · intro hs hg ho
    have : readCost msg sub = 125 + sloadPrice msg sub (mod (loadWord msg.calldata 0 32) 8191#256) := by
      simp only [readCost, hs, hg, ho, ↓reduceIte]
    have := (sloadPrice_bounds msg sub (mod (loadWord msg.calldata 0 32) 8191#256)).1
    omega

/-- **A submission to a cold slot**, the first write of that slot in its transaction, uses 22143 gas
to fill a zero, 5043 to replace a hash, and 2243 to store the same word. It needs that much, and at
least 2344, because SSTORE fails when 2300 gas or less is left. -/
theorem gas_submit {used : Nat} (hframe : ContractFrame msg state)
    (h1 : 1 ≤ msg.blockEnv.number) (hc : msg.caller = SYSTEM_ADDRESS)
    (hstatic : msg.isStatic = false)
    (hcold : ¬Accessed sub DEPLOYED_ADDRESS (U256.toBeBytes (slotOf (msg.blockEnv.number - 1))))
    (hfirst : state.getStorageOriginal DEPLOYED_ADDRESS
        (U256.toBeBytes (slotOf (msg.blockEnv.number - 1))) =
      contractStorage state (slotOf (msg.blockEnv.number - 1)))
    (hused :
      calldataHead msg.calldata = contractStorage state (slotOf (msg.blockEnv.number - 1)) ∧
        used = 2243 ∨
      calldataHead msg.calldata ≠ contractStorage state (slotOf (msg.blockEnv.number - 1)) ∧
        contractStorage state (slotOf (msg.blockEnv.number - 1)) = 0 ∧ used = 22143 ∨
      calldataHead msg.calldata ≠ contractStorage state (slotOf (msg.blockEnv.number - 1)) ∧
        contractStorage state (slotOf (msg.blockEnv.number - 1)) ≠ 0 ∧ used = 5043) :
    Eip2935BlockHashVerify.Spec.Eip2935BlockHash.Ends msg state sub gas fun evm =>
      (used ≤ gas ∧ 2344 ≤ gas → evm.error = none ∧ evm.gas = gas - used) ∧
      (gas < used ∨ gas < 2344 → evm.error ≠ none ∧ evm.gas = 0) := by
  obtain ⟨hcode, htarget, hacc, hnum, -⟩ := hframe
  have hcost : 43 + sstorePrice msg state sub = used := by
    rw [sstorePrice, submitKey_eq h1 hnum, htarget, cold_of_not_accessed hcold,
      sstoreTotalCost_of_lt (by decide), hfirst]
    change 43 + sstoreCost TARGET_FORK (contractStorage state (slotOf (msg.blockEnv.number - 1)))
      (contractStorage state (slotOf (msg.blockEnv.number - 1))) (calldataHead msg.calldata) .cold = _
    have hreset : sstoreResetCost TARGET_FORK = 2900 := by decide
    have hread : sstoreReadCost TARGET_FORK = 100 := by decide
    rw [sstoreCost_eq, ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left rfl, hreset, hread]
    rcases hused with ⟨h, rfl⟩ | ⟨h, h0, rfl⟩ | ⟨h, h0, rfl⟩
    · rw [ite_eq_right fun e => e.2 h.symm]; rfl
    · rw [ite_eq_left ⟨rfl, Ne.symm h⟩, ite_eq_left h0]; rfl
    · rw [ite_eq_left ⟨rfl, Ne.symm h⟩, ite_eq_right h0]; rfl
  refine ends_of_at hcode (submit_ends hc hnum (fun _ => by rw [htarget]; exact hacc) ?_ ?_ ?_)
  · rintro evm ⟨e, -, -, he, -, hgas, -⟩ hlt
    exact ⟨fun h => by omega, fun _ => ⟨by simp [he], hgas⟩⟩
  · rintro evm ⟨e, -, -, he, -, hgas, -⟩ (hlt | hlt)
    · rw [hstatic] at hlt; cases hlt
    · exact ⟨fun h => by omega, fun _ => ⟨by simp [he], hgas⟩⟩
  · rintro evm state' refund - - ⟨hmin, hle, hgas⟩ ⟨-, he, -⟩
    rw [hcost] at hgas hle
    exact ⟨fun _ => ⟨he, hgas⟩, fun h => by omega⟩

/-- **A submission in a static frame** always fails, uses all its gas and changes no storage. -/
theorem static_submit_fails (hframe : ContractFrame msg state) (hc : msg.caller = SYSTEM_ADDRESS)
    (hstatic : msg.isStatic = true) :
    Eip2935BlockHashVerify.Spec.Eip2935BlockHash.Ends msg state sub gas fun evm =>
      evm.error ≠ none ∧ evm.output = .empty ∧ evm.gas = 0 ∧
        ∀ slot, contractStorage evm.state slot = contractStorage state slot := by
  obtain ⟨hcode, htarget, hacc, hnum, -⟩ := hframe
  refine ends_of_at hcode (submit_ends hc hnum (fun _ => by rw [htarget]; exact hacc) ?_ ?_ ?_)
  · rintro evm ⟨e, -, -, he, ho, hgas, hs, -⟩ -
    exact ⟨by simp [he], ho, hgas, fun _ => by rw [hs]⟩
  · rintro evm ⟨e, -, -, he, ho, hgas, hs, -⟩ -
    exact ⟨by simp [he], ho, hgas, fun _ => by rw [hs]; rfl⟩
  · intro evm state' refund _ hs
    rw [hstatic] at hs; cases hs

/-! ### Block 0, which A-2 excludes -/

/-- In block 0 the upper bound wraps to `2 ^ 256 - 1`. A read with 32 bytes of calldata then
succeeds for block 0 and for the last 8191 words, 8192 inputs in all, and for no other. -/
theorem block0_accepts (hframe : ContractFrame msg state) (hc : msg.caller ≠ SYSTEM_ADDRESS)
    (h0 : msg.blockEnv.number = 0) (hsize : msg.calldata.size = 32) (hg : 2225 ≤ gas) :
    Eip2935BlockHashVerify.Spec.Eip2935BlockHash.Ends msg state sub gas fun evm =>
      evm.error = none ↔
        (queried msg.calldata = 0 ∨ 2 ^ 256 - 8191 ≤ queried msg.calldata) := by
  obtain ⟨hcode, -, -, hnum, hs⟩ := hframe
  have hcost := readCost_bounds msg sub
  have hhi : (EthLib.Execution.Evm.sub (BitVec.ofNat 256 msg.blockEnv.number) 1#256).toNat
      = 2 ^ 256 - 1 := by rw [h0]; decide
  have hlo : (EthLib.Execution.Evm.sub (BitVec.ofNat 256 msg.blockEnv.number)
      (loadWord msg.calldata 0 32)).toNat = (2 ^ 256 - queried msg.calldata) % 2 ^ 256 := by
    rw [h0]; simp only [EthLib.Execution.Evm.sub, BitVec.toNat_sub, queried, calldataHead]
    simp
  have hq : queried msg.calldata < 2 ^ 256 := (calldataHead msg.calldata).isLt
  refine ends_of_at hcode (read_ends hc hnum ?_ ?_ ?_ ?_ ?_ ?_)
  · intro evm _ h; omega
  · intro evm _ h; omega
  · intro h; exact absurd ((size_word hs).2 hsize) h
  · intro _ h; rw [Ne, gt_word, hhi] at h
    exact absurd (by have := (loadWord msg.calldata 0 32).isLt; omega) h
  · rintro - - h evm ⟨-, he, -⟩
    rw [Ne, gt_word, hlo] at h
    refine ⟨fun e => by simp [he] at e, fun hor => absurd ?_ h⟩
    simp only [BitVec.toNat_ofNat]
    rcases hor with h' | h' <;> omega
  · rintro - - h evm s - - ⟨-, he, -⟩
    rw [gt_word, hlo] at h
    refine ⟨fun _ => ?_, fun _ => he⟩
    simp only [BitVec.toNat_ofNat] at h
    omega

/-- In block 0 a submission that succeeds writes slot 511 and no other. -/
theorem block0_submits (hframe : ContractFrame msg state) (hc : msg.caller = SYSTEM_ADDRESS)
    (h0 : msg.blockEnv.number = 0) :
    Eip2935BlockHashVerify.Spec.Eip2935BlockHash.Ends msg state sub gas fun evm =>
      evm.error = none → ∀ slot, contractStorage evm.state slot =
        if slot = 511#256 then calldataHead msg.calldata else contractStorage state slot := by
  obtain ⟨hcode, htarget, hacc, hnum, -⟩ := hframe
  have hkey : submitKey msg = 511#256 := by rw [submitKey, h0]; decide
  refine ends_of_at hcode (submit_ends hc hnum (fun _ => by rw [htarget]; exact hacc) ?_ ?_ ?_)
  · rintro evm ⟨e, -, -, he, -⟩ - h; simp [he] at h
  · rintro evm ⟨e, -, -, he, -⟩ - h; simp [he] at h
  · rintro evm state' refund hset - - ⟨-, -, -, -, hs, -⟩ - slot
    rw [hkey, htarget] at hset
    rw [hs]
    unfold contractStorage storageOf
    split
    · rename_i h; subst h
      exact TransactionState.getStorage_setStorage_self hset
    · rename_i h
      exact (TransactionState.getStorage_setStorage_of_ne hset
        (.inr fun e => h (EthLib.Base.U256.toBeBytes_inj e))).trans rfl

/-! ### The code at another account -/

/-- `read_ends` does not depend on the account, so a run of this code at any account, as after a
delegation, returns the word in that account's own slot. -/
theorem delegated_read (hcode : msg.code = CODE) (h1 : 1 ≤ msg.blockEnv.number)
    (hnum : msg.blockEnv.number < 2 ^ 256) (hsize : msg.calldata.size < 2 ^ 256)
    (hc : msg.caller ≠ SYSTEM_ADDRESS) (hacc : Accepted msg.blockEnv.number msg.calldata)
    (hg : READ_GAS ≤ gas) :
    Eip2935BlockHashVerify.Spec.Eip2935BlockHash.Ends msg state sub gas
      (ReturnsWord (storageOf state msg.currentTarget (slotOf (queried msg.calldata)))) := by
  obtain ⟨hs32, hlow, hhigh⟩ := hacc
  have hg' : 21000 ≤ gas := hg
  have hcost := readCost_bounds msg sub
  simp only [queried, calldataHead, N] at hlow hhigh
  refine ends_of_at hcode (read_ends hc hnum ?_ ?_ ?_ ?_ ?_ ?_)
  · intro evm _ h; omega
  · intro evm _ h; omega
  · intro hs; exact absurd ((size_word hsize).2 hs32) hs
  · intro _ hg; exact absurd ((high_word _ h1 hnum).2 hhigh) hg
  · intro _ _ ho; exact absurd ((old_word (by omega) hnum).2 (by omega)) ho
  · rintro - - - evm s - - ⟨-, he, hout, -⟩
    exact ⟨he, by rw [hout, slot_word]; rfl⟩

/-- For anyone but `SYSTEM_ADDRESS`, a run at any account changes nothing and emits no log. -/
theorem delegated_read_only (hcode : msg.code = CODE) (hnum : msg.blockEnv.number < 2 ^ 256)
    (hc : msg.caller ≠ SYSTEM_ADDRESS) :
    Eip2935BlockHashVerify.Spec.Eip2935BlockHash.Ends msg state sub gas (ReadOnly state sub) :=
  read_only_anywhere hcode hnum hc

/-! ### Ether -/

/-- Whoever calls, at whatever account the code runs, and however the run ends, no account and no
code changes. So the code never moves ether, and what it holds stays (Q-2). -/
theorem run_keeps_accounts (hcode : msg.code = CODE) (hnum : msg.blockEnv.number < 2 ^ 256)
    (hacc : state.accountExists msg.currentTarget = true) :
    Eip2935BlockHashVerify.Spec.Eip2935BlockHash.Ends msg state sub gas fun evm =>
      (∀ address, evm.state.getAccountOptional address = state.getAccountOptional address) ∧
        ∀ codeHash, evm.state.getCode codeHash = state.getCode codeHash := by
  by_cases hc : msg.caller = SYSTEM_ADDRESS
  · refine ends_of_at hcode (submit_ends hc hnum (fun _ => hacc) ?_ ?_ ?_)
    · rintro evm ⟨e, -, -, -, -, -, hs, -⟩ -
      rw [hs]; exact ⟨fun _ => rfl, fun _ => rfl⟩
    · rintro evm ⟨e, -, -, -, -, -, hs, -⟩ -
      rw [hs]; exact ⟨fun _ => rfl, fun _ => rfl⟩
    · rintro evm state' refund hset - - ⟨-, -, -, -, hs, -⟩
      rw [hs]
      exact ⟨fun _ => (TransactionState.getAccountOptional_setStorage hset).trans rfl,
        fun _ => (TransactionState.getCode_setStorage hset _).trans rfl⟩
  · exact Spec.consequence (read_only_anywhere hcode hnum hc) (fun _ h => h)
      fun _ h => ⟨fun a => (h.1.1 a (by simp)).1, h.1.2⟩

end Eip2935BlockHashVerify.Proofs.Findings
