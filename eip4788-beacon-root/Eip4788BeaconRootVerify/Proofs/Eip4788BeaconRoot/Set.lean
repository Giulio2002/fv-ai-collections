import Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Get

/-!
# F-1 at every gas

`set_exact` says how a write ends for every message, state and gas. There are four ranges of gas:

1. the frame does not reach the end of the first SSTORE, and nothing is written;
2. it does, but the call is static, and nothing is written;
3. it writes the timestamp and runs out of gas before the root is written;
4. it writes the pair.

Range 3 leaves half a pair in the frame. Only the rollback of a failed message removes it, so the
code relies on that rollback for the invariant I-2.
-/

namespace Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Set

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State (TransactionState)
open Eip4788BeaconRootVerify.Evm
open Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Rules
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Get

/-! ## The price of a write -/

/-- The price of an SSTORE of `new` at `slot` by the account `own`. -/
def storePrice (own : Address) (state : TransactionState) (sub : Substate) (slot new : U256) :
    Nat :=
  sstoreTotalCost TARGET_FORK (state.getStorageOriginal own slot.toBeBytes)
    (state.getStorage own slot.toBeBytes) new
    (AccessKind.of slot.toBeBytes (sub.accessedStorageKeys.getD own ∅))

/-- The price of an SSTORE in plain numbers: 2,100 for a cold slot, and 20,000, 2,900 or 100 for the
write. -/
theorem storePrice_eq (own : Address) (state : TransactionState) (sub : Substate) (slot new : U256)
    [Decidable (Accessed sub own slot.toBeBytes)] :
    storePrice own state sub slot new =
      (if Accessed sub own slot.toBeBytes then 0 else 2100) +
        if state.getStorageOriginal own slot.toBeBytes = state.getStorage own slot.toBeBytes ∧
            state.getStorage own slot.toBeBytes ≠ new then
          if state.getStorageOriginal own slot.toBeBytes = 0 then 20000 else 2900
        else 100 := by
  have h1 : ¬TARGET_FORK ≥ .glamsterdam := by decide
  have h2 : TARGET_FORK ≥ .istanbul := by decide
  rw [storePrice, sstoreTotalCost_of_lt (by decide), sstoreCost_eq, ite_eq_right h1,
    ite_eq_left h2, accessKind_eq, show sstoreResetCost TARGET_FORK = 2900 by decide,
    show sstoreReadCost TARGET_FORK = 100 by decide]
  by_cases h : Accessed sub own slot.toBeBytes <;> simp [h, COLD_STORAGE_ACCESS, STORAGE_SET]

theorem storePrice_le (own : Address) (state : TransactionState) (sub : Substate)
    (slot new : U256) : storePrice own state sub slot new ≤ 22100 := by
  classical
  rw [storePrice_eq]
  split <;> split <;> (try split) <;> omega

/-! ## SSTORE at every gas -/

section
variable {code : ByteArray} {msg : Message TARGET_FORK} {pc gas : Nat} {memory : ByteArray}
  {state : TransactionState} {sub : Substate} {returnData : ByteArray}

/-- SSTORE at every gas, static or not.

By EIP-2200 it needs more than 2,300 gas, whatever its price. The frame halts out of gas before the
access of the slot when it holds no more than that, and after it when it cannot pay the price. The
check for a static call comes after the charge. -/
theorem sstore_all {key new : U256} {rest : List U256} {Q : Evm TARGET_FORK Nat → Prop}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x55)
    (hacc : (state.getAccountOptional msg.currentTarget).isSome = true)
    (bad : gas < max (storePrice msg.currentTarget state sub key new) 2301 → ∀ st ss,
      (st = state ∧ ss = sub) ∨
        (st = state.recordStorageRead msg.currentTarget key.toBeBytes ∧
          ss = touch msg.currentTarget sub key) →
      ∀ evm : Evm TARGET_FORK Nat, Faulted .outOfGas st ss evm → Q evm)
    (static : max (storePrice msg.currentTarget state sub key new) 2301 ≤ gas →
      msg.isStatic = true → ∀ evm : Evm TARGET_FORK Nat,
        Faulted .writeInStaticContext (state.recordStorageRead msg.currentTarget key.toBeBytes)
          (touch msg.currentTarget sub key) evm → Q evm)
    (next : max (storePrice msg.currentTarget state sub key new) 2301 ≤ gas →
      msg.isStatic = false → ∀ state' refund,
        (state.recordStorageRead msg.currentTarget key.toBeBytes).setStorage msg.currentTarget
          key.toBeBytes new = .ok state' →
        Spec TARGET_FORK (At code msg (pc + 1) rest memory
          (gas - storePrice msg.currentTarget state sub key new) state'
          { touch msg.currentTarget sub key with refundCounter := refund } returnData) Q) :
    Spec TARGET_FORK (At code msg pc (key :: new :: rest) memory gas state sub returnData) Q := by
  have hglam : TARGET_FORK < .glamsterdam := by decide
  have hist : Fork.istanbul ≤ TARGET_FORK := by decide
  have hpre : ¬TARGET_FORK ≥ .glamsterdam := Nat.not_le_of_lt hglam
  have hfork : Fork.berlin ≤ TARGET_FORK := by decide
  rcases Nat.lt_or_ge 2300 gas with above | stipend
  · rcases Nat.lt_or_ge gas (storePrice msg.currentTarget state sub key new) with short | enough
    · exact Spec.consequence (price_short_of_sstore hfork hglam hlt hbyte rfl above short)
        (fun _ h => h) (bad (by omega) _ _ (.inr ⟨rfl, rfl⟩))
    · have both : max (storePrice msg.currentTarget state sub key new) 2301 ≤ gas := by omega
      rcases hs : msg.isStatic with _ | _
      · obtain ⟨state', hset⟩ := EthLib.Execution.State.TransactionState.exists_setStorage
          (tx := state.recordStorageRead msg.currentTarget key.toBeBytes)
          (address := msg.currentTarget) key.toBeBytes new hacc
        exact Spec.seq (sstore hfork hlt hbyte hs rfl above enough hset)
          (next both hs state' _ hset)
      · -- The static check comes after the charge.
        refine Spec.consequence ?_ (fun _ h => h) (static both hs)
        refine At.rule hlt hbyte (ofByte_of_decode (op := .sstore) rfl (Fork.frontier_le _))
          instruction_sstore ?_
        rintro evm ⟨-, -, hm, -, hst, -, hg, -, -, -, hst', hss, -⟩
        subst hm hg hst' hss
        have hstack : evm.stack = ⟨key :: new :: rest, hst ▸ evm.stack.property⟩ :=
          Subtype.ext hst
        simp only [storePrice, sstoreTotalCost_of_lt hglam] at enough
        simp [sstoreStep, popWord, hstack, Stack.pop, bind, Except.bind, pure, Except.pure,
          hpre, hist, GasMeter.gasLeft, Nat.not_le.mpr (show CALL_STIPEND < evm.gas from above),
          accessStorageKey, hfork, recordStorageRead, keepReads, refillStateGas, GasMeter.refill,
          chargeGas, GasMeter.charge, Nat.not_lt.mpr enough, chargeStateGas,
          GasMeter.chargeState, sstoreStateGas_eq, hs, throw, throwThe, MonadExceptOf.throw,
          EvmError.aborts, exceptionalHalt, GasMeter.exhaust, Faulted]
  · refine Spec.consequence (Logic.At.fault (e := .outOfGas) rfl ?_) (fun _ h => h)
      (bad (by omega) _ _ (.inl ⟨rfl, rfl⟩))
    intro evm hat
    obtain ⟨hcode, -, hm, hpc, hst, -, hg, -, -, -, -, hss, -⟩ := hat
    subst hcode hpc hm hss
    have hstack : evm.stack = ⟨key :: new :: rest, hst ▸ evm.stack.property⟩ := Subtype.ext hst
    rw [step_of_instruction hlt (by
      rw [hbyte]
      exact ofByte_of_decode (op := .sstore) rfl (Fork.frontier_le _)) instruction_sstore]
    have : evm.gas ≤ CALL_STIPEND := by rw [hg]; exact stipend
    simp [sstoreStep, popWord, hstack, Stack.pop, bind, Except.bind, pure, Except.pure, hpre,
      hist, GasMeter.gasLeft, this, throw, throwThe, MonadExceptOf.throw]

end

/-! ## How a write ends -/

/-- `post` is `pre` with the words `store` in the storage of `own`, and with no other change.

Every other account, its storage, all code and all transient storage stay the same. -/
def Writes (own : Address) (store : Store) (pre post : TransactionState) : Prop :=
  WritesStorage own store pre post ∧
    ∀ address key, post.getTransientStorage address key = pre.getTransientStorage address key

/-- The storage between the two SSTOREs: the timestamp is new, the root beside it is the old one. -/
def halfPair (time : U256) (store : Store) : Store := fun slot =>
  if slot = tsSlot (ringIndex time) then time else store slot

/-- The price of the first SSTORE, which stores the timestamp. -/
def firstPrice (own : Address) (msg : Message TARGET_FORK) (state : TransactionState)
    (sub : Substate) : Nat :=
  storePrice own state sub (tsSlot (ringIndex msg.blockEnv.timestamp)) msg.blockEnv.timestamp

/-- The price of the second SSTORE, which stores the root. The first one does not change it. -/
def secondPrice (own : Address) (msg : Message TARGET_FORK) (state : TransactionState)
    (sub : Substate) : Nat :=
  storePrice own state sub (rootSlot (ringIndex msg.blockEnv.timestamp)) (calldataHead msg.calldata)

/-- How a write ends with `gas` gas, when its two SSTOREs cost `first` and `second`.

The write uses `51 + first + second` gas. It needs `51 + first + max second 2301`, since an SSTORE
needs more than 2,300 gas whatever its price (EIP-2200). -/
def WriteEnds (own : Address) (msg : Message TARGET_FORK) (state : TransactionState)
    (sub : Substate) (gas first second : Nat) (evm : Evm TARGET_FORK Nat) : Prop :=
  evm.output = .empty ∧ Silent sub evm ∧ KeysIn own sub evm.substate ∧
    if gas < 37 + max first 2301 then
      evm.error = some .outOfGas ∧ evm.gas = 0 ∧ TransactionState.ReadsAs evm.state state
    else if msg.isStatic = true then
      evm.error = some .writeInStaticContext ∧ evm.gas = 0 ∧
        TransactionState.ReadsAs evm.state state
    else if gas < 51 + first + max second 2301 then
      evm.error = some .outOfGas ∧ evm.gas = 0 ∧
        Writes own (halfPair msg.blockEnv.timestamp (storageOf state own)) state evm.state
    else
      evm.error = none ∧ evm.gas = gas - (51 + first + second) ∧
        Writes own (setPair msg.blockEnv.timestamp (calldataHead msg.calldata)
          (storageOf state own)) state evm.state

variable {msg : Message TARGET_FORK} {gas : Nat} {state st : TransactionState} {sub ss : Substate}
  {own : Address}

/-- One slot of `own` is written, and nothing else changes. -/
theorem write_slot {slot new : U256} {after : TransactionState}
    (h : (st.recordStorageRead own slot.toBeBytes).setStorage own slot.toBeBytes new = .ok after) :
    Writes own (fun s => if s = slot then new else storageOf st own s) st after := by
  refine ⟨⟨fun s => ?_, fun o k hne => ?_, fun o => ?_, fun c => ?_⟩, fun a k => ?_⟩
  · by_cases e : s = slot
    · subst e
      simp only [ite_true]
      exact EthLib.Execution.State.TransactionState.getStorage_setStorage_self h
    · simp only [e, ite_false]
      exact (EthLib.Execution.State.TransactionState.getStorage_setStorage_of_ne h
        (.inr fun e' => e (U256.toBeBytes_inj e'))).trans rfl
  · exact (EthLib.Execution.State.TransactionState.getStorage_setStorage_of_ne h
      (.inl hne)).trans rfl
  · exact (EthLib.Execution.State.TransactionState.getAccountOptional_setStorage h).trans rfl
  · exact (EthLib.Execution.State.TransactionState.getCode_setStorage h c).trans rfl
  · exact (EthLib.Execution.State.TransactionState.getTransientStorage_setStorage h a k).trans rfl

/-- A write of one slot does not change the price of a write to another slot. -/
theorem storePrice_after {slot other new word : U256} {after : TransactionState} {refund : Int}
    (hne : other ≠ slot)
    (h : (st.recordStorageRead own slot.toBeBytes).setStorage own slot.toBeBytes new = .ok after) :
    storePrice own after { touch own ss slot with refundCounter := refund } other word =
      storePrice own st ss other word := by
  have h1 : after.getStorageOriginal own other.toBeBytes =
      st.getStorageOriginal own other.toBeBytes := by
    rw [EthLib.Execution.State.TransactionState.getStorageOriginal_setStorage h]
    rfl
  have h2 : after.getStorage own other.toBeBytes = st.getStorage own other.toBeBytes :=
    (EthLib.Execution.State.TransactionState.getStorage_setStorage_of_ne h
      (.inr fun e => hne (U256.toBeBytes_inj e))).trans rfl
  simp only [storePrice, h1, h2]
  rw [accessKind_touch hne]

/-- From 0x57, after the first SSTORE. The frame paid `p` before. -/
theorem set_tail {p first second : Nat} (hown : msg.currentTarget = own)
    (hs : msg.isStatic = false) (hp : p = 37 + first)
    (h1 : 37 + max first 2301 ≤ gas) (hacc : (st.getAccountOptional own).isSome = true)
    (hprice : storePrice own st ss (rootSlot (ringIndex msg.blockEnv.timestamp))
      (calldataHead msg.calldata) = second)
    (hk : KeysIn own sub ss)
    (quiet : ss.logs = sub.logs ∧ ss.simulatedLogs = sub.simulatedLogs ∧
      ss.accountsToDelete = sub.accountsToDelete ∧ ss.touchedAccounts = sub.touchedAccounts)
    (half : Writes own (halfPair msg.blockEnv.timestamp (storageOf state own)) state st) :
    Spec TARGET_FORK
      (At CODE msg 87 [tsSlot (ringIndex msg.blockEnv.timestamp)] .empty (gas - p) st ss .empty)
      (WriteEnds own msg state sub gas first second) := by
  have hfork : Fork.fusaka ≤ TARGET_FORK := by decide
  have notFirst : ¬gas < 37 + max first 2301 := by omega
  have notStatic : ¬msg.isStatic = true := by simp [hs]
  -- Any halt out of gas from here on leaves half a pair.
  have bad : ∀ {ss' : Substate} {st' : TransactionState},
      KeysIn own sub ss' → (ss'.logs = sub.logs ∧ ss'.simulatedLogs = sub.simulatedLogs ∧
        ss'.accountsToDelete = sub.accountsToDelete ∧ ss'.touchedAccounts = sub.touchedAccounts) →
      TransactionState.ReadsAs st' st →
      gas < 51 + first + max second 2301 → ∀ evm, Faulted .outOfGas st' ss' evm →
        WriteEnds own msg state sub gas first second evm := by
    intro ss' st' hk' quiet' reads short evm hf
    obtain ⟨-, he, ho, h0, hst, hss⟩ := hf
    refine ⟨ho, by rw [Silent, hss]; exact quiet', hss ▸ hk', ?_⟩
    rw [ite_eq_right notFirst, ite_eq_right notStatic, ite_eq_left short]
    refine ⟨he, h0, ⟨fun slot => ?_, fun o k hne => ?_, fun o => ?_, fun c => ?_⟩, fun a k => ?_⟩
    · rw [hst]; exact ((reads.1 own (by simp)).2.1 _).trans (half.1.1 slot)
    · rw [hst]; exact ((reads.1 o (by simp)).2.1 _).trans (half.1.2.1 o k hne)
    · rw [hst]; exact (reads.1 o (by simp)).1.trans (half.1.2.2.1 o)
    · rw [hst]; exact (reads.2 c).trans (half.1.2.2.2 c)
    · rw [hst]; exact ((reads.1 a (by simp)).2.2 k).trans (half.2 a k)
  tick (bad hk quiet (.refl _)) 2 -- PUSH0
  tick (bad hk quiet (.refl _)) 3 -- CALLDATALOAD
  tick (bad hk quiet (.refl _)) 3 -- SWAP1
  tick (bad hk quiet (.refl _)) 3 -- PUSH3
  tick (bad hk quiet (.refl _)) 3 -- ADD
  rw [add_ring]
  have hT : loadWord msg.calldata 0 32 = calldataHead msg.calldata := rfl
  have hk2 : KeysIn own sub (touch own ss (rootSlot (ringIndex msg.blockEnv.timestamp))) :=
    hk.touch (rootSlot_le _)
  subst hown
  -- The second SSTORE, at 0x5f.
  refine sstore_all (by code_fact) (by code_fact) hacc ?_ ?_ ?_ <;> rw [hT, hprice]
  · rintro short st' ss' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact bad hk quiet (.refl _) (by omega)
    · exact bad hk2 quiet ((TransactionState.ReadsAs.refl _).recordStorageRead _ _) (by omega)
  · intro _ h; rw [hs] at h; cases h
  intro enough _ s2 refund2 set2
  -- STOP, at 0x60.
  refine Spec.consequence (stop (by code_fact) (by code_fact)) (fun _ h => h) ?_
  rintro evm ⟨-, he, ho, hg, hst, hss⟩
  have w := write_slot set2
  refine ⟨ho, by rw [Silent, hss]; exact quiet, by rw [hss]; exact hk2.congr rfl, ?_⟩
  rw [ite_eq_right notFirst, ite_eq_right notStatic, ite_eq_right (by omega)]
  refine ⟨by simpa using he, by rw [hg]; omega, ?_⟩
  rw [hst]
  refine ⟨⟨fun slot => ?_, fun o k hne => (w.1.2.1 o k hne).trans (half.1.2.1 o k hne),
    fun o => (w.1.2.2.1 o).trans (half.1.2.2.1 o),
    fun c => (w.1.2.2.2 c).trans (half.1.2.2.2 c)⟩, fun a k => (w.2 a k).trans (half.2 a k)⟩
  rw [w.1.1 slot]
  dsimp only
  rw [half.1.1 slot]
  simp only [setPair, halfPair]
  by_cases e : slot = tsSlot (ringIndex msg.blockEnv.timestamp)
  · subst e
    simp only [(rootSlot_ne_tsSlot _).symm, ite_true, ite_false]
  · simp only [e, ite_false]

/-- **F-1 at every gas**, from the first byte, for any account `own` that runs the code. -/
theorem set_exact (hown : msg.currentTarget = own) (hcaller : msg.caller = SYSTEM_ADDRESS)
    (hacc : (state.getAccountOptional own).isSome = true) :
    Spec TARGET_FORK (Start msg gas state sub)
      (WriteEnds own msg state sub gas (firstPrice own msg state sub)
        (secondPrice own msg state sub)) := by
  have hfork : Fork.fusaka ≤ TARGET_FORK := by decide
  obtain ⟨p, hp⟩ : ∃ p, p = 0 := ⟨_, rfl⟩
  have start : Start msg gas state sub = At CODE msg 0 [] .empty (gas - p) state sub .empty := by
    rw [hp]; rfl
  rw [start]
  generalize hfirst : firstPrice own msg state sub = first
  generalize hsecond : secondPrice own msg state sub = second
  have hk1 : KeysIn own sub (touch own sub (tsSlot (ringIndex msg.blockEnv.timestamp))) :=
    (KeysIn.refl _ _).touch (tsSlot_le _)
  -- Any halt out of gas up to the first SSTORE leaves the state as it was.
  have bad : ∀ {ss' : Substate} {st' : TransactionState},
      KeysIn own sub ss' → (ss'.logs = sub.logs ∧ ss'.simulatedLogs = sub.simulatedLogs ∧
        ss'.accountsToDelete = sub.accountsToDelete ∧ ss'.touchedAccounts = sub.touchedAccounts) →
      TransactionState.ReadsAs st' state →
      gas < 37 + max first 2301 → ∀ evm, Faulted .outOfGas st' ss' evm →
        WriteEnds own msg state sub gas first second evm := by
    intro ss' st' hk' quiet' reads short evm hf
    obtain ⟨-, he, ho, h0, hst, hss⟩ := hf
    refine ⟨ho, by rw [Silent, hss]; exact quiet', hss ▸ hk', ?_⟩
    rw [ite_eq_left short]
    exact ⟨he, h0, hst ▸ reads⟩
  have bad0 := bad (.refl _ _) ⟨rfl, rfl, rfl, rfl⟩ (.refl _)
  tick bad0 2 -- CALLER
  tick bad0 3 -- PUSH20
  tick bad0 3 -- EQ
  rw [hcaller, equal_system_self]
  tick bad0 3 -- PUSH1
  tick bad0 10 -- JUMPI
  tick bad0 1 -- JUMPDEST
  tick bad0 3 -- PUSH3
  tick bad0 2 -- TIMESTAMP
  tick bad0 5 -- MOD
  tick bad0 2 -- TIMESTAMP
  tick bad0 3 -- DUP2
  rw [mod_ring]
  subst hown
  -- The first SSTORE, at 0x56.
  refine sstore_all (by code_fact) (by code_fact) hacc ?_ ?_ ?_ <;>
    rw [show storePrice msg.currentTarget state sub _ _ = first from hfirst]
  · rintro short st' ss' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact bad0 (by omega)
    · exact bad hk1 ⟨rfl, rfl, rfl, rfl⟩
        ((TransactionState.ReadsAs.refl _).recordStorageRead _ _) (by omega)
  · intro enough hs evm hf
    obtain ⟨-, he, ho, h0, hst, hss⟩ := hf
    refine ⟨ho, by rw [Silent, hss]; exact ⟨rfl, rfl, rfl, rfl⟩, by rw [hss]; exact hk1, ?_⟩
    rw [ite_eq_right (by omega), ite_eq_left hs]
    exact ⟨he, h0, by rw [hst]; exact (TransactionState.ReadsAs.refl _).recordStorageRead _ _⟩
  intro enough hs s1 refund1 set1
  have w := write_slot set1
  rw [Nat.sub_sub]
  exact set_tail rfl hs (by omega) (by omega) (by rw [w.1.2.2.1]; exact hacc)
    ((storePrice_after (rootSlot_ne_tsSlot _) set1).trans hsecond) (hk1.congr rfl)
    ⟨rfl, rfl, rfl, rfl⟩ w

/-! ## The obligations -/

/-- The deployed contract has an account, so SSTORE can write. -/
theorem account_isSome {address : Address} (h : HoldsCode address CODE state) :
    (state.getAccountOptional address).isSome = true := by
  rcases e : state.getAccountOptional address with _ | a
  · refine absurd ?_ codeHyp.hash_ne
    rw [← h.1, EthLib.Execution.State.TransactionState.getAccount, e]
    rfl
  · rfl

/-- Every way a write can end, at every gas. An out-of-gas frame may hold half a pair. -/
def SetPost (msg : Message TARGET_FORK) (gas : Nat) (state : TransactionState) (sub : Substate)
    (evm : Evm TARGET_FORK Nat) : Prop :=
  evm.output = .empty ∧ KeysIn DEPLOYED_ADDRESS sub evm.substate ∧
    ((evm.error = none ∧ msg.isStatic = false ∧
        StoresPair msg.blockEnv.timestamp (calldataHead msg.calldata) state evm.state ∧
        Silent sub evm) ∨
      (evm.error = some .outOfGas ∧ gas < 44251) ∨
      (evm.error = some .writeInStaticContext ∧ msg.isStatic = true))

/-- `set_exact` without its prices, for the contract itself. -/
theorem set_frame (ht : msg.currentTarget = DEPLOYED_ADDRESS) (hcaller : msg.caller = SYSTEM_ADDRESS)
    (hacc : (state.getAccountOptional DEPLOYED_ADDRESS).isSome = true) :
    Spec TARGET_FORK (Start msg gas state sub) (SetPost msg gas state sub) := by
  refine Spec.consequence (set_exact ht hcaller hacc) (fun _ h => h) ?_
  rintro evm ⟨ho, silent, keys, h⟩
  refine ⟨ho, keys, ?_⟩
  have h1 : firstPrice DEPLOYED_ADDRESS msg state sub ≤ 22100 := storePrice_le _ _ _ _ _
  have h2 : secondPrice DEPLOYED_ADDRESS msg state sub ≤ 22100 := storePrice_le _ _ _ _ _
  split at h
  · exact .inr (.inl ⟨h.1, by omega⟩)
  split at h
  · rename_i hs
    exact .inr (.inr ⟨h.1, hs⟩)
  split at h
  · exact .inr (.inl ⟨h.1, by omega⟩)
  · rename_i hs _
    exact .inl ⟨h.1, by simpa using hs, h.2.2, silent⟩

theorem p_f1_set : f1_set := by
  refine ⟨44251, by decide, ?_⟩
  rintro msg gas state sub ht hc hs - hcode hmin -
  refine Spec.consequence (set_frame ht hc (account_isSome hcode)) (fun _ h => h) ?_
  rintro evm ⟨ho, -, h⟩
  rcases h with ⟨he, -, h1, h2⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · exact ⟨⟨he, ho⟩, h1, h2⟩
  · omega
  · rw [hs] at h; cases h

theorem p_i5_slot_range : i5_slot_range := by
  refine ⟨fun i j hi hj => tsSlot_ne_rootSlot hi hj, ?_⟩
  intro msg gas state sub ht hs hcode
  by_cases hc : msg.caller = SYSTEM_ADDRESS
  · exact Spec.consequence (set_frame ht hc (account_isSome hcode)) (fun _ h => h) fun evm h => h.2.1
  · exact Spec.consequence (get_frame ht hc) (fun _ h => h) fun evm h => h.2.1

end Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Set
