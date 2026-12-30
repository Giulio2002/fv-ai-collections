import Eip4788BeaconRootVerify.Proofs.System.CodeHashes
import Eip4788BeaconRootVerify.Proofs.System.OtherCalls
import Eip4788BeaconRootVerify.Proofs.System.Transactions
import Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Floors

/-!
# A whole block, from the calls of the protocol to a read

`p_readable_in_its_block` is about every block: once the block has started, a user can read its
parent beacon block root by a transaction in that same block.

`p_whole_block` runs one concrete block from its first system call to its last, with a user
transaction in between. It meets every assumption that a theorem of this package makes about the
rest of the system, so these can all hold together.
-/

namespace Eip4788BeaconRootVerify.Proofs.System.WholeBlock

open EthLib.Base (Fork U256 Address Hash32)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (Account BlockState EMPTY_CODE_HASH TransactionState)
open EthLib.Execution.Blocks
open EthLib.Execution.Transactions
open Eip4788BeaconRootVerify.Evm
open Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.System
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Rules
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Example
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Floors (R T)
open Eip4788BeaconRootVerify.Proofs.System.Calls
open Eip4788BeaconRootVerify.Proofs.System.CodeHashes
open Eip4788BeaconRootVerify.Proofs.System.OtherCalls
open Eip4788BeaconRootVerify.Proofs.System.Transactions

/-- The storage after a call of the protocol answers a lookup of the timestamp of that call. -/
theorem lookup_setPair {t root : U256} (ht : t ≠ 0) (before : U256 → U256) :
    lookup (setPair t root before) (wordBytes t) = some root := by
  rw [lookup_eq_some_iff, calldataHead_wordBytes]
  exact ⟨size_wordBytes _, ht, setPair_tsSlot _ _ _, setPair_rootSlot _ _ _⟩

/-- **A root is readable in its own block.** (F-1, F-2)

Take a block with a timestamp other than 0. Once its two system calls have run, any lookup
transaction for that timestamp succeeds and returns the parent beacon block root of the block. -/
theorem p_readable_in_its_block (env : BlockEnvironment TARGET_FORK) (parentHash : Hash32)
    (body : BodyState) (codes : HasCodes (.ofBlock body.blockState))
    (hcode : SystemDeployed (.ofBlock body.blockState))
    (history : HistoryDeployed (.ofBlock body.blockState))
    (hpos : 1 ≤ env.number) (hnumber : env.number < 2 ^ 256) (htime : env.timestamp ≠ 0) :
    ∃ after, startSystemCalls env parentHash body = .ok after ∧ Started env body after ∧
      ∀ (included : Included) (tx : Transaction),
        LookupTransaction env after.blockState included tx env.timestamp →
        ∃ out, processTransaction env after.blockState included tx = .ok out ∧
          out.error = none ∧ out.messageOutput = rootBytes (parentRoot env) := by
  obtain ⟨after, h, started⟩ := p_block_start env parentHash body codes hcode history hpos hnumber
  refine ⟨after, h, started, fun included tx asks => ?_⟩
  rw [← wordBytes_rootWord]
  refine p_lookup_transaction (started.holds _ _ hcode) ?_ asks
  rw [funext started.stored]
  exact lookup_setPair htime _

/-! ## A concrete block -/

/-- A world with no storage and five accounts: the four system contracts of Fusaka, and a user who
has one ether. The four hashes are parameters, so that no proof has to compute them. -/
def genesisOf (own history withdrawal consolidation : Hash32) : BlockState where
  preState :=
    { accounts := (((((∅ : Std.ExtTreeMap Address Account).insert
        DEPLOYED_ADDRESS { nonce := 1, balance := 0, codeHash := own }).insert
        HISTORY_STORAGE_CONTRACT.address { nonce := 1, balance := 0, codeHash := history }).insert
        WITHDRAWAL_REQUEST_CONTRACT.address
          { nonce := 1, balance := 0, codeHash := withdrawal }).insert
        CONSOLIDATION_REQUEST_CONTRACT.address
          { nonce := 1, balance := 0, codeHash := consolidation }).insert
        USER { nonce := 0, balance := 1000000000000000000, codeHash := EMPTY_CODE_HASH }
      storage := ∅
      code := (((((∅ : Std.ExtTreeMap Hash32 ByteArray).insert own CODE).insert
        history HistoryStorage.CODE).insert
        withdrawal WithdrawalRequests.CODE).insert
        consolidation ConsolidationRequests.CODE) }
  accountWrites := ∅
  storageWrites := ∅
  codeWrites := ∅
  storageClears := ∅

/-- The world in which the four contracts were just deployed. -/
def genesis : BlockState := genesisOf (keccak256 CODE) (keccak256 HistoryStorage.CODE)
  (keccak256 WithdrawalRequests.CODE) (keccak256 ConsolidationRequests.CODE)

theorem account_genesisOf (own history withdrawal consolidation : Hash32) (address : Address) :
    (TransactionState.ofBlock (genesisOf own history withdrawal consolidation)).getAccountOptional
        address =
      if address = USER then
        some { nonce := 0, balance := 1000000000000000000, codeHash := EMPTY_CODE_HASH }
      else if address = CONSOLIDATION_REQUEST_CONTRACT.address then
        some { nonce := 1, balance := 0, codeHash := consolidation }
      else if address = WITHDRAWAL_REQUEST_CONTRACT.address then
        some { nonce := 1, balance := 0, codeHash := withdrawal }
      else if address = HISTORY_STORAGE_CONTRACT.address then
        some { nonce := 1, balance := 0, codeHash := history }
      else if address = DEPLOYED_ADDRESS then some { nonce := 1, balance := 0, codeHash := own }
      else none := by
  simp only [genesisOf, TransactionState.ofBlock, TransactionState.getAccountOptional,
    EthLib.Execution.State.State.getAccountOptional, Std.ExtTreeMap.getElem?_empty,
    Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq]
  simp only [eq_comm (a := address)]

theorem code_genesisOf {own history withdrawal consolidation : Hash32} (hash : Hash32)
    (h : hash ≠ EMPTY_CODE_HASH) :
    (TransactionState.ofBlock (genesisOf own history withdrawal consolidation)).getCode hash =
      if hash = consolidation then .ok ConsolidationRequests.CODE
      else if hash = withdrawal then .ok WithdrawalRequests.CODE
      else if hash = history then .ok HistoryStorage.CODE
      else if hash = own then .ok CODE
      else .error (.missingCode hash) := by
  simp only [genesisOf, TransactionState.ofBlock, TransactionState.getCode,
    EthLib.Execution.State.State.getCode, h, Std.ExtTreeMap.getElem?_empty,
    Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq, ite_false]
  simp only [eq_comm (a := hash)]
  by_cases h1 : consolidation = hash
  · simp [h1]
  · by_cases h2 : withdrawal = hash
    · simp [h1, h2]
    · by_cases h3 : history = hash
      · simp [h1, h2, h3]
      · by_cases h4 : own = hash <;> simp [h1, h2, h3, h4]

/-- What the concrete world holds: the four contracts with their code. -/
theorem holds_genesisOf {own history withdrawal consolidation : Hash32}
    (h1 : own ≠ EMPTY_CODE_HASH) (h2 : history ≠ EMPTY_CODE_HASH) (h3 : withdrawal ≠ EMPTY_CODE_HASH)
    (h4 : consolidation ≠ EMPTY_CODE_HASH)
    (n1 : own ≠ history) (n2 : own ≠ withdrawal) (n3 : own ≠ consolidation)
    (n4 : history ≠ withdrawal) (n5 : history ≠ consolidation) (n6 : withdrawal ≠ consolidation) :
    let world := TransactionState.ofBlock (genesisOf own history withdrawal consolidation)
    ((world.getAccount DEPLOYED_ADDRESS).codeHash = own ∧ world.getCode own = .ok CODE) ∧
    ((world.getAccount HISTORY_STORAGE_CONTRACT.address).codeHash = history ∧
      world.getCode history = .ok HistoryStorage.CODE) ∧
    ((world.getAccount WITHDRAWAL_REQUEST_CONTRACT.address).codeHash = withdrawal ∧
      world.getCode withdrawal = .ok WithdrawalRequests.CODE) ∧
    ((world.getAccount CONSOLIDATION_REQUEST_CONTRACT.address).codeHash = consolidation ∧
      world.getCode consolidation = .ok ConsolidationRequests.CODE) ∧
    HasCodes world := by
  intro world
  have code1 : world.getCode own = .ok CODE := by
    rw [code_genesisOf _ h1]; simp [n1, n2, n3]
  have code2 : world.getCode history = .ok HistoryStorage.CODE := by
    rw [code_genesisOf _ h2]; simp [n4, n5]
  have code3 : world.getCode withdrawal = .ok WithdrawalRequests.CODE := by
    rw [code_genesisOf _ h3]; simp [n6]
  have code4 : world.getCode consolidation = .ok ConsolidationRequests.CODE := by
    rw [code_genesisOf _ h4]; simp
  have empty : world.getCode EMPTY_CODE_HASH = .ok .empty := by
    simp [TransactionState.getCode]
  refine ⟨⟨?_, code1⟩, ⟨?_, code2⟩, ⟨?_, code3⟩, ⟨?_, code4⟩, fun address => ?_⟩
  · rw [TransactionState.getAccount, account_genesisOf]
    rfl
  · rw [TransactionState.getAccount, account_genesisOf]
    rfl
  · rw [TransactionState.getAccount, account_genesisOf]
    rfl
  · rw [TransactionState.getAccount, account_genesisOf]
    rfl
  · rw [TransactionState.getAccount, account_genesisOf]
    split
    · exact ⟨_, empty⟩
    split
    · exact ⟨_, code4⟩
    split
    · exact ⟨_, code3⟩
    split
    · exact ⟨_, code2⟩
    split
    · exact ⟨_, code1⟩
    · exact ⟨_, empty⟩

theorem holds_genesis : SystemDeployed (.ofBlock genesis) ∧ HistoryDeployed (.ofBlock genesis) ∧
    HoldsCode WITHDRAWAL_REQUEST_CONTRACT.address WithdrawalRequests.CODE (.ofBlock genesis) ∧
    HoldsCode CONSOLIDATION_REQUEST_CONTRACT.address ConsolidationRequests.CODE
      (.ofBlock genesis) ∧
    HasCodes (.ofBlock genesis) := by
  exact holds_genesisOf codeHyp.hash_ne history_codeHyp.hash_ne withdrawal_codeHyp.hash_ne
    consolidation_codeHyp.hash_ne (ne_of_first code_first history_first (by decide))
    (ne_of_first code_first withdrawal_first (by decide))
    (ne_of_first code_first consolidation_first (by decide))
    (ne_of_first history_first withdrawal_first (by decide))
    (ne_of_first history_first consolidation_first (by decide))
    (ne_of_first withdrawal_first consolidation_first (by decide))

/-- No account of the concrete world has any storage. -/
theorem storage_genesis (address : Address) (slot : U256) :
    storageOf (.ofBlock genesis) address slot = 0 := by
  simp [genesis, genesisOf, storageOf, TransactionState.ofBlock, TransactionState.getStorage,
    EthLib.Execution.State.StorageMap.slot, EthLib.Execution.State.State.getStorage]

/-- All ether of the concrete world is the ether of the user. -/
theorem supply_genesis : (TransactionState.ofBlock genesis).supply = 1000000000000000000 := by
  decide +kernel

/-- The block: its timestamp is `T`, its parent beacon block root is `R` and its number is 1. -/
def block : BlockEnvironment TARGET_FORK := envOf T (U256.toBeBytes R)

/-- The transaction: 100,000 gas at a price of 1 wei, and the 32 bytes of `T` as calldata. -/
def lookupTx : Transaction := .legacy
  { nonce := 0, gasPrice := 1, gas := 100000, «to» := some DEPLOYED_ADDRESS, value := 0,
    data := wordBytes T, v := 0, r := 0, s := 0 }

/-- What the inclusion checks give for the transaction of the user. -/
def included : Included :=
  { sender := USER, intrinsicGas := intrinsicGas TARGET_FORK USER lookupTx, gasPrice := 1,
    blobGasUsed := 0 }

/-- No word that the block stores has the hash of a system contract. Their first bytes differ. -/
theorem words_apart {code : ByteArray} {first : UInt8} (h : (keccak256 code)[0] = first)
    (differ : first ∉ [0x71, 0x09, 0x29]) (slot : U256) :
    ¬Collides code (wordBytes (setPair T R (fun _ => 0) slot)) := by
  have apart {w : U256} {other : UInt8} (hw : (keccak256 (wordBytes w))[0] = other)
      (ne : first ≠ other) : ¬Collides code (wordBytes w) :=
    fun ⟨_, e⟩ => ne_of_first hw h ne.symm e
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at differ
  unfold setPair
  split
  · exact apart (by decide +kernel) differ.1
  · split
    · exact apart (by decide +kernel) differ.2.1
    · exact apart (w := 0) (by decide +kernel) differ.2.2

/-- **One whole block, in a concrete world.**

The four system contracts have just been deployed, with empty storage. The block runs its two first
system calls. A user asks for the timestamp of the block in a transaction, which returns the root of
the block. Then the block runs its two last system calls, on any body that holds the state after the
transaction. At the end the root is still there.

Each step meets its assumptions, so the result is a chain in the sense of the chain theorems. -/
theorem p_whole_block (parentHash : Hash32) :
    ChainRun [] genesis ∧
    ∃ (after : BodyState) (out : TransactionOutput),
      startSystemCalls block parentHash (.init genesis) = .ok after ∧
      processTransaction block after.blockState included lookupTx = .ok out ∧
      out.error = none ∧ out.messageOutput = rootBytes (parentRoot block) ∧
      UserTransaction block after.blockState included lookupTx out ∧
      ∀ body : BodyState, body.blockState = out.block →
        ∃ ended, readRequests block body = .ok ended ∧
          ChainRun [block] ended.body.blockState ∧
          lookup (storageOf (.ofBlock ended.body.blockState) DEPLOYED_ADDRESS)
            (wordBytes block.timestamp) = some (rootWord (parentRoot block)) := by
  obtain ⟨hcode, history, withdrawals, consolidations, codes⟩ := holds_genesis
  have none (address : Address) : storageOf (.ofBlock genesis) address = fun _ => 0 :=
    funext (storage_genesis _)
  have deployed : ChainRun [] genesis := .deployed hcode (storage_genesis _)
  -- The start of the block.
  obtain ⟨after, h, started, asks⟩ := p_readable_in_its_block block parentHash (.init genesis) codes
    hcode history (by decide) (by decide) (by decide)
  have hcode1 : SystemDeployed (.ofBlock after.blockState) := started.holds _ _ hcode
  have stored : storageOf (.ofBlock after.blockState) DEPLOYED_ADDRESS =
      setPair T R fun _ => 0 := by
    rw [← none DEPLOYED_ADDRESS]
    exact funext started.stored
  -- The transaction of the user.
  have balance (address : Address) :
      (TransactionState.ofBlock after.blockState).balanceOf address =
        (TransactionState.ofBlock genesis).balanceOf address :=
    TransactionState.balanceOf_eq_of_getAccountOptional (started.accounts address)
  obtain ⟨out, ran, he, ho⟩ := asks included lookupTx
    { target := rfl
      data := rfl
      value := rfl
      noAuths := rfl
      sender := user_ne_system
      gas := by decide +kernel
      least := by decide +kernel
      price := by decide +kernel
      funds := by
        show _ ≤ (TransactionState.ofBlock after.blockState).balanceOf USER
        rw [balance]
        decide +kernel
      room := by
        rw [TransactionState.supply_eq_of_balanceOf balance, supply_genesis]
        decide }
  have user : UserTransaction block after.blockState included lookupTx out :=
    p_direct_call_is_user_transaction hcode1 rfl rfl user_ne_system
      (stored ▸ words_apart code_first (by decide))
  obtain ⟨hcode2, same⟩ := p_user_transaction_cannot_write _ _ _ _ _ hcode1 ran user
  refine ⟨deployed, after, out, h, ran, he, ho, user, fun body hbody => ?_⟩
  -- The queues of the two request contracts are still empty.
  have ready {address : Address} {code : ByteArray} (hyp : CodeHyp code)
      (h1 : address ≠ DEPLOYED_ADDRESS) (h2 : address ≠ HISTORY_STORAGE_CONTRACT.address)
      (apart : ∀ slot, ¬Collides code (wordBytes (setPair T R (fun _ => 0) slot)))
      (holds : HoldsCode address code (.ofBlock genesis)) :
      QueueReady address code (.ofBlock body.blockState) := by
    obtain ⟨holds', kept⟩ := direct_call_keeps_others hyp h1 hcode1 rfl rfl user_ne_system
      (stored ▸ apart) ran (started.holds _ _ holds)
    rw [hbody]
    refine ⟨holds', ?_⟩
    rw [kept, started.others _ h1 h2]
    exact (none address).symm ▸ bounded_empty
  -- The end of the block.
  have codes2 : HasCodes (.ofBlock body.blockState) := by
    rw [hbody]
    exact hasCodes_incorporateTxIntoBlock (processTransaction_hasCodes ran started.codes).1
  obtain ⟨ended, read, -, same', chain⟩ := p_block_end block body codes2 (hbody ▸ hcode2)
    (ready withdrawal_codeHyp (by decide +kernel) (by decide +kernel)
      (words_apart withdrawal_first (by decide)) withdrawals)
    (ready consolidation_codeHyp (by decide +kernel) (by decide +kernel)
      (words_apart consolidation_first (by decide)) consolidations)
  refine ⟨ended, read, chain _ ?_, ?_⟩
  · rw [hbody]
    exact .transaction (started.chain [] deployed) ran user
  · have final : storageOf (.ofBlock ended.body.blockState) DEPLOYED_ADDRESS =
        setPair T R fun _ => 0 := by
      rw [← stored]
      exact funext fun slot => (same' slot).trans ((hbody ▸ same) slot)
    rw [final]
    exact lookup_setPair (by decide) _

end Eip4788BeaconRootVerify.Proofs.System.WholeBlock
