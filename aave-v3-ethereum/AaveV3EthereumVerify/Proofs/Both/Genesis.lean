import AaveV3EthereumVerify.Proofs.Sym.Digest
import AaveV3EthereumVerify.Proofs.Both.Replay

/-!
# States with a few accounts (`AaveV3EthereumVerify.Proofs.Both.Genesis`)

`genesis` is a state that holds the given accounts and nothing else. The theorems say what one reads from it: each
account has its code, two of them have the storage that the lists say, and no other slot is set.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (Fork U256 Address Bytes32 Hash32 toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState State Account BlockState StorageMap EMPTY_CODE_HASH EMPTY_ACCOUNT)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Transactions (HasCodes)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec

/-! ## Maps from lists -/

/-- The code of a host. -/
def Host.bytes (h : Host) : ByteArray := NatCode.ofNat h.pr.n h.pr.size

def Host.digest (h : Host) : Hash32 := keccak256 h.bytes

/-- Its account, with nonce 1 and no ether. -/
def Host.account (h : Host) : Account := ⟨1, 0, h.digest⟩

def accountsOf : List Host → Std.ExtTreeMap Address Account
  | [] => ∅
  | h :: l => (accountsOf l).insert (addr h.place) h.account

def codesOf : List Host → Std.ExtTreeMap Hash32 ByteArray
  | [] => ∅
  | h :: l => (codesOf l).insert h.digest h.bytes

def cellsOf : List (Nat × Nat) → Std.ExtTreeMap Bytes32 U256
  | [] => ∅
  | x :: l => (cellsOf l).insert (EthLib.Base.U256.toBeBytes (BitVec.ofNat 256 x.1)) (BitVec.ofNat 256 x.2)

/-- The state with these accounts, where `a` and `b` have storage. -/
def genesis (hosts : List Host) (a b : Nat) (cellsA cellsB : List (Nat × Nat)) : TransactionState :=
  .ofBlock {
    preState := {
      accounts := accountsOf hosts
      storage := ((∅ : StorageMap).insert (addr b) (cellsOf cellsB)).insert (addr a) (cellsOf cellsA)
      code := codesOf hosts }
    accountWrites := ∅, storageWrites := ∅, codeWrites := ∅, storageClears := ∅ }

/-- The hosts have different places, each has the hash that it names, and the same hash only for the same code. -/
structure Apart (hosts : List Host) : Prop where
  places : hosts.Pairwise fun h h' => h.place % 2 ^ 160 ≠ h'.place % 2 ^ 160
  hashes : ∀ h ∈ hosts, h.digest = digest h.hash
  codes : hosts.Pairwise fun h h' => h.hash % P = h'.hash % P → h.pr.n = h'.pr.n ∧ h.pr.size = h'.pr.size
  full : ∀ h ∈ hosts, h.hash % P ≠ 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470 % P

variable {hosts : List Host} {a b : Nat} {cellsA cellsB : List (Nat × Nat)}

theorem addr_ne {a b : Nat} (h : a % 2 ^ 160 ≠ b % 2 ^ 160) : addr a ≠ addr b := fun same => h <| by
  have := congrArg (fun x : Address => x.toU256.toNat) same
  simp only [addr_toU256, toNat_lit] at this
  unfold P at this
  omega

theorem accounts_mem : ∀ {l : List Host}, (l.Pairwise fun h h' => h.place % 2 ^ 160 ≠ h'.place % 2 ^ 160) → ∀ h ∈ l,
    (accountsOf l)[addr h.place]? = some h.account
  | x :: l, apart, h, mem => by
    unfold accountsOf
    rw [Std.ExtTreeMap.getElem?_insert]
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp apart
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [ite_eq_left Std.ReflCmp.compare_self]
    · rw [ite_eq_right fun same => addr_ne (first h mem) (Std.LawfulEqCmp.eq_of_compare same)]
      exact accounts_mem rest h mem

theorem accounts_some {x : Address} {y : Account} : ∀ {l : List Host}, (accountsOf l)[x]? = some y →
    ∃ h ∈ l, y = h.account
  | [], found => by
    unfold accountsOf at found
    rw [Std.ExtTreeMap.getElem?_empty] at found
    cases found
  | h :: l, found => by
    unfold accountsOf at found
    rw [Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · cases found; exact ⟨h, List.mem_cons_self, rfl⟩
    · obtain ⟨h', mem, same⟩ := accounts_some found
      exact ⟨h', List.mem_cons_of_mem _ mem, same⟩

theorem codes_mem : ∀ {l : List Host}, (∀ h ∈ l, h.digest = digest h.hash) →
    (l.Pairwise fun h h' => h.hash % P = h'.hash % P → h.pr.n = h'.pr.n ∧ h.pr.size = h'.pr.size) → ∀ h ∈ l,
    (codesOf l)[h.digest]? = some h.bytes
  | x :: l, hashes, apart, h, mem => by
    unfold codesOf
    rw [Std.ExtTreeMap.getElem?_insert]
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp apart
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [ite_eq_left Std.ReflCmp.compare_self]
    · split
      · rename_i same
        have same := Std.LawfulEqCmp.eq_of_compare same
        rw [hashes x List.mem_cons_self, hashes h (List.mem_cons_of_mem _ mem)] at same
        have same : x.hash % P = h.hash % P := Decidable.of_not_not fun ne => digest_ne ne same
        obtain ⟨h1, h2⟩ := first h mem same
        unfold Host.bytes
        rw [h1, h2]
      · exact codes_mem (fun h hh => hashes h (List.mem_cons_of_mem _ hh)) rest h mem

/-! ## The state -/

theorem genesis_optional (x : Address) :
    (genesis hosts a b cellsA cellsB).getAccountOptional x = (accountsOf hosts)[x]? := by
  unfold genesis TransactionState.getAccountOptional TransactionState.ofBlock
  simp only [Std.ExtTreeMap.getElem?_empty]
  rfl

theorem genesis_account (x : Address) :
    (genesis hosts a b cellsA cellsB).getAccount x = (accountsOf hosts)[x]?.getD EMPTY_ACCOUNT := by
  unfold TransactionState.getAccount
  rw [genesis_optional]

theorem genesis_code (x : Hash32) (ne : x ≠ EMPTY_CODE_HASH) {code : ByteArray} (h : (codesOf hosts)[x]? = some code) :
    (genesis hosts a b cellsA cellsB).getCode x = .ok code := by
  unfold genesis TransactionState.getCode TransactionState.ofBlock
  simp only [Std.ExtTreeMap.getElem?_empty]
  rw [ite_eq_right ne]
  unfold State.getCode
  rw [ite_eq_right ne]
  simp only [h]

theorem genesis_holds (apart : Apart hosts) : ∀ h ∈ hosts,
    HoldsCode (addr h.place) h.bytes (genesis hosts a b cellsA cellsB) := by
  intro h mem
  have account : (genesis hosts a b cellsA cellsB).getAccount (addr h.place) = h.account := by
    rw [genesis_account, accounts_mem apart.places h mem]
    rfl
  refine ⟨by rw [account]; rfl, genesis_code _ ?_ (codes_mem apart.hashes apart.codes h mem)⟩
  show h.digest ≠ _
  rw [apart.hashes h mem, empty_hash]
  exact digest_ne (apart.full h mem)

theorem genesis_codes (apart : Apart hosts) : HasCodes (genesis hosts a b cellsA cellsB) := by
  intro x
  rw [genesis_account]
  cases found : (accountsOf hosts)[x]? with
  | none =>
    refine ⟨.empty, ?_⟩
    show (genesis hosts a b cellsA cellsB).getCode EMPTY_CODE_HASH = _
    unfold TransactionState.getCode
    rw [ite_eq_left rfl]
  | some y =>
    obtain ⟨h, mem, rfl⟩ := accounts_some found
    exact ⟨h.bytes, (genesis_holds apart h mem).2⟩

theorem genesis_supply : (genesis hosts a b cellsA cellsB).supply = 0 := by
  have none : ∀ x, (genesis hosts a b cellsA cellsB).balanceOf x = 0 := fun x => by
    unfold TransactionState.balanceOf
    rw [genesis_account]
    cases found : (accountsOf hosts)[x]? with
    | none => rfl
    | some y =>
      obtain ⟨h, mem, rfl⟩ := accounts_some found
      rfl
  unfold TransactionState.supply
  induction (genesis hosts a b cellsA cellsB).addresses with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.sum_cons, ih, none]

/-! ## Its storage -/

theorem cells_look (l : List (Nat × Nat)) (small : ∀ x ∈ l, x.1 < P) (x : Nat) :
    ((cellsOf l)[EthLib.Base.U256.toBeBytes (BitVec.ofNat 256 x)]?).getD 0 = BitVec.ofNat 256 (wordIn x l) := by
  induction l with
  | nil =>
    unfold cellsOf
    rw [Std.ExtTreeMap.getElem?_empty]
    rfl
  | cons y l ih =>
    obtain ⟨k, v⟩ := y
    have hk : k % P = k := Nat.mod_eq_of_lt (small (k, v) List.mem_cons_self)
    have := wordIn_cons k x v l
    rw [hk] at this
    rw [this]
    unfold cellsOf
    rw [Std.ExtTreeMap.getElem?_insert]
    by_cases same : (BitVec.ofNat 256 x : U256) = BitVec.ofNat 256 k
    · rw [ite_eq_left same, same, ite_eq_left Std.ReflCmp.compare_self]
      rfl
    · rw [ite_eq_right same, ite_eq_right fun eq => same ?_]
      · exact ih fun y hy => small y (List.mem_cons_of_mem _ hy)
      · have := congrArg EthLib.Base.U256.fromBeBytes (Std.LawfulEqCmp.eq_of_compare eq)
        rw [EthLib.Base.U256.fromBeBytes_toBeBytes, EthLib.Base.U256.fromBeBytes_toBeBytes] at this
        exact this.symm

theorem genesis_storage (x : Address) (key : Bytes32) : (genesis hosts a b cellsA cellsB).getStorage x key =
    (StorageMap.slot (((∅ : StorageMap).insert (addr b) (cellsOf cellsB)).insert (addr a) (cellsOf cellsA)) x key).getD
      0 := by
  have none : StorageMap.slot (∅ : StorageMap) x key = none := by
    unfold StorageMap.slot
    rw [Std.ExtTreeMap.getElem?_empty]
    rfl
  show (match StorageMap.slot (∅ : StorageMap) x key with
    | some v => v
    | Option.none => if x ∈ (∅ : Std.ExtTreeSet Address) then 0 else
      match StorageMap.slot (∅ : StorageMap) x key with
      | some v => v
      | Option.none => if x ∈ (∅ : Std.ExtTreeSet Address) then 0 else
        (StorageMap.slot (((∅ : StorageMap).insert (addr b) (cellsOf cellsB)).insert (addr a) (cellsOf cellsA)) x
          key).getD 0) = _
  simp only [none, Std.ExtTreeSet.not_mem_empty, ite_false]

theorem genesis_cells_first (small : ∀ x ∈ cellsA, x.1 < P) (x : Nat) :
    storageOf (genesis hosts a b cellsA cellsB) (addr a) (BitVec.ofNat 256 x) = BitVec.ofNat 256 (wordIn x cellsA) := by
  unfold storageOf
  rw [genesis_storage]
  unfold StorageMap.slot
  rw [Std.ExtTreeMap.getElem?_insert_self]
  exact cells_look cellsA small x

theorem genesis_cells_second (ne : a % 2 ^ 160 ≠ b % 2 ^ 160) (small : ∀ x ∈ cellsB, x.1 < P) (x : Nat) :
    storageOf (genesis hosts a b cellsA cellsB) (addr b) (BitVec.ofNat 256 x) = BitVec.ofNat 256 (wordIn x cellsB) := by
  unfold storageOf
  rw [genesis_storage]
  unfold StorageMap.slot
  rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right fun same => addr_ne ne (Std.LawfulEqCmp.eq_of_compare same),
    Std.ExtTreeMap.getElem?_insert_self]
  exact cells_look cellsB small x

theorem genesis_transient (x : Address) (key : U256) : transientOf (genesis hosts a b cellsA cellsB) x key = 0 := by
  unfold transientOf genesis TransactionState.getTransientStorage TransactionState.ofBlock StorageMap.slot
  rw [Std.ExtTreeMap.getElem?_empty]
  rfl

end AaveV3EthereumVerify.Proofs.Sym
