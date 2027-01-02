import AaveV3EthereumVerify.Proofs.Both.Genesis
import AaveV3EthereumVerify.Proofs.Sym.Ready
import AaveV3EthereumVerify.Proofs.Pool.Program

/-!
# A live Pool with small contracts beside it (`AaveV3EthereumVerify.Proofs.Both.Stage`)

`before` is a state with the two contracts as they are deployed and with small contracts beside them. `shows_of` turns
one replay from that state into one `Shows` of the specification.

The code of an account is found under its hash, so the kernel has to know the hashes. `proxy_good` and
`implementation_good` also prove the two pinned Keccak hashes of the manifest.
-/

namespace AaveV3EthereumVerify.Proofs.Both

open EthLib.Base (Fork U256 Address Bytes32 Hash32 toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState EMPTY_CODE_HASH EMPTY_ACCOUNT)
open EthLib.Execution.Transactions (HasCodes)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.System
open AaveV3EthereumVerify.Proofs.Sym

/-! ## Accounts -/

/-- What the proofs ask of a host. -/
structure Good (h : Host) : Prop where
  hash : h.digest = digest h.hash
  code : h.pr.Is h.bytes
  long : 23 < h.pr.size
  plain : Precompiles.isPrecompile Spec.F (h.place % 2 ^ 160) = false

/-- The same, as a check. -/
def good (h : Host) : Bool :=
  hashes h.pr.n h.pr.size h.hash && Nat.beq (destsOf (NatCode.jumpDests h.pr.n h.pr.size)) h.pr.dests &&
    Nat.blt 23 h.pr.size && !Precompiles.isPrecompile Spec.F (h.place % 2 ^ 160)

theorem good_sound {h : Host} (ok : good h = true) : Good h := by
  unfold good at ok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ok
  exact ⟨keccak_of_hashes h1, Prog.is_ofNat rfl h2, Nat.le_of_ble_eq_true h3, h4⟩

def POOL_N : Nat := 0x87870Bca3F3fD6335C3F4ce8392D69350B4fA4E2
def IMPLEMENTATION_N : Nat := 0x4295fe69b3e978eb511e4558b4407ad871612fcb

def proxyHost : Host :=
  ⟨POOL_N, Proxy.prog, 0x96107dc4006b4c7fecd1827cfb275ffeef31e6194cd50466f85f8eb24ccf2679⟩

def implementationHost : Host :=
  ⟨IMPLEMENTATION_N, Pool.prog, 0xe334f592d8ff872871487568216f48dfbe98822bbf8c9c2ec55242db3a07028e⟩

/-! ## The state -/

/-- The storage of the Pool: the implementation, and revision 12. -/
def CELLS : List (Nat × Nat) :=
  [(0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc, IMPLEMENTATION_N), (0, 12)]

def START : Notes := { cells := CELLS }

/-- Two hosts have different places, and the same hash only for the same code. -/
def apart (hosts : List Host) : Bool :=
  decide (hosts.Pairwise fun h h' => h.place % 2 ^ 160 ≠ h'.place % 2 ^ 160) &&
  decide (hosts.Pairwise fun h h' => h.hash % P = h'.hash % P → h.pr.n = h'.pr.n ∧ h.pr.size = h'.pr.size) &&
  hosts.all fun h => decide
    (h.hash % P ≠ 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470 % P)

theorem apart_sound {hosts : List Host} (ok : apart hosts = true) (all : ∀ h ∈ hosts, Good h) : Apart hosts := by
  unfold apart at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  exact ⟨ok.1.1, fun h mem => (all h mem).hash, ok.1.2, ok.2⟩

/-- The state before a run. -/
def before (hosts : List Host) : TransactionState := genesis hosts POOL_N IMPLEMENTATION_N CELLS [(0, 12)]

/-- The hashes of pairs of words that the runs need. -/
def HASHES : List ((Nat × Nat) × Nat) :=
  let user := 0x1111111111111111111111111111111111111111
  let asset := 0x2222222222222222222222222222222222222222
  [((user, 0x38), 0xd9f18d9a4aeabe46c8d05191d465049ab6fd5191958d9d36d92e1950de7f141d),
    ((user, 0x35), 0x70e80a0966112bd0995d3cc87e5465f09c5989b8a88059b5e37a18bd7226134d),
    ((POOL_N, 0x35), 0x111be4a7ce21ba7159626a8828b5817ed90bd9acd8789a4ea9c86e8eea5b2dc2),
    ((asset, 0x34), 0xeed5a2ea39fec4f1dc87aa787fd8150bd657d714d422e2a2397f802a2d725e99),
    ((user, 0x3c), 0xb600c9eeeadd8c27b15b4a6407f13eefd81c8de5096f687dfcfe4fc60e701ccc),
    ((asset, 0xb600c9eeeadd8c27b15b4a6407f13eefd81c8de5096f687dfcfe4fc60e701ccc),
      0xbfc75716fc4ad0ed551ab38b7204e7babd407678fa6f866c0049919c1b3b8775)]

/-- The accounts of a run: the two contracts, and small ones beside them. -/
def stage (stubs : List Host) : Scene where
  home := POOL_N
  hosts := proxyHost :: implementationHost :: stubs
  hashes := HASHES

variable {hosts : List Host}

theorem before_is (sep : Apart hosts) (all : ∀ h ∈ hosts, Good h) : ∀ h ∈ hosts, h.Is (before hosts) := by
  intro h mem
  refine ⟨⟨h.bytes, genesis_holds sep h mem, (all h mem).code⟩, ?_⟩
  unfold before
  rw [genesis_account, accounts_mem sep.places h mem]
  show (if h.account = EMPTY_ACCOUNT then 0 else EthLib.Base.U256.fromBeBytes h.digest) = _
  rw [ite_eq_right fun same => absurd (congrArg (·.nonce) same) (by show (1 : UInt64) ≠ 0; decide), (all h mem).hash,
    digest_word]

theorem before_at {stubs : List Host} (sep : Apart (stage stubs).hosts) (all : ∀ h ∈ (stage stubs).hosts, Good h) :
    (stage stubs).At START (before (stage stubs).hosts) where
  hosts := before_is sep all
  cells := genesis_cells_first (by decide +kernel)
  flags _ := genesis_transient ..

theorem pool_addr : POOL = addr POOL_N := by decide +kernel
theorem implementation_addr : POOL_IMPLEMENTATION = addr IMPLEMENTATION_N := by decide +kernel
theorem proxy_bytes : Code.AavePoolEth.CODE = proxyHost.bytes := Proxy.prog_is.eq
theorem implementation_bytes : Code.AavePoolEthImpl.CODE = implementationHost.bytes := Pool.prog_is.eq

theorem before_live {stubs : List Host} (sep : Apart (stage stubs).hosts) : Live (before (stage stubs).hosts) where
  deployed := by
    constructor
    · show HoldsCode POOL _ _
      rw [pool_addr, proxy_bytes]
      exact genesis_holds sep proxyHost List.mem_cons_self
    · show HoldsCode POOL_IMPLEMENTATION _ _
      rw [implementation_addr, implementation_bytes]
      exact genesis_holds sep implementationHost (List.mem_cons_of_mem _ List.mem_cons_self)
  implementation := by
    show storageOf (before (stage stubs).hosts) POOL IMPLEMENTATION_SLOT = _
    rw [pool_addr]
    refine (genesis_cells_first (by decide +kernel)
      0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc).trans ?_
    decide +kernel

/-! ## The message -/

def blockEnv : BlockEnvironment Spec.F where
  chainId := 1
  coinbase := .ofNat 0xc0
  number := 24000000
  gasLimit := 45000000
  timestamp := 1767225600
  difficulty := 0
  blockHashes := []
  baseFeePerGas := fun _ => 7
  prevRandao := fun _ => EthLib.Base.U256.toBeBytes 0
  excessBlobGas := fun _ => 0
  parentBeaconBlockRoot := fun _ => EthLib.Base.U256.toBeBytes 0
  slotNumber := fun _ => 0

theorem blockEnv_fits : blockEnv.WordsFit := by
  refine ⟨by decide, by decide, by decide, fun _ => by show 7 < 2 ^ 256; decide, fun _ => ?_⟩
  show blockEnv.blobBaseFee (by decide) < 2 ^ 256
  decide +kernel

/-- A transaction of `user` calls the Pool. -/
def messageOf (user : Address) (data : ByteArray) : Msg where
  blockEnv := blockEnv
  txEnv := { origin := user, gasPrice := 7, blobVersionedHashes := fun _ => [] }
  caller := user
  target := some POOL
  currentTarget := POOL
  gas := Sym.GAS_BOUND
  value := 0
  calldata := data
  codeAddress := some POOL
  code := Code.AavePoolEth.CODE
  depth := 0
  shouldTransferValue := true
  isStatic := false
  disablePrecompiles := false

theorem messageOf_call {user : Address} {data : ByteArray} (short : data.size ≤ 2 ^ 16) :
    CallOf Code.AavePoolEth.CODE (messageOf user data) where
  code := rfl
  target := rfl
  noPrecompile := by
    unfold precompileAddress
    show (if Precompiles.isPrecompile Spec.F POOL.toU256.toNat then _ else _) = _
    rw [show Precompiles.isPrecompile Spec.F POOL.toU256.toNat = false by decide +kernel]
    rfl
  account := by show Precompiles.isPrecompile Spec.F POOL.toU256.toNat = false; decide +kernel
  precompiles := rfl
  gas := by show Sym.GAS_BOUND < 2 ^ 256; decide
  calldata := Nat.lt_of_le_of_lt short (by decide)

theorem messageOf_ready {stubs : List Host} {user : Address} {data : ByteArray} (short : data.size ≤ 2 ^ 16)
    (sep : Apart (stage stubs).hosts) : Ready (messageOf user data) (before (stage stubs).hosts) where
  codes := genesis_codes sep
  supply := by unfold before SupplyRoom; rw [genesis_supply]; decide
  words := ⟨blockEnv_fits, by show 7 < 2 ^ 256; decide⟩
  account := by
    intro _
    refine ⟨proxyHost.account, ?_, .inr (.inl (by show (1 : UInt64) ≠ 0; decide))⟩
    show (before (stage stubs).hosts).getAccountOptional POOL = _
    unfold before
    rw [genesis_optional, pool_addr]
    exact accounts_mem sep.places proxyHost List.mem_cons_self
  depth := by show 0 < STACK_DEPTH_LIMIT; decide
  calldata := short

/-! ## From the replay to the specification -/

set_option maxRecDepth 1000000 in
theorem proxy_good : Good proxyHost := good_sound (by decide +kernel)

set_option maxRecDepth 1000000 in
theorem implementation_good : Good implementationHost := good_sound (by decide +kernel)

theorem hashes_hold {stubs : List Host} : (stage stubs).Hashes := by
  have all : HASHES.all (fun x => hashes ((Blob.word x.1.1).append (Blob.word x.1.2)).n 64 x.2) = true := by
    decide +kernel
  exact fun x mem => keccak_pair (List.all_eq_true.mp all x mem)

/-- The run that the replay does for these small contracts, this sender and this calldata. -/
def play (stubs : List Host) (user : Nat) (input : Blob) : Option Outcome :=
  (stage stubs).run 7 proxyHost ⟨POOL_N, user, input, true⟩ START

/-- The small contracts are as the replay needs them. -/
def ready (stubs : List Host) : Bool := stubs.all good && apart (stage stubs).hosts

/-- So all accounts of the run are. -/
theorem ready_sound {stubs : List Host} (small : ready stubs = true) :
    (∀ h ∈ (stage stubs).hosts, Good h) ∧ Apart (stage stubs).hosts ∧ (stage stubs).Plain := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp small
  have all : ∀ h ∈ (stage stubs).hosts, Good h := fun h mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact proxy_good
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact implementation_good
      · exact good_sound (List.all_eq_true.mp h1 h mem)
  refine ⟨all, apart_sound h2 all, fun h mem => ⟨(all h mem).long, ?_⟩⟩
  rw [addr_toU256, toNat_lit, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  exact (all h mem).plain

/-- The message of a transaction of `user`, as the code of the proxy sees it. -/
theorem messageOf_is {user : Nat} {input : Blob} (sender : user < 2 ^ 160) :
    Query.Is ⟨POOL_N, user, input, true⟩ (messageOf (addr user) input.bytes) := by
  refine ⟨pool_addr, ?_, ?_, rfl, rfl, fun _ => rfl⟩
  · show POOL.toU256 = _
    rw [pool_addr, addr_toU256]
    rfl
  · show (addr user).toU256 = _
    rw [addr_toU256, Nat.mod_eq_of_lt sender]

theorem shows_of {stubs : List Host} {user : Nat} {input : Blob} {r : Outcome}
    {outcome : TransactionState → Frame → Prop} (small : ready stubs = true) (sender : user < 2 ^ 160)
    (ran : play stubs user input = some r)
    (goal : ∀ state ended, ended.error = (if r.ok then none else some .revert) → ended.output = r.out.bytes →
      (stage stubs).At r.notes ended.state → (r.ok = false → ended.state.ReadsAs state) → outcome state ended) :
    Shows (stubs.map fun h => (addr h.place, h.bytes)) (addr user) input.bytes outcome := by
  obtain ⟨all, sep, plain⟩ := ready_sound small
  obtain ⟨short, right⟩ := Scene.run_sound hashes_hold plain 7 _ _ _ _ ran
  have short : input.bytes.size ≤ 2 ^ 16 := by rw [Blob.size_bytes]; exact short
  have call := messageOf_call (user := addr user) short
  have isReady := messageOf_ready (user := addr user) short sep
  obtain ⟨ended, completed⟩ := completed_of_ready (substate := .empty) isReady (.inl ⟨fun h => h.2 rfl, rfl, rfl⟩)
  obtain ⟨error, output, notes, same, -⟩ := right _ _ _ _ ended proxy_good.code (proxy_bytes ▸ call) (messageOf_is sender)
    (by show 0 + 7 ≤ 1024; decide) (by show cost 7 ≤ Sym.GAS_BOUND; decide +kernel) (before_at sep all) completed
  refine ⟨_, _, _, ended, call, isReady, before_live sep, fun stub mem => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, completed, goal _ _ error output notes same⟩
  obtain ⟨h, here, rfl⟩ := List.mem_map.mp mem
  exact code_of_holds (genesis_holds sep h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ here)))

/-- The outcome is a success or a revert as told, with this reply and these words in storage. -/
def fits (o : Option Outcome) (ok : Bool) (out : Blob) (cells : List (Nat × Nat)) : Bool :=
  match o with
  | some r => r.ok == ok && Nat.beq r.out.n out.n && Nat.beq r.out.size out.size &&
      cells.all fun x => Nat.beq (wordIn x.1 r.notes.cells) x.2
  | none => false

theorem fits_sound {o : Option Outcome} {ok : Bool} {out : Blob} {cells : List (Nat × Nat)}
    (h : fits o ok out cells = true) : ∃ r, o = some r ∧ r.ok = ok ∧ r.out = out ∧
      ∀ x ∈ cells, wordIn x.1 r.notes.cells = x.2 := by
  unfold fits at h
  split at h
  · rename_i r
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨r, rfl, h1, ?_, fun x mem => Nat.eq_of_beq_eq_true (h4 x mem)⟩
    rcases r with ⟨ok, ⟨n, size⟩, notes, uses⟩
    rw [Blob.mk.injEq]
    exact ⟨Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3⟩
  · cases h

/-- A run that succeeds. All that it needs is for the kernel to compute, but for what the storage means. -/
theorem succeeds {codes : List (Address × ByteArray)} {sender : Address} {data reply : ByteArray} {post : World → Prop}
    (stubs : List Host) (user : Nat) (input out : Blob) (cells : List (Nat × Nat))
    (h1 : codes = stubs.map fun h => (addr h.place, h.bytes)) (h2 : sender = addr user) (h3 : data = input.bytes)
    (h4 : reply = out.bytes) (small : ready stubs = true) (named : user < 2 ^ 160)
    (ran : fits (play stubs user input) true out cells = true)
    (after : ∀ w : World, (∀ x ∈ cells, w.storage (BitVec.ofNat 256 x.1) = BitVec.ofNat 256 x.2) → post w) :
    Shows codes sender data (Succeeds reply post) := by
  subst h1 h2 h3 h4
  obtain ⟨r, found, ok, rfl, cells⟩ := fits_sound ran
  refine shows_of small named found fun state ended error output notes _ => ⟨?_, output, after _ fun x mem => ?_⟩
  · rw [error, ok]; rfl
  · show storageOf ended.state POOL _ = _
    rw [pool_addr, ← cells x mem]
    exact notes.cells x.1

/-- A run that reverts. -/
theorem refuses {codes : List (Address × ByteArray)} {sender : Address} {data reply : ByteArray}
    (stubs : List Host) (user : Nat) (input out : Blob)
    (h1 : codes = stubs.map fun h => (addr h.place, h.bytes)) (h2 : sender = addr user) (h3 : data = input.bytes)
    (h4 : reply = out.bytes) (small : ready stubs = true) (named : user < 2 ^ 160)
    (ran : fits (play stubs user input) false out [] = true) : Shows codes sender data (Refuses reply) := by
  subst h1 h2 h3 h4
  obtain ⟨r, found, ok, rfl, -⟩ := fits_sound ran
  refine shows_of small named found fun state ended error output _ same => ⟨⟨?_, same ok⟩, output⟩
  rw [error, ok]; rfl

end AaveV3EthereumVerify.Proofs.Both
