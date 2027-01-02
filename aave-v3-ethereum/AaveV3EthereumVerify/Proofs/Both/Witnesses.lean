import AaveV3EthereumVerify.Proofs.Both.Stage

/-!
# The witnesses (`AaveV3EthereumVerify.Proofs.Both.Witnesses`)

`NonVacuousWitnesses` proves the obligation with the same name: 14 transactions through the proxy and the
implementation, each from a concrete state. Each theorem gives the small contracts, the sender, the calldata, the reply
and what to look up in the storage afterwards. The kernel evaluates the run from the first to the last step and
compares.
-/

namespace AaveV3EthereumVerify.Proofs.Both

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.System
open AaveV3EthereumVerify.Proofs.Sym

def PROVIDER_N : Nat := 0x2f39d218133afab8f2b819b1066c7e434ad94e9e
def SUPPLY_LOGIC_N : Nat := 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564
def BORROW_LOGIC_N : Nat := 0x52da0ce88202d1542543598d1e1e27f0d344726a
def FLASH_LOAN_LOGIC_N : Nat := 0xc27a4d7ac0623b129919786d88714ef16132beae
def POOL_LOGIC_N : Nat := 0xd70593841c57cbaa04957cc3eace95708e48853b
def USER_N : Nat := 0x1111111111111111111111111111111111111111
def ASSET_N : Nat := 0x2222222222222222222222222222222222222222
def ORACLE_N : Nat := 0x3333333333333333333333333333333333333333
def ACL_MANAGER_N : Nat := 0x4444444444444444444444444444444444444444
def NEW_IMPLEMENTATION_N : Nat := 0x5555555555555555555555555555555555555555

/-- The code `accepting word`, at `place`. -/
def accepts (place word hash : Nat) : Host :=
  ⟨place, ⟨(0x7f * 2 ^ 256 + word) * 2 ^ 48 + 0x5f5260205ff3, 39, 0⟩, hash⟩

/-- The code `refusing word`, at `place`. -/
def refusesWith (place word hash : Nat) : Host :=
  ⟨place, ⟨(0x7f * 2 ^ 256 + word) * 2 ^ 48 + 0x5f5260205ffd, 39, 0⟩, hash⟩

/-- The code `entering`, at `place`. -/
def enters (place : Nat) : Host :=
  ⟨place, ⟨0x7f28530a47000000000000000000000000000000000000000000000000000000005f527f00000001000000000000000000000000000000000000000000000000000000006020525f5f60245f5f305af16056575f5ffd5b5f5ff3, 90, 0x4000000000000000000000⟩,
    0xd0557db1480d11cc26fa705c93617b38294e65db0dbb3ab2a039bd966f5fa8f6⟩

/-- The small contracts of `reentrancy_witness`. -/
abbrev ENTRY : List (Address × ByteArray) := [(PROVIDER, accepting ORACLE.toU256), (FLASH_LOAN_LOGIC, entering),
  (BORROW_LOGIC, entering), (SUPPLY_LOGIC, accepting 0)]

theorem premium_of (w : World) (h : ∀ x ∈ [(0x3a, 9)], w.storage (BitVec.ofNat 256 x.1) = BitVec.ofNat 256 x.2) :
    w.premium = 9 := by
  have : w.storage PREMIUM_SLOT = BitVec.ofNat 256 9 := h (0x3a, 9) List.mem_cons_self
  unfold World.premium
  rw [this]
  decide +kernel

theorem implementation_of (w : World)
    (h : ∀ x ∈ [(0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc, NEW_IMPLEMENTATION_N)],
      w.storage (BitVec.ofNat 256 x.1) = BitVec.ofNat 256 x.2) : w.implementation = NEW_IMPLEMENTATION := by
  have : w.storage IMPLEMENTATION_SLOT = BitVec.ofNat 256 NEW_IMPLEMENTATION_N := h _ List.mem_cons_self
  unfold World.implementation
  rw [this]
  decide +kernel

/-- The slot of `PM[USER][ASSET]`. -/
theorem slot_of : managerSlot USER ASSET =
    BitVec.ofNat 256 0xbfc75716fc4ad0ed551ab38b7204e7babd407678fa6f866c0049919c1b3b8775 := by
  have hold := hashes_hold (stubs := [])
  have h1 := hold ((0x1111111111111111111111111111111111111111, 0x3c), _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have h2 := hold ((0x2222222222222222222222222222222222222222, _), _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  simp only at h1 h2
  rw [← h1] at h2
  exact h2

theorem manages_of (w : World)
    (h : ∀ x ∈ [(0xbfc75716fc4ad0ed551ab38b7204e7babd407678fa6f866c0049919c1b3b8775, 1)],
      w.storage (BitVec.ofNat 256 x.1) = BitVec.ofNat 256 x.2) : w.Manages USER ASSET := by
  have : w.storage (managerSlot USER ASSET) = BitVec.ofNat 256 1 := by rw [slot_of]; exact h _ List.mem_cons_self
  unfold World.Manages World.managerByte
  rw [this]
  decide +kernel

/-! ## The runs -/

set_option maxRecDepth 1000000

theorem library_accepts : Shows [(PROVIDER, accepting ORACLE.toU256), (SUPPLY_LOGIC, accepting 5)]
    USER WITHDRAW (Succeeds (wordBytes 5) fun _ => True) :=
  succeeds [accepts PROVIDER_N ORACLE_N 0xee0e0429c0876ed9444f6ec19e011c47e200933d1493ad805f309b8a292defa2,
    accepts SUPPLY_LOGIC_N 5 0x1e83917d03aff93aa3eded7a0e46c6bcc0264b3ee89582f03664804f2e5864d6] USER_N
    ⟨0x69328dec000000000000000000000000222222222222222222222222222222222222222200000000000000000000000000000000000000000000000000000000000000050000000000000000000000001111111111111111111111111111111111111111, 100⟩
    ⟨0x5, 32⟩ []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel) (fun _ _ => trivial)

theorem library_refuses : Shows [(PROVIDER, accepting ORACLE.toU256), (SUPPLY_LOGIC, refusing 7)]
    USER WITHDRAW (Refuses (wordBytes 7)) :=
  refuses [accepts PROVIDER_N ORACLE_N 0xee0e0429c0876ed9444f6ec19e011c47e200933d1493ad805f309b8a292defa2,
    refusesWith SUPPLY_LOGIC_N 7 0x85338acdadf2520b1f3c3397c5b02f622bd18f58fa4e10209e1defc7e1ba2f26] USER_N
    ⟨0x69328dec000000000000000000000000222222222222222222222222222222222222222200000000000000000000000000000000000000000000000000000000000000050000000000000000000000001111111111111111111111111111111111111111, 100⟩
    ⟨0x7, 32⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel)

theorem flash_loan_enters : Shows ENTRY
    USER FLASH_LOAN (Succeeds .empty fun _ => True) :=
  succeeds [accepts PROVIDER_N ORACLE_N 0xee0e0429c0876ed9444f6ec19e011c47e200933d1493ad805f309b8a292defa2,
    enters FLASH_LOAN_LOGIC_N,
    enters BORROW_LOGIC_N,
    accepts SUPPLY_LOGIC_N 0 0xd3701c01e89e0ef24e4a0239cbf3aacc26db0bebc6cd03754d17f86f7d57ad04] USER_N
    ⟨0x42b0b77c00000000000000000000000011111111111111111111111111111111111111110000000000000000000000002222222222222222222222222222222222222222000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 196⟩
    ⟨0x0, 0⟩ []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel) (fun _ _ => trivial)

theorem borrow_cannot_enter : Shows ENTRY
    USER BORROW (Refuses .empty) :=
  refuses [accepts PROVIDER_N ORACLE_N 0xee0e0429c0876ed9444f6ec19e011c47e200933d1493ad805f309b8a292defa2,
    enters FLASH_LOAN_LOGIC_N,
    enters BORROW_LOGIC_N,
    accepts SUPPLY_LOGIC_N 0 0xd3701c01e89e0ef24e4a0239cbf3aacc26db0bebc6cd03754d17f86f7d57ad04] USER_N
    ⟨0xa415bcad00000000000000000000000022222222222222222222222222222222222222220000000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000001111111111111111111111111111111111111111, 164⟩
    ⟨0x0, 0⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel)

theorem provider_names_caller : Shows [(PROVIDER, accepting USER.toU256)]
    USER UPDATE_PREMIUM (Succeeds .empty fun w => w.premium = 9) :=
  succeeds [accepts PROVIDER_N USER_N 0x29485c60b7982d46a7efbb54e9c1952534df5d14f31b06f4199fb31bedb66cf6] USER_N
    ⟨0x9c1d5f000000000000000000000000000000000000000000000000000000000000000009, 36⟩
    ⟨0x0, 0⟩ [(0x3a, 9)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel) premium_of

theorem provider_names_another : Shows [(PROVIDER, accepting ORACLE.toU256)]
    USER UPDATE_PREMIUM (Refuses CALLER_NOT_POOL_CONFIGURATOR) :=
  refuses [accepts PROVIDER_N ORACLE_N 0xee0e0429c0876ed9444f6ec19e011c47e200933d1493ad805f309b8a292defa2] USER_N
    ⟨0x9c1d5f000000000000000000000000000000000000000000000000000000000000000009, 36⟩
    ⟨0x44ff885f, 4⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel)

theorem acl_manager_says_yes :
    Shows [(PROVIDER, accepting ACL_MANAGER.toU256), (ACL_MANAGER, accepting 1), (POOL_LOGIC, accepting 0)]
    USER RESCUE (Succeeds .empty fun _ => True) :=
  succeeds [accepts PROVIDER_N ACL_MANAGER_N 0xc23d9394327c383b94f535f4ffe06f8d3fb687eae5ee7d92f1b55929b22b8337,
    accepts ACL_MANAGER_N 1 0xb4c53d6381f29c6b708c2d6e03c3cdb8ea4d91eae0247cd38fb4090076a4854f,
    accepts POOL_LOGIC_N 0 0xd3701c01e89e0ef24e4a0239cbf3aacc26db0bebc6cd03754d17f86f7d57ad04] USER_N
    ⟨0xcea9d26f000000000000000000000000222222222222222222222222222222222222222200000000000000000000000011111111111111111111111111111111111111110000000000000000000000000000000000000000000000000000000000000005, 100⟩
    ⟨0x0, 0⟩ []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel) (fun _ _ => trivial)

theorem acl_manager_says_no :
    Shows [(PROVIDER, accepting ACL_MANAGER.toU256), (ACL_MANAGER, accepting 0), (POOL_LOGIC, accepting 0)]
    USER RESCUE (Refuses CALLER_NOT_POOL_ADMIN) :=
  refuses [accepts PROVIDER_N ACL_MANAGER_N 0xc23d9394327c383b94f535f4ffe06f8d3fb687eae5ee7d92f1b55929b22b8337,
    accepts ACL_MANAGER_N 0 0xd3701c01e89e0ef24e4a0239cbf3aacc26db0bebc6cd03754d17f86f7d57ad04,
    accepts POOL_LOGIC_N 0 0xd3701c01e89e0ef24e4a0239cbf3aacc26db0bebc6cd03754d17f86f7d57ad04] USER_N
    ⟨0xcea9d26f000000000000000000000000222222222222222222222222222222222222222200000000000000000000000011111111111111111111111111111111111111110000000000000000000000000000000000000000000000000000000000000005, 100⟩
    ⟨0xcdd36a97, 4⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel)

theorem permit_works : Shows [(ASSET, accepting 1), (SUPPLY_LOGIC, accepting 0)]
    USER SUPPLY_WITH_PERMIT (Succeeds .empty fun _ => True) :=
  succeeds [accepts ASSET_N 1 0xb4c53d6381f29c6b708c2d6e03c3cdb8ea4d91eae0247cd38fb4090076a4854f,
    accepts SUPPLY_LOGIC_N 0 0xd3701c01e89e0ef24e4a0239cbf3aacc26db0bebc6cd03754d17f86f7d57ad04] USER_N
    ⟨0x2c205f000000000000000000000000022222222222222222222222222222222222222220000000000000000000000000000000000000000000000000000000000000005000000000000000000000000111111111111111111111111111111111111111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b00000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001, 260⟩
    ⟨0x0, 0⟩ []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel) (fun _ _ => trivial)

theorem permit_fails : Shows [(ASSET, refusing 7), (SUPPLY_LOGIC, accepting 0)]
    USER SUPPLY_WITH_PERMIT (Succeeds .empty fun _ => True) :=
  succeeds [refusesWith ASSET_N 7 0x85338acdadf2520b1f3c3397c5b02f622bd18f58fa4e10209e1defc7e1ba2f26,
    accepts SUPPLY_LOGIC_N 0 0xd3701c01e89e0ef24e4a0239cbf3aacc26db0bebc6cd03754d17f86f7d57ad04] USER_N
    ⟨0x2c205f000000000000000000000000022222222222222222222222222222222222222220000000000000000000000000000000000000000000000000000000000000005000000000000000000000000111111111111111111111111111111111111111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b00000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001, 260⟩
    ⟨0x0, 0⟩ []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel) (fun _ _ => trivial)

theorem upgrade_accepted : Shows [(NEW_IMPLEMENTATION, accepting 0)]
    PROXY_ADMIN UPGRADE (Succeeds .empty fun w => w.implementation = NEW_IMPLEMENTATION) :=
  succeeds [accepts NEW_IMPLEMENTATION_N 0 0xd3701c01e89e0ef24e4a0239cbf3aacc26db0bebc6cd03754d17f86f7d57ad04] PROVIDER_N
    ⟨0x4f1ef286000000000000000000000000555555555555555555555555555555555555555500000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000, 100⟩
    ⟨0x0, 0⟩ [(0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc, NEW_IMPLEMENTATION_N)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel) implementation_of

theorem upgrade_refused : Shows [(NEW_IMPLEMENTATION, refusing 7)]
    PROXY_ADMIN UPGRADE (Refuses .empty) :=
  refuses [refusesWith NEW_IMPLEMENTATION_N 7 0x85338acdadf2520b1f3c3397c5b02f622bd18f58fa4e10209e1defc7e1ba2f26] PROVIDER_N
    ⟨0x4f1ef286000000000000000000000000555555555555555555555555555555555555555500000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000, 100⟩
    ⟨0x0, 0⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel)

theorem batch_works : Shows []
    USER (batch []) (Succeeds (encodeArgs [.list [.bytes .empty]]) fun w => w.Manages USER ASSET) :=
  succeeds [] USER_N
    ⟨0xac9650d80000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000044b8caa7c50000000000000000000000002222222222222222222222222222222222222222000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000, 228⟩
    ⟨0x20000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000, 128⟩ [(0xbfc75716fc4ad0ed551ab38b7204e7babd407678fa6f866c0049919c1b3b8775, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel) manages_of

theorem batch_undone : Shows []
    USER (batch [.bytes (encodeCall 0xc4d66de8 (words [PROVIDER.toU256]))]) (Refuses ALREADY_INITIALIZED) :=
  refuses [] USER_N
    ⟨0xac9650d800000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000044b8caa7c500000000000000000000000022222222222222222222222222222222222222220000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024c4d66de80000000000000000000000002f39d218133afab8f2b819b1066c7e434ad94e9e00000000000000000000000000000000000000000000000000000000, 356⟩
    ⟨0x8c379a00000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000002e436f6e747261637420696e7374616e63652068617320616c7265616479206265656e20696e697469616c697a6564000000000000000000000000000000000000, 132⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel)

/-! ## All of them -/

/-- **The specification is not empty**: for each kind of contract outside the scope there is a run through both
contracts in which it accepts, and one in which it refuses. -/
theorem NonVacuousWitnesses : System.NonVacuousWitnesses :=
  ⟨⟨library_accepts, library_refuses⟩, ⟨flash_loan_enters, borrow_cannot_enter⟩,
    ⟨provider_names_caller, provider_names_another⟩, ⟨acl_manager_says_yes, acl_manager_says_no⟩,
    ⟨permit_works, permit_fails⟩, ⟨upgrade_accepted, upgrade_refused⟩, batch_works, batch_undone⟩

end AaveV3EthereumVerify.Proofs.Both
