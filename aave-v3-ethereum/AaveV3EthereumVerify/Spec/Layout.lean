import AaveV3EthereumVerify.Code.AavePoolEth
import AaveV3EthereumVerify.Code.AavePoolEthImpl
import AaveV3EthereumVerify.Spec.Abi

/-!
# Addresses, storage, errors and events of the Aave v3 Pool (`AaveV3EthereumVerify.Spec.Layout`)

Everything here is copied from `docs/SPEC.md`: "Architecture and call boundaries", "State model" and
the two appendices.
-/

namespace AaveV3EthereumVerify.Spec

open EthLib.Base (U256 Address toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Evm

/-! ## Addresses -/

/-- The Pool: the proxy that users call and that holds all the storage. -/
def POOL : Address := Code.AavePoolEth.DEPLOYED_ADDRESS

/-- The enrolled implementation, `PoolInstance` revision 12. -/
def POOL_IMPLEMENTATION : Address := Code.AavePoolEthImpl.DEPLOYED_ADDRESS

/-- `ADDRESSES_PROVIDER`: a constant of the implementation. -/
def PROVIDER : Address := .ofNat 0x2f39d218133afab8f2b819b1066c7e434ad94e9e

/-- The immutable admin of the proxy. It is the addresses provider. -/
def PROXY_ADMIN : Address := .ofNat 0x2f39d218133afab8f2b819b1066c7e434ad94e9e

/-- `RESERVE_INTEREST_RATE_STRATEGY`, called `STRAT` in `docs/SPEC.md`. -/
def STRATEGY : Address := .ofNat 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb

def SUPPLY_LOGIC : Address := .ofNat 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564
def BORROW_LOGIC : Address := .ofNat 0x52da0ce88202d1542543598d1e1e27f0d344726a
def LIQUIDATION_LOGIC : Address := .ofNat 0x96d5686812e33ab509eccdb38c89d15607b2a413
def FLASH_LOAN_LOGIC : Address := .ofNat 0xc27a4d7ac0623b129919786d88714ef16132beae
def POOL_LOGIC : Address := .ofNat 0xd70593841c57cbaa04957cc3eace95708e48853b

/-- The five libraries that the implementation may delegate to. -/
def LIBRARIES : List Address :=
  [SUPPLY_LOGIC, BORROW_LOGIC, LIQUIDATION_LOGIC, FLASH_LOAN_LOGIC, POOL_LOGIC]

/-! ## Storage words -/

/-- The mask of `bytes` bytes. -/
def byteMask (bytes : Nat) : U256 := BitVec.ofNat 256 (2 ^ (8 * bytes) - 1)

/-- The member of a packed word that starts `byte` bytes from the low end and has `bytes` bytes. -/
def field (word : U256) (byte bytes : Nat) : U256 := (word >>> (8 * byte)) &&& byteMask bytes

/-- `word` with that member replaced by `value`, and every other bit kept. -/
def setField (word : U256) (byte bytes : Nat) (value : U256) : U256 :=
  (word &&& ~~~(byteMask bytes <<< (8 * byte))) |||
    ((value &&& byteMask bytes) <<< (8 * byte))

/-- The lowest member of a word reads 0 after 0 was written to it. -/
theorem field_setField_zero (word : U256) (bytes : Nat) :
    field (setField word 0 bytes 0) 0 bytes = 0 := by
  unfold field setField
  generalize byteMask bytes = mask
  ext i hi
  by_cases h : mask[i] = true <;> simp [h]

/-- The EIP-1967 slot of the implementation address. -/
def IMPLEMENTATION_SLOT : U256 :=
  0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc

/-- The transient slot of the reentrancy flag, called `G` in `docs/SPEC.md`. -/
def GUARD_SLOT : U256 := 0x9b779b17422d0df92223018b32b4d1fa46e071723d6817e2486d003becc55f00

/-- Slot 0: `lastInitializedRevision`. -/
def REVISION_SLOT : U256 := 0

/-- Slot 1: `initializing`, in the lowest byte. -/
def INITIALIZING_SLOT : U256 := 1

/-- `_reserves`, called `R`. -/
def RESERVES : U256 := 52

/-- `_usersConfig`, called `UC`. -/
def USERS_CONFIG : U256 := 53

/-- `_reservesList`, called `L`. -/
def RESERVES_LIST : U256 := 54

/-- `_eModeCategories`, called `E`. -/
def EMODE_CATEGORIES : U256 := 55

/-- `_usersEModeCategory`, called `UE`. -/
def USERS_EMODE : U256 := 56

/-- Slot 58: `_flashLoanPremium`, in the low 16 bytes. -/
def PREMIUM_SLOT : U256 := 58

/-- Slot 59: `_reservesCount`, 2 bytes from byte 8. -/
def COUNT_SLOT : U256 := 59

/-- `_positionManager`, called `PM`. -/
def POSITION_MANAGERS : U256 := 60

/-- `rd(x)`: the first slot of `_reserves[x]`, which holds its configuration. -/
def reserveSlot (asset : Address) : U256 := addrMappingSlot RESERVES asset

/-- `uc(a)`: the slot of `_usersConfig[a]`. -/
def userConfigSlot (user : Address) : U256 := addrMappingSlot USERS_CONFIG user

/-- The slot of `_reservesList[i]`. -/
def reservesListSlot (i : U256) : U256 := mappingSlot RESERVES_LIST i

/-- The first slot of `_eModeCategories[id]`. -/
def categorySlot (id : BitVec 8) : U256 := mappingSlot EMODE_CATEGORIES (id.setWidth 256)

/-- The slot of `PM[user][manager]`. -/
def managerSlot (user manager : Address) : U256 :=
  nestedMappingSlot POSITION_MANAGERS user.toU256 manager.toU256

/-! ## Reading the world of the Pool -/

namespace World

/-- The reentrancy flag `G` is set: its slot holds the word of `true`.

The other word that it can hold is 0. The contracts write no other (`OwnWrite.flag`), and transient
storage starts at 0 in each transaction. -/
def Entered (w : World) : Prop := w.transient GUARD_SLOT = 1

instance (w : World) : Decidable w.Entered := inferInstanceAs (Decidable (_ = _))

/-- The world with `G` set. -/
def enter (w : World) : World := w.tstore GUARD_SLOT 1

/-- The world with `G` clear. -/
def leave (w : World) : World := w.tstore GUARD_SLOT 0

/-- The world after a write of one member of a packed word. The rest of the word is kept. -/
def storeField (w : World) (slot : U256) (byte bytes : Nat) (value : U256) : World :=
  w.store slot (setField (w.storage slot) byte bytes value)

/-- The implementation that the proxy delegates to. -/
def implementation (w : World) : Address := toAddressMasked (w.storage IMPLEMENTATION_SLOT)

/-- `lastInitializedRevision`. -/
def revision (w : World) : Nat := (w.storage REVISION_SLOT).toNat

/-- The byte of `initializing`. -/
def initializingByte (w : World) : U256 := field (w.storage INITIALIZING_SLOT) 0 1

/-- `initializing`: an initialisation is in progress. -/
def Initializing (w : World) : Prop := w.initializingByte ≠ 0

instance (w : World) : Decidable w.Initializing := inferInstanceAs (Decidable (_ ≠ _))

/-- A member of `_reserves[asset]`: the slot of the member in the struct, and its place there. -/
def reserve (w : World) (asset : Address) (slot : U256) (byte bytes : Nat) : U256 :=
  field (w.storage (reserveSlot asset + slot)) byte bytes

/-- `_reserves[asset].configuration`, one word. -/
def configuration (w : World) (asset : Address) : U256 := w.storage (reserveSlot asset)

def liquidityIndex (w : World) (asset : Address) : U256 := w.reserve asset 1 0 16
def liquidityRate (w : World) (asset : Address) : U256 := w.reserve asset 1 16 16
def variableBorrowIndex (w : World) (asset : Address) : U256 := w.reserve asset 2 0 16
def variableBorrowRate (w : World) (asset : Address) : U256 := w.reserve asset 2 16 16
def deficit (w : World) (asset : Address) : U256 := w.reserve asset 3 0 16
def lastUpdate (w : World) (asset : Address) : U256 := w.reserve asset 3 16 5
def reserveId (w : World) (asset : Address) : U256 := w.reserve asset 3 21 2
def gracePeriodUntil (w : World) (asset : Address) : U256 := w.reserve asset 3 23 5
def aToken (w : World) (asset : Address) : U256 := w.reserve asset 4 0 20
def variableDebtToken (w : World) (asset : Address) : U256 := w.reserve asset 6 0 20
def accruedToTreasury (w : World) (asset : Address) : U256 := w.reserve asset 8 0 16
def virtualBalance (w : World) (asset : Address) : U256 := w.reserve asset 8 16 16

/-- The word of `_reservesList[i]`, an address. -/
def listed (w : World) (i : U256) : U256 := field (w.storage (reservesListSlot i)) 0 20

/-- A reserve is listed: `_reserves[x].id != 0` or `_reservesList[0] == x`. -/
def Listed (w : World) (asset : Address) : Prop :=
  w.reserveId asset ≠ 0 ∨ w.listed 0 = asset.toU256

instance (w : World) (asset : Address) : Decidable (w.Listed asset) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- `_usersConfig[user]`, one word. -/
def userConfig (w : World) (user : Address) : U256 := w.storage (userConfigSlot user)

/-- `em(user)`: the eMode category of `user`. -/
def eMode (w : World) (user : Address) : U256 :=
  field (w.storage (addrMappingSlot USERS_EMODE user)) 0 1

/-- `_flashLoanPremium`. -/
def premium (w : World) : U256 := field (w.storage PREMIUM_SLOT) 0 16

/-- `_reservesCount`. -/
def reservesCount (w : World) : U256 := field (w.storage COUNT_SLOT) 8 2

/-- The byte of `PM[user][manager]`. -/
def managerByte (w : World) (user manager : Address) : U256 :=
  field (w.storage (managerSlot user manager)) 0 1

/-- `PM[user][manager]`: `manager` is a position manager of `user`. -/
def Manages (w : World) (user manager : Address) : Prop := w.managerByte user manager ≠ 0

instance (w : World) (user manager : Address) : Decidable (w.Manages user manager) :=
  inferInstanceAs (Decidable (_ ≠ _))

/-- The world after `PM[user][manager] = value`. -/
def setManager (w : World) (user manager : Address) (value : Bool) : World :=
  w.storeField (managerSlot user manager) 0 1 (boolWord value)

/-- A member of the first word of `_eModeCategories[id]`. -/
def category (w : World) (id : BitVec 8) (byte bytes : Nat) : U256 :=
  field (w.storage (categorySlot id)) byte bytes

def ltv (w : World) (id : BitVec 8) : U256 := w.category id 0 2
def liquidationThreshold (w : World) (id : BitVec 8) : U256 := w.category id 2 2
def liquidationBonus (w : World) (id : BitVec 8) : U256 := w.category id 4 2
def collateralBitmap (w : World) (id : BitVec 8) : U256 := w.category id 6 16
def isolated (w : World) (id : BitVec 8) : U256 := w.category id 22 1
def borrowableBitmap (w : World) (id : BitVec 8) : U256 :=
  field (w.storage (categorySlot id + 2)) 0 16
def ltvzeroBitmap (w : World) (id : BitVec 8) : U256 :=
  field (w.storage (categorySlot id + 2)) 16 16

/-- The slot of the label of `_eModeCategories[id]`. -/
def labelSlot (id : BitVec 8) : U256 := categorySlot id + 1

end World

/-! ## Strings in storage -/

/-- The number of words that hold the bytes of a string apart from its slot: none up to 31 bytes. -/
def chunks (text : ByteArray) : Nat := if text.size < 32 then 0 else (text.size + 31) / 32

/-- The slot of the `i`-th word of the bytes of a string of 32 bytes or more. -/
def chunkSlot (slot : U256) (i : Nat) : U256 := keccak (wordBytes slot) + natWord i

/-- The word in the slot of a string.

Up to 31 bytes, it holds the bytes at its left and twice the length in its last byte. From 32 bytes
on, it holds twice the length plus one. -/
def stringWord (text : ByteArray) : U256 :=
  if text.size < 32 then loadWord text 0 32 ||| natWord (2 * text.size)
  else natWord (2 * text.size + 1)

/-- The storage holds the string `text` at `slot`, as Solidity lays it out. -/
structure World.HoldsString (w : World) (slot : U256) (text : ByteArray) : Prop where
  head : w.storage slot = stringWord text
  body : ∀ i, i < chunks text → w.storage (chunkSlot slot i) = loadWord text (32 * i) 32

/-! ## Errors -/

/-- The data of a custom error without arguments. -/
def customError (selector : Nat) : ByteArray := encodeCall selector []

def ASSET_NOT_LISTED : ByteArray := customError 0xb77e1e0f
def CALLER_NOT_A_TOKEN : ByteArray := customError 0x93b9ef1f
def CALLER_NOT_POOL_ADMIN : ByteArray := customError 0xcdd36a97
def CALLER_NOT_POOL_CONFIGURATOR : ByteArray := customError 0x44ff885f
def CALLER_NOT_POSITION_MANAGER : ByteArray := customError 0xabd80224
def CALLER_NOT_UMBRELLA : ByteArray := customError 0xc45a7cdd
def EMODE_CATEGORY_RESERVED : ByteArray := customError 0x92842113
def FAILED_CALL : ByteArray := customError 0xd6bda275
def INVALID_ADDRESSES_PROVIDER : ByteArray := customError 0x3b175b87
def REENTRANT_CALL : ByteArray := customError 0x3ee5aeb5
def ZERO_ADDRESS_NOT_VALID : ByteArray := customError 0x3bf95ba7
def ALREADY_INITIALIZED : ByteArray :=
  errorString "Contract instance has already been initialized"
def ADMIN_CANNOT_FALL_BACK : ByteArray :=
  errorString "Cannot call fallback function from the proxy admin"

/-! ## Events -/

/-- An event whose arguments are all indexed: they are topics, and there is no data. -/
def event (emitter : Address) (topic0 : U256) (indexed : List U256) : Log :=
  { address := emitter
    topics := (topic0 :: indexed).map EthLib.Base.U256.toBeBytes
    data := .empty }

/-- `Upgraded(address indexed implementation)`. -/
def upgraded (emitter implementation : Address) : Log :=
  event emitter 0xbc7cd75a20ee27fd9adebab32041f755214dbc6bffa90cc0225b39da2e5c2d3b
    [implementation.toU256]

/-- `PositionManagerApproved(address indexed user, address indexed positionManager)`. -/
def managerApproved (emitter user manager : Address) : Log :=
  event emitter 0x540e692f36c2fa13e7583c4deeffd91ce6bc04f91e7d84f295d9d858372875fc
    [user.toU256, manager.toU256]

/-- `PositionManagerRevoked(address indexed user, address indexed positionManager)`. -/
def managerRevoked (emitter user manager : Address) : Log :=
  event emitter 0x08c92c3870d10c79e9673fecea8f4ff261f8e6b661067d9ca63fd777882bff15
    [user.toU256, manager.toU256]

/-! ## Constants -/

/-- `POOL_REVISION`. -/
def REVISION : Nat := 12

/-- `MAX_NUMBER_RESERVES`. -/
def MAX_RESERVES : Nat := 128

/-- The key of the umbrella in the addresses provider. -/
def UMBRELLA_KEY : U256 := textWord "UMBRELLA"

/-- The key of the mock stable debt token in the addresses provider. -/
def MOCK_STABLE_DEBT_KEY : U256 := textWord "MOCK_STABLE_DEBT"

end AaveV3EthereumVerify.Spec
