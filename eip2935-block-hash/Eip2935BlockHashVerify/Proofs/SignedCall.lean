import Eip2935BlockHashVerify.Proofs.UserCall
import EthLib.Cryptography.Proofs.Secp256k1.Recovery

/-!
# A signed example

One example that meets the premises about histories, about the inclusion check and about user
transactions together. The contract starts empty in block 1. The protocol submits the hash of block 1
at the start of block 2. Then a user reads block 1 in a signed transaction, and gets that hash.

The user has private key 1, and signs with the nonce 1. So the public key and the nonce point are both
the generator of the curve, and `Ecdsa.recover_sign` gives the sender with little computation.
-/

set_option autoImplicit false

namespace Eip2935BlockHashVerify.Proofs.SignedCall
open EthLib.Base (Fork Address Hash32)
open EthLib.Cryptography.Secp256k1 (Fp Fn Point Ecdsa.hashToInt Ecdsa.parityId Ecdsa.recover
  Ecdsa.recover_sign)
open EthLib.Execution.Evm
open EthLib.Execution.State (Account BlockState EMPTY_CODE_HASH TransactionState)
open EthLib.Execution.Transactions
open Eip2935BlockHashVerify.Evm
open Eip2935BlockHashVerify.Code.Eip2935BlockHash
open Eip2935BlockHashVerify.Spec.Eip2935BlockHash hiding Ends
open Eip2935BlockHashVerify.Spec.System
open Eip2935BlockHashVerify.Proofs.Eip2935BlockHash Eip2935BlockHashVerify.Proofs.System
open Eip2935BlockHashVerify.Proofs.UserCall

/-! ## The signature -/

/-- The user's public key, which is the generator. -/
abbrev keyX : Fp := 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
@[inherit_doc keyX]
abbrev keyY : Fp := 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

theorem generator_eq : Point.generator = .affine keyX keyY := rfl

theorem mul_one_generator : Point.mul 1 Point.generator = Point.generator := by
  have onCurve := Point.isOnCurve_generator
  rw [← Point.toPoint_inj (Point.isOnCurve_mul 1 onCurve) onCurve, Point.toPoint_mul' 1 onCurve,
    map_one, one_smul]

theorem inverse_one : Fn.inv 1 = 1 := by
  apply Fn.toZMod.injective
  rw [Fn.toZMod_inv, map_one, inv_one]

/-- The user's address, `0x7E5F4552091A69125d5DfCb7b8C2659029395Bdf`. -/
def exampleUser : Address := EthLib.Cryptography.Secp256k1.address keyX keyY

theorem exampleUser_eq :
    exampleUser = Address.ofNat 0x7E5F4552091A69125d5DfCb7b8C2659029395Bdf := by
  decide +kernel

/-- The user reads block 1, with a gas limit of 100,000 and a gas price of 1 gwei. -/
def exampleCall : LegacyTransaction where
  nonce := 0
  gasPrice := 1000000000
  gas := 100000
  «to» := some DEPLOYED_ADDRESS
  value := 0
  data := queryBytes 1
  v := 27
  r := 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
  s := 0x590539421EA227B963956A47876C70D468D26711FC176D38C3E0607BF32F412E

/-- The hash that the user signs. -/
def signedHash : Hash32 := #v[
  0xdf, 0x46, 0xd2, 0xc3, 0x24, 0xc5, 0x6c, 0x0d, 0x0d, 0xf5, 0x07, 0xb1, 0xb8, 0xe5, 0x65, 0xcc,
  0x20, 0xe5, 0x47, 0x1d, 0x7d, 0x91, 0xe4, 0x9b, 0x29, 0xc0, 0x3d, 0xad, 0xac, 0x6d, 0x6a, 0xd7]

theorem exampleCall_input :
    signingInput TARGET_FORK (.legacy exampleCall) = .ok (signedHash, 0) := by
  decide +kernel

theorem exampleCall_range : 0 < (Transaction.legacy exampleCall).r.toNat ∧
    (Transaction.legacy exampleCall).r.toNat < Fn.modulus ∧
    validS TARGET_FORK (Transaction.legacy exampleCall).s.toNat = true := by
  decide +kernel

theorem exampleCall_recovers :
    Ecdsa.recover signedHash (Transaction.legacy exampleCall).r.toNat
      (Transaction.legacy exampleCall).s.toNat 0 = .ok (.affine keyX keyY) := by
  have recovered := Ecdsa.recover_sign 1 1 signedHash (by decide) (x := keyX) (y := keyY)
    (mul_one_generator.trans generator_eq) (by decide +kernel) (by decide +kernel)
    (by rw [inverse_one]; decide +kernel)
  rw [inverse_one, mul_one_generator, generator_eq] at recovered
  have r : (Transaction.legacy exampleCall).r.toNat = keyX.val := by decide +kernel
  have s : (Transaction.legacy exampleCall).s.toNat =
      (1 * (Fin.ofNat Fn.modulus (Ecdsa.hashToInt signedHash) +
        Fin.ofNat Fn.modulus keyX.val * 1)).val := by decide +kernel
  have even : Ecdsa.parityId keyY = 0 := by decide +kernel
  rwa [← s, ← r, even] at recovered

/-- The sender of a transaction, from its signing hash and the key that its signature recovers. -/
theorem recoverSender_of {fork : Fork} {tx : Transaction} {hash : Hash32} {id : Fin 2} {x y : Fp}
    (range : 0 < tx.r.toNat ∧ tx.r.toNat < Fn.modulus ∧ validS fork tx.s.toNat = true)
    (input : signingInput fork tx = .ok (hash, id))
    (recovered : Ecdsa.recover hash tx.r.toNat tx.s.toNat id = .ok (.affine x y)) :
    recoverSender fork tx = .ok (EthLib.Cryptography.Secp256k1.address x y) := by
  rw [recoverSender, ite_eq_left range, input]
  simp only [bind, Except.bind, recovered, pure, Except.pure]

theorem exampleCall_sender :
    recoverSender TARGET_FORK (.legacy exampleCall) = .ok exampleUser :=
  recoverSender_of exampleCall_range exampleCall_input exampleCall_recovers

/-! ## The chain -/

/-- Block 2, with a gas limit of 30,000,000 and a base fee of 7 wei. -/
def exampleEnv : BlockEnvironment TARGET_FORK where
  chainId := 1
  coinbase := default
  number := 2
  gasLimit := 30000000
  timestamp := 0
  difficulty := 0
  blockHashes := []
  baseFeePerGas := fun _ => 7
  prevRandao := fun _ => default
  excessBlobGas := fun _ => 0
  parentBeaconBlockRoot := fun _ => default
  slotNumber := fun _ => 0

/-- The user's account, with 1 ether. -/
def userAccount : Account := { nonce := 0, balance := 1000000000000000000, codeHash := EMPTY_CODE_HASH }

/-- The state after block 1: the contract with empty storage, and the user. -/
def exampleBlock : BlockState :=
  .mk { deployedBlock.preState with
      accounts := deployedBlock.preState.accounts.insert exampleUser userAccount } ∅ ∅ ∅ ∅

theorem exampleUser_ne : exampleUser ≠ DEPLOYED_ADDRESS ∧ exampleUser ≠ SYSTEM_ADDRESS := by
  rw [exampleUser_eq]
  decide

theorem exampleBlock_deployed : SystemDeployed (.ofBlock exampleBlock) := by
  show (TransactionState.getAccount _ _).codeHash = pinnedHash ∧
    TransactionState.getCode _ pinnedHash = .ok CODE
  constructor
  · simp [TransactionState.getAccount, TransactionState.getAccountOptional, TransactionState.ofBlock,
      exampleBlock, deployedBlock, EthLib.Execution.State.State.getAccountOptional,
      Std.ExtTreeMap.getElem_insert, exampleUser_ne.1]
  · simp [TransactionState.getCode, TransactionState.ofBlock, exampleBlock, deployedBlock,
      pinnedHash_ne, EthLib.Execution.State.State.getCode]

theorem exampleBlock_empty (slot : EthLib.Base.U256) :
    contractStorage (.ofBlock exampleBlock) slot = 0 := by
  simp [contractStorage, storageOf, TransactionState.getStorage, TransactionState.ofBlock,
    exampleBlock, deployedBlock, EthLib.Execution.State.State.getStorage,
    EthLib.Execution.State.StorageMap.slot]

theorem exampleBlock_user :
    (TransactionState.ofBlock exampleBlock).getAccountOptional exampleUser = some userAccount := by
  simp [TransactionState.getAccountOptional, TransactionState.ofBlock, exampleBlock,
    EthLib.Execution.State.State.getAccountOptional]

/-- All ether of the example is the user's. -/
theorem exampleBlock_supply :
    (TransactionState.ofBlock exampleBlock).supply = 1000000000000000000 := by
  rw [TransactionState.supply_eq_sum (addresses := [exampleUser]) (by simp)]
  · simp [TransactionState.balanceOf, TransactionState.getAccount, exampleBlock_user, userAccount]
  · intro address
    contrapose
    intro other
    have user : exampleUser ≠ address := by rintro rfl; simp at other
    simp only [TransactionState.balanceOf, TransactionState.getAccount,
      TransactionState.getAccountOptional, TransactionState.ofBlock, exampleBlock, deployedBlock,
      EthLib.Execution.State.State.getAccountOptional, Std.ExtTreeMap.getElem?_insert]
    by_cases h : DEPLOYED_ADDRESS = address <;>
      simp [user, h, EthLib.Execution.State.EMPTY_ACCOUNT]

/-- The user's transaction passes the inclusion check in block 2, while the user's account is as
above. -/
theorem exampleCall_checked {state : TransactionState}
    (user : state.getAccountOptional exampleUser = some userAccount) :
    checkInclusion 1 exampleEnv .zero state (.legacy exampleCall) =
      .ok ⟨exampleUser, 21140, 1000000000, 0⟩ := by
  have account : state.getAccount exampleUser = userAccount := by
    rw [TransactionState.getAccount, user]; rfl
  exact checkInclusion_eq_result (chainId := 1) (env := exampleEnv) (used := .zero)
    (state := state) (tx := .legacy exampleCall)
    { chainOk := by decide +kernel
      sender := exampleUser
      senderOk := exampleCall_sender
      intrinsicGas := 21140
      intrinsicGasOk := by
        rw [validateTransaction_sender_of_lt_glamsterdam (by decide) exampleUser 0]
        decide +kernel
      gasOk := by decide +kernel
      stateGasOk := fun h => absurd h (by decide)
      blobGasOk := Nat.zero_le _
      baseFeeOk := by decide +kernel
      contentsOk := rfl
      blobFeeOk := fun h => absurd h (by decide)
      nonceOk := by rw [account]; rfl
      balanceOk := by rw [account]; decide +kernel
      code := .empty
      codeOk := by rw [account]; simp [TransactionState.getCode, userAccount]
      eoaOk := .inl (by rw [account]; rfl) }

/-- The submitted hash is no Keccak-256 collision with the pinned code. -/
theorem exampleHash_apart : ¬Collides CODE (hashBytes (Vector.replicate 32 0x11)) :=
  fun collision => by
    have := collision.2
    revert this
    decide +kernel

/-- **The example.** The contract starts empty in block 1. The protocol submits the hash of block 1
at the start of block 2. In block 2, a signed transaction of a user passes EthLib's inclusion check,
reads block 1, and gets that hash. -/
theorem user_reads_submitted_hash :
    ∃ (env : BlockEnvironment TARGET_FORK) (block : BlockState) (chainId : UInt64) (used : BlockGas)
      (included : Included) (tx : Transaction) (out : TransactionOutput),
      History (fun _ => Vector.replicate 32 0x11) 1 (fun _ => 0) 2 block ∧ env.number = 2 ∧
      checkInclusion chainId env used (.ofBlock block) tx = .ok included ∧
      UserTransaction env block included tx out ∧ tx.to = some DEPLOYED_ADDRESS ∧
      tx.data = queryBytes 1 ∧ out.error = none ∧
      out.messageOutput = hashBytes (Vector.replicate 32 0x11) := by
  obtain ⟨called, call, -, -, writes⟩ := f1_protocol_call exampleEnv exampleBlock
    (Vector.replicate 32 0x11) exampleBlock_deployed (by decide) (by decide)
  have hist : History (fun _ => Vector.replicate 32 0x11) 1 (fun _ => 0) 2 called.block :=
    .submit (.start exampleBlock_deployed exampleBlock_empty) rfl (by decide) call
  obtain ⟨deployed, storage⟩ := i2_ring_buffer _ _ _ _ _ hist
  -- The protocol's call leaves every account as it was, so the user still passes the check.
  have accounts := writes.2.2.1
  have checked := exampleCall_checked ((accounts exampleUser).trans exampleBlock_user)
  have supply : (TransactionState.ofBlock called.block).supply < 2 ^ 256 := by
    rw [TransactionState.supply_eq_of_getAccountOptional accounts, exampleBlock_supply]
    decide
  -- The read is accepted, and its word is the submitted hash.
  have accepted : Accepted 2 (queryBytes 1) :=
    (accepted_queryBytes (by decide) (by decide)).2 ⟨by decide, by decide⟩
  obtain ⟨-, asked⟩ := queryBytes_spec (n := 1) (by decide)
  have word : wordBytes (answer (.ofBlock called.block) (queryBytes 1)) =
      hashBytes (Vector.replicate 32 0x11) := by
    rw [answer, storage, ring_of_window _ _ (by decide) accepted (by rw [asked]),
      (hashBytes_spec _).2]
  obtain ⟨out, run, ends⟩ := direct_call_answers deployed (by decide) (by decide) checked
    exampleUser_ne.2 rfl rfl rfl (by decide +kernel) supply
  refine ⟨exampleEnv, called.block, 1, .zero, _, _, out, hist, rfl, checked,
    userTransaction_of_direct deployed (by decide) (by decide) exampleUser_ne.2 rfl rfl
      (data_size_lt checked) (fun _ => word ▸ exampleHash_apart) run, rfl, rfl, ?_⟩
  rcases ends with ⟨-, ok, returned⟩ | ⟨rejected, -⟩
  · exact ⟨ok, returned.trans word⟩
  · exact absurd rejected ((accepted_iff_not_rejected (by decide) _).1 accepted)

end Eip2935BlockHashVerify.Proofs.SignedCall
