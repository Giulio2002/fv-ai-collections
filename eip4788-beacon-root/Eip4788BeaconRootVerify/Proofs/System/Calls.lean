import Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Message
import EthLib.Execution.Proofs.Transactions.Process
import EthLib.Execution.Proofs.Blocks.StorageInvariant
import Eip4788BeaconRootVerify.Spec.System

/-!
# System calls and transactions
-/

namespace Eip4788BeaconRootVerify.Proofs.System.Calls

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Blocks
open EthLib.Execution.Transactions
open Eip4788BeaconRootVerify.Evm
open Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Rules
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Get
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Set
open Eip4788BeaconRootVerify.Spec.System
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Message

/-- Each call at the contract by a caller other than `SYSTEM_ADDRESS` keeps every invariant of its
storage, at every gas. -/
theorem frames_keep {Inv : (EthLib.Base.Bytes32 → U256) → Prop} :
    FramesKeepCodeOn DEPLOYED_ADDRESS CODE TARGET_FORK Nat Inv
      (fun e => ¬Collides CODE e.output ∧ NotCalledBySystem e) := by
  intro bound runChild _ message state substate meter after within hat hcode _ _ good all hrun herr
  have hc : message.caller ≠ SYSTEM_ADDRESS := (all _ (.here _)).2 hat
  have at0 : Start message meter state substate (startFrame message state substate meter) := by
    exact ⟨hcode, by rw [← hcode]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨stopped, ran, hq⟩ := (get_frame (gas := meter) (state := state) (sub := substate) hat hc).runFrame
    (bound := bound) (runChild := runChild) at0 within
  rw [ran] at hrun
  cases hrun
  exact goodAt_of_readsAs good hq.1.1

theorem p_user_transaction_cannot_write : user_transaction_cannot_write := by
  intro env block included tx out hcode h user
  have good : GoodAt DEPLOYED_ADDRESS CODE
      (fun s => s = (TransactionState.ofBlock block).getStorage DEPLOYED_ADDRESS) (.ofBlock block) :=
    ⟨hcode, rfl⟩
  have kept := goodAt_incorporate (goodAt_processTransaction_of_all (by decide) (by decide) codeHyp
    frames_keep h user.noCollision user.notSystem good)
  exact ⟨kept.1, fun slot => congrFun kept.2 _⟩

theorem p_other_system_call_cannot_write : other_system_call_cannot_write := by
  intro env block target calldata out hcode h other
  have good : GoodAt DEPLOYED_ADDRESS CODE
      (fun s => s = (TransactionState.ofBlock block).getStorage DEPLOYED_ADDRESS) (.ofBlock block) :=
    ⟨hcode, rfl⟩
  have kept := goodAt_incorporate (goodAt_systemCall_of_all (by decide) codeHyp frames_keep h
    ⟨fun _ => other.noCollision, fun hg => absurd hg (by decide)⟩ other.notSystem good)
  exact ⟨kept.1, fun slot => congrFun kept.2 _⟩

/-- The protocol's call ends with no error and stores the pair, from the unfolded system call. -/
theorem beaconCall_stores (env : BlockEnvironment TARGET_FORK) (block : BlockState)
    (hcode : SystemDeployed (.ofBlock block)) :
    ∃ out, beaconCall env block = .ok out ∧ out.error = none ∧ out.returnData = .empty ∧
      WritesStorage DEPLOYED_ADDRESS (setPair env.timestamp (rootWord (parentRoot env))
        (storageOf (.ofBlock block) DEPLOYED_ADDRESS)) (.ofBlock block) out.postState := by
  have hacc : (TransactionState.ofBlock block).getCode
      ((TransactionState.ofBlock block).getAccount DEPLOYED_ADDRESS).codeHash = .ok CODE := by
    rw [hcode.1]; exact hcode.2
  have hfirst := prepareFirstFrame_of_value_eq_zero (Meter := Nat) (chainId := env.chainId.toNat)
    (message := systemMessage env DEPLOYED_ADDRESS (rootBytes (parentRoot env)))
    (state := .ofBlock block) (substate := systemSubstate env DEPLOYED_ADDRESS) (paid := ∅)
    rfl rfl hacc (fun _ => codeHyp.noDelegate)
  generalize hF : FirstFrame.ofMeter (Meter := Nat) _ _ _ _ _ = first at hfirst
  have hcode' : HoldsCode DEPLOYED_ADDRESS CODE first.state := by subst hF; exact hcode
  obtain ⟨stopped, ran, ho, -, hq⟩ := (set_frame (msg := first.message) (gas := first.message.gas)
    (state := first.state) (sub := first.substate) (by subst hF; rfl) (by subst hF; rfl)
    (account_isSome hcode')).runFrame (bound := first.message.gas)
      (runChild := processRunner TARGET_FORK first.message.gas)
      (at_startFrame (by subst hF; rfl) first.state first.substate) (Nat.le_refl _)
  have hgas : first.message.gas = SYSTEM_TRANSACTION_GAS := by subst hF; rfl
  have hstat : first.message.isStatic = false := by subst hF; rfl
  have hdata : calldataHead first.message.calldata = rootWord (parentRoot env) := by
    subst hF; exact calldataHead_rootBytes _
  have henv : first.message.blockEnv = env := by subst hF; rfl
  have hstate : first.state = (TransactionState.ofBlock block).recordAccountRead DEPLOYED_ADDRESS := by
    subst hF; rfl
  rcases hq with ⟨he, -, hp, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · have hmap := processMessage_map_val (state := first.state) (substate := first.substate)
      (meter := first.meter) (held := first.held)
      (by subst hF; simp [FirstFrame.ofMeter, systemMessage])
      (by subst hF; simp only [precompileAddress, FirstFrame.ofMeter, systemMessage]; decide +kernel)
      (by subst hF; exact ran)
    rw [Except.map, rollbackOnError_of_error_eq_none he] at hmap
    cases hc : processMessage TARGET_FORK first.message first.state first.substate first.meter first.held with
    | error e => rw [hc] at hmap; cases hmap
    | ok ended =>
      rw [hc] at hmap
      have hv : ended.val = stopped := Except.ok.inj hmap
      have ht : (systemMessage env DEPLOYED_ADDRESS (rootBytes (parentRoot env))).target =
        some DEPLOYED_ADDRESS := rfl
      have hfork : ¬ TARGET_FORK ≥ .glamsterdam := by decide
      simp only [beaconCall, deployed_address_eq, systemCall_unfold, hfork, ite_false,
        processMessageCall_unfold, hfirst, ht, hc, bind, Except.bind, pure, Except.pure]
      refine ⟨_, rfl, ?_⟩
      simp only [CallOutput.ofFrame, hv, he, Option.isSome_none, Bool.false_eq_true, ite_false]
      refine ⟨trivial, ho, ?_⟩
      have := hp.1
      rw [hdata, henv, hstate] at this
      exact this
  · rw [hgas] at h; exact absurd h (by decide)
  · rw [hstat] at h; cases h

theorem p_protocol_call_stores_root : protocol_call_stores_root := by
  intro env block hcode
  obtain ⟨out, h, he, ho, hw⟩ := beaconCall_stores env block hcode
  have hcode' : HoldsCode DEPLOYED_ADDRESS CODE out.postState :=
    holds_of_same (hw.2.2.1 _) hw.2.2.2 hcode
  have joined := goodAt_incorporate (address := DEPLOYED_ADDRESS) (code := CODE)
    (Inv := fun s => s = out.postState.getStorage DEPLOYED_ADDRESS) ⟨hcode', rfl⟩
  exact ⟨out, h, he, ho, joined.1, fun slot => (congrFun joined.2 _).trans (hw.1 slot)⟩

end Eip4788BeaconRootVerify.Proofs.System.Calls
