import Eip4788BeaconRootVerify.Proofs.System.Retention
import Eip4788BeaconRootVerify.Proofs.System.WholeBlock

/-!
# A lookup that another contract makes

The theorems about lookups in the middle of a transaction assume `UserTransaction`. The other
witnesses meet it with direct calls only, and there no frame sends a message.

`p_nested_lookup` closes this gap. In one concrete block a user calls a small contract, the wrapper.
It asks for the root of the block with `STATICCALL` and passes the answer on. The transaction meets
`UserTransaction` and returns the root.
-/

namespace Eip4788BeaconRootVerify.Proofs.System.NestedLookup

open EthLib.Base (Fork U256 Address Bytes32 Hash32 toAddressMasked bind_ok_iff)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Blocks
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.Logic.NatCode
open EthLib.Execution.State (Account BlockState EMPTY_CODE_HASH TransactionState)
open EthLib.Execution.Transactions
open Eip4788BeaconRootVerify.Evm
open Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.System
open Eip4788BeaconRootVerify.Proofs.KeepsOutput
open Eip4788BeaconRootVerify.Proofs.OneFrame
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Rules
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Get
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Message
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.NoCalls (contract_sends_nothing)
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Example
open Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Floors (R T)
open Eip4788BeaconRootVerify.Proofs.System.Chain (p_end_to_end_storage)
open Eip4788BeaconRootVerify.Proofs.System.CodeHashes
open Eip4788BeaconRootVerify.Proofs.System.Retention (chain_exists)
open Eip4788BeaconRootVerify.Proofs.System.Transactions (buyGas_runs settleGas_runs)
open Eip4788BeaconRootVerify.Proofs.System.WholeBlock (lookup_setPair words_apart)

/-! ## The wrapper -/

/-- The 37 bytes of the wrapper, as one number:

    PUSH0 CALLDATALOAD PUSH0 MSTORE
    PUSH1 32 PUSH0 PUSH1 32 PUSH0 PUSH20 DEPLOYED_ADDRESS GAS STATICCALL
    PUSH1 32 PUSH0 RETURN

It does not look at the success flag of its call, which a real wrapper has to do. -/
def WRAPPER_NAT : Nat :=
  0x5f355f5260205f60205f73000f3df6d732807ef1319fb7b8bb8522d0beac025afa60205ff3

@[irreducible] def WRAPPER : ByteArray := ofNat WRAPPER_NAT 37

/-- The address of the wrapper. -/
abbrev WRAPPER_ADDRESS : Address := Address.ofNat 0xca11e4

theorem WRAPPER_eq : WRAPPER = ofNat WRAPPER_NAT 37 := by unfold WRAPPER; rfl

theorem size_WRAPPER : WRAPPER.size = 37 := by rw [WRAPPER_eq, size_ofNat]

theorem getElem_WRAPPER (i : Nat) (h : i < WRAPPER.size) :
    WRAPPER[i] = natByte WRAPPER_NAT 37 i := by
  revert h; rw [WRAPPER_eq]; exact getElem_ofNat _ _ i

theorem pushData_WRAPPER (pc k : Nat) :
    pushData WRAPPER pc k = pushData (ofNat WRAPPER_NAT 37) pc k := by rw [WRAPPER_eq]

macro "wrapper_fact" : tactic =>
  `(tactic| evm_code [getElem_WRAPPER, pushData_WRAPPER, size_WRAPPER, WRAPPER_NAT])
macro "wrapper_step" : tactic =>
  `(tactic| evm_step [getElem_WRAPPER, pushData_WRAPPER, size_WRAPPER, WRAPPER_NAT])

/-- The frame makes a lookup that succeeds: its next step sends a message to the contract, and that
message ends with no error. -/
def LooksUp (sender : Evm TARGET_FORK Nat) : Prop :=
  sender.running = true ∧ ∃ caller message resume ended,
    step TARGET_FORK sender = .ok (.child caller message resume) ∧
      message.currentTarget = DEPLOYED_ADDRESS ∧
      processMessage (Meter := Nat) TARGET_FORK message caller.state caller.substate.child =
        .ok ended ∧ ended.val.error = none

/-! ## A call that sends no message keeps the output too -/

theorem popCallOperands_out {kind : CallKind} {evm after : Evm TARGET_FORK Nat}
    {call : CallOperands} (h : popCallOperands kind evm = .ok (call, after)) :
    after.output = evm.output := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h4, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h5, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h6, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h7, h⟩ := bind_ok_iff.mp h
  cases h
  have o3 := by
    unfold popCallValue at h3
    split at h3
    · exact popWord_out h3
    · cases h3; rfl
  exact (popWord_out h7).trans ((popWord_out h6).trans ((popWord_out h5).trans
    ((popWord_out h4).trans (o3.trans ((popWord_out h2).trans (popWord_out h1))))))

theorem accessDelegation_out {evm after : Evm TARGET_FORK Nat} {address : Address} {known : Nat}
    {callee : Callee} (h : accessDelegation evm address known = .ok (callee, after)) :
    after.output = evm.output := by
  unfold accessDelegation bindDelegation at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  dsimp only at h
  split at h
  · rename_i delegate _
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    cases h
    exact accessAddress_out delegate
  · cases h; rfl

theorem payCall_out {evm after : Evm TARGET_FORK Nat} {kind : CallKind} {call : CallOperands}
    {a b c d : Nat} (h : payCall kind call a b c evm = .ok (d, after)) :
    after.output = evm.output := by
  rw [payCall_eq] at h
  split at h
  · obtain ⟨_, h1, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, h2, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, h3, h⟩ := bind_ok_iff.mp h
    cases h
    exact (chargeGas_out h3).trans ((chargeStateGas_out h2).trans (chargeGas_out h1))
  · obtain ⟨_, h1, h⟩ := bind_ok_iff.mp h
    cases h
    exact chargeGas_out h1

theorem callStep_out {kind : CallKind} {evm after : Evm TARGET_FORK Nat}
    (h : callStep kind evm = .ok (.next after)) : StopsOrKeeps evm after := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, popped⟩, h1, h⟩ := bind_ok_iff.mp h
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h; cases h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨_, c⟩
  swap; · cases c; exact .inl rfl
  obtain ⟨⟨callee, accessed⟩, h2, h⟩ := bind_ok_iff.mp h
  dsimp only at h
  rcases keepReads_eq_ok h with h | ⟨_, c⟩
  swap; · cases c; exact .inl rfl
  obtain ⟨⟨subCall, paid⟩, h3, h⟩ := bind_ok_iff.mp h
  rcases (finishCall_eq_ok h).2 with ⟨_, c, -, h⟩ | ⟨-, -, c⟩ <;> cases c
  obtain ⟨_, h4, h⟩ := bind_ok_iff.mp h
  cases h
  have o4 := pushWord_out h4
  have o2 : accessed.output = popped.output :=
    (accessDelegation_out h2).trans (accessAddress_out (evm := popped) call.address)
  exact .inr (o4.trans ((payCall_out h3).trans (o2.trans (popCallOperands_out h1))))

/-! ## The frames of the wrapper -/

section
variable {msg : Message TARGET_FORK} {gas : Nat} {state : TransactionState} {sub : Substate}
  {t root : U256}

/-- The wrapper gets ready for its call: it copies the timestamp to memory. -/
theorem to_call (hg : 20000 ≤ gas) :
    Hoare TARGET_FORK (At WRAPPER msg 0 [] .empty gas state sub .empty)
      (At WRAPPER msg 32 [BitVec.ofNat 256 (gas - 28), DEPLOYED_ADDRESS.toU256, 0, 32, 0, 32]
        (wordBytes (calldataHead msg.calldata)) (gas - 28) state sub .empty) := by
  have hfork : Fork.fusaka ≤ TARGET_FORK := by decide
  iterate 3 wrapper_step
  refine Triple.seq (mstore (by wrapper_fact) (by wrapper_fact)
    (by rw [grow_word]; dsimp only; omega)) ?_
  rw [grow_word]
  dsimp only
  rw [show BitVec.toNat (0 : U256) = 0 from rfl,
    memoryWrite_whole (by rw [size_memoryExtend, size_wordBytes]; rfl)]
  evm_tidy
  iterate 6 wrapper_step
  rw [show (339909022928299415537769066420252604268194818#256 : U256) = DEPLOYED_ADDRESS.toU256
    by decide +kernel]
  exact Triple.of_imp fun _ h => h

theorem masked : toAddressMasked DEPLOYED_ADDRESS.toU256 = DEPLOYED_ADDRESS := by decide +kernel

/-- The `STATICCALL` at offset 32 sends a lookup to the contract. It succeeds, and the wrapper goes
on with the root in its memory. -/
theorem the_call {sender : Evm TARGET_FORK Nat} (hcode : HoldsCode DEPLOYED_ADDRESS CODE state)
    (hout : msg.currentTarget ≠ SYSTEM_ADDRESS) (hdepth : msg.depth = 0)
    (hp : msg.txEnv.precompiles = some) (hg : 20000 ≤ gas) (hg' : gas < 2 ^ 256)
    (stored : lookup (storageOf state DEPLOYED_ADDRESS) (wordBytes t) = some root)
    (hat : At WRAPPER msg 32
      [BitVec.ofNat 256 (gas - 28), DEPLOYED_ADDRESS.toU256, 0, 32, 0, 32] (wordBytes t)
      (gas - 28) state sub .empty sender) :
    ∃ caller message resume, step TARGET_FORK sender = .ok (.child caller message resume) ∧
      RunsContract message ∧ message.caller = msg.currentTarget ∧
      HoldsCode DEPLOYED_ADDRESS CODE caller.state ∧
      answer DEPLOYED_ADDRESS caller.state message.calldata = some root ∧
      ∃ ended, processMessage (Meter := Nat) TARGET_FORK message caller.state
          caller.substate.child = .ok ended ∧ ReturnsWord root ended.val ∧
        ∃ after g st ss, resume ended.val = .ok after ∧ 5 ≤ g ∧
          At WRAPPER msg 33 [1] (wordBytes root) g st ss (wordBytes root) after := by
  obtain ⟨hc, hj, hm, hpc, hst, hmem, hgas, hrun, herr, ho, hs, hss, hrd⟩ := hat
  subst hs hss
  have hacc : sender.state.getCode
      (sender.state.getAccount (toAddressMasked DEPLOYED_ADDRESS.toU256)).codeHash =
        .ok CODE := by
    rw [masked, hcode.1]; exact hcode.2
  have grow : extendMemory sender.memory.size [((0 : U256), 32), (0, 32)] = ⟨0, 0⟩ := by
    rw [hmem, size_wordBytes]; decide +kernel
  generalize hcb : callBaseCost TARGET_FORK
    (AccessKind.of (toAddressMasked DEPLOYED_ADDRESS.toU256) sender.substate.accessedAddresses) = cb
  have price : cb ≤ 2600 := by
    rw [← hcb]; unfold AccessKind.of; split <;> decide
  obtain ⟨stack, hstack, h⟩ := callStep_staticcall (evm := sender) (by decide) hst hacc
    (fun _ => codeHyp.noDelegate) (by rw [hm, hdepth]; decide)
    (by rw [grow, hgas, hcb]; dsimp only; omega)
  rw [grow, hcb, hgas] at h
  dsimp only at h
  rw [show (BitVec.ofNat 256 (gas - 28)).toNat = gas - 28 by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]] at h
  -- The contract gets enough gas for a lookup, and the wrapper keeps enough to return.
  obtain ⟨paid, hpaid⟩ : ∃ paid,
      paid = messageCallGas TARGET_FORK 0 (gas - 28) (gas - 28) 0 cb := ⟨_, rfl⟩
  have enough : 4320 ≤ paid.subCall ∧ paid.cost + 5 ≤ gas - 28 := by
    have fits : cb + 0 ≤ gas - 28 := by omega
    have late : TARGET_FORK ≥ Fork.tangerineWhistle := by decide
    rw [hpaid]
    simp only [messageCallGas, messageCallGasUsing, maxMessageCallGas, late, fits, and_self,
      ite_true]
    omega
  rw [← hpaid] at h
  generalize hcaller : callerFrame (fork := TARGET_FORK) (Meter := Nat) _ 0 = caller at h
  have f1 : caller.state =
      (sender.state.recordAccountRead (toAddressMasked DEPLOYED_ADDRESS.toU256)).recordAccountRead
        sender.message.currentTarget := by rw [← hcaller]; rfl
  have f2 : caller.message = msg := by rw [← hcaller, ← hm]; rfl
  have f3 : caller.memory = wordBytes t := by rw [← hcaller, ← hmem]; exact memoryExtend_zero _
  have f4 : caller.gas = gas - 28 - paid.cost := by rw [← hcaller]; rfl
  have f5 : caller.stack.val = [] := by rw [← hcaller]; exact hstack
  have f6 : caller.code = WRAPPER := by rw [← hcaller, ← hc]; rfl
  have f7 : caller.validJumpDestinations = validJumpDestinations WRAPPER := by
    rw [← hcaller, ← hj]; rfl
  have f8 : caller.pc = 32 := by rw [← hcaller, ← hpc]; rfl
  have f9 : caller.running = true := by rw [← hcaller, ← hrun]; rfl
  have f10 : caller.error = none := by rw [← hcaller, ← herr]; rfl
  have f11 : caller.output = .empty := by rw [← hcaller, ← ho]; rfl
  have byte : WRAPPER[32]'(by rw [size_WRAPPER]; decide) = 0xfa := by wrapper_fact
  have hstep : step TARGET_FORK sender = callStep .staticcall sender :=
    step_of_messageInstruction (by rw [hc, hpc, size_WRAPPER]; decide)
      (by simp only [hc, hpc, byte]; exact ofByte_of_decode rfl (by decide))
      instruction_staticcall (messageInstruction_staticcall (by decide))
  rw [masked] at h f1
  generalize hmsg : callMessage (fork := TARGET_FORK) (Meter := Nat) .staticcall _ _ _ _ caller =
    message at h
  have runs : RunsContract message := by
    rw [← hmsg]; exact ⟨rfl, rfl, rfl, rfl, by rw [← hp, ← f2]; rfl⟩
  have from_wrapper : message.caller = msg.currentTarget := by rw [← hmsg, ← f2]; rfl
  have hcode' : HoldsCode DEPLOYED_ADDRESS CODE caller.state := by rw [f1]; exact hcode
  have hdata : message.calldata = wordBytes t := by
    rw [← hmsg]
    show memoryReadBytes caller.memory 0 32 = _
    rw [f3]
    have := memoryReadBytes_whole (memory := wordBytes t)
    rwa [size_wordBytes] at this
  have hanswer : answer DEPLOYED_ADDRESS caller.state message.calldata = some root := by
    rw [answer_eq_lookup (by rw [hdata, size_wordBytes]; decide), hdata,
      show storageOf caller.state DEPLOYED_ADDRESS = storageOf sender.state DEPLOYED_ADDRESS from
        funext fun slot => by rw [f1]; rfl]
    exact stored
  obtain ⟨ended, hended, hans⟩ := read_runs (sub := caller.substate.child) runs
    (by rw [from_wrapper]; exact hout) hcode' (by rw [← hmsg]; exact fun _ hv => absurd rfl hv)
    (by rw [← hmsg]; exact enough.1) hanswer
  obtain ⟨after, hres, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -, -, a13⟩ :=
    resumeCall_eq (caller := caller) (child := ended.val) (o := 0) (osz := 32)
      (by rw [f5]; decide)
  refine ⟨caller, message, _, hstep.trans h, runs, from_wrapper, hcode', hanswer, ended, hended,
    hans, after, after.gas, after.state, after.substate, hres, by rw [a7, f4]; omega,
    a1.trans f6, a2.trans f7, a3.trans f2, a4.trans (by rw [f8]), ?_, ?_, rfl, a8.trans f9,
    a9.trans f10, a10.trans f11, rfl, rfl, a13.trans hans.2⟩
  · rw [a5, f5, hans.1]; rfl
  · rw [a6, f3, hans.2, size_wordBytes]
    show memoryWrite (wordBytes t) 0 ((wordBytes root).extract 0 32) = _
    rw [show (wordBytes root).extract 0 32 = wordBytes root by
      rw [← size_wordBytes root]; exact ByteArray.extract_zero_size]
    exact memoryWrite_whole (by rw [size_wordBytes, size_wordBytes])

/-- The wrapper returns the root that its call left in memory. -/
theorem to_return (hg : 5 ≤ gas) :
    Spec TARGET_FORK (At WRAPPER msg 33 [1] (wordBytes root) gas state sub (wordBytes root))
      fun evm => evm.error = none ∧ evm.output = wordBytes root := by
  have hfork : Fork.fusaka ≤ TARGET_FORK := by decide
  iterate 2 wrapper_step
  have fits : extendMemory (wordBytes root).size [((0 : U256), 32#256)] = ⟨0, 0⟩ :=
    extendMemory_of_le (by rw [size_wordBytes]; decide)
  refine Spec.consequence (Logic.return (by wrapper_fact) (by wrapper_fact)
    (by rw [fits]; exact Nat.zero_le _)) (fun _ h => h) ?_
  rintro evm ⟨-, he, ho, -⟩
  refine ⟨by simpa using he, ?_⟩
  rw [ho, fits]
  dsimp only
  rw [memoryExtend_zero]
  conv => rhs; rw [← memoryReadBytes_whole (memory := wordBytes root)]
  rw [size_wordBytes]
  rfl

end

/-! ## The frames that a run reaches -/

section
variable {a b r : Evm TARGET_FORK Nat}

/-- What a frame reaches lies on its path to `b`, or `b` reaches it. -/
theorem split_path (path : Reaches (Step TARGET_FORK) a b)
    (h : RunReaches TARGET_FORK Nat (.frame a) r) :
    (Reaches (Step TARGET_FORK) a r ∧ Reaches (Step TARGET_FORK) r b) ∨
      RunReaches TARGET_FORK Nat (.frame b) r := by
  induction path with
  | refl => exact .inr h
  | step hs rest ih =>
    cases h with
    | here => exact .inl ⟨.refl _, .step hs rest⟩
    | next running hstep tail =>
      cases hs with
      | next _ h' =>
        rw [hstep] at h'; cases h'
        rcases ih tail with ⟨h1, h2⟩ | h1
        · exact .inl ⟨.step (.next running hstep) h1, h2⟩
        · exact .inr h1
      | halt _ h' _ => rw [hstep] at h'; cases h'
    | childRun _ hstep _ => exact (hs.not_child hstep).elim
    | childTail _ hstep _ _ _ => exact (hs.not_child hstep).elim

/-- A running frame at the end of a path is reached. -/
theorem reaches_of_path (path : Reaches (Step TARGET_FORK) a b) (running : b.running = true) :
    RunReaches TARGET_FORK Nat (.frame a) b := by
  induction path with
  | refl => exact .here _
  | step hs rest ih =>
    cases hs with
    | next running' h' => exact .next running' h' (ih running)
    | halt _ _ _ =>
      rw [rest.eq_of_stopped Step.running rfl] at running
      cases running

theorem no_create : ∀ i : Fin 37,
    natByte WRAPPER_NAT 37 i ≠ 0xf0 ∧ natByte WRAPPER_NAT 37 i ≠ 0xf5 := by decide +kernel

theorem create_bytes : ∀ n : Fin 256,
    (Op.ofByte TARGET_FORK (UInt8.ofFin n) = some .create → UInt8.ofFin n = 0xf0) ∧
      (Op.ofByte TARGET_FORK (UInt8.ofFin n) = some .create2 → UInt8.ofFin n = 0xf5) := by
  decide +kernel

/-- A step of the wrapper with no message stops it, or keeps its output. -/
theorem quiet_step (hc : a.code = WRAPPER) (h : Step TARGET_FORK a b) :
    b.message = a.message ∧ b.code = WRAPPER ∧ (b.running = true → b.output = a.output) := by
  cases h with
  | halt _ _ _ => exact ⟨rfl, hc, fun h => absurd h (by simp [exceptionalHalt])⟩
  | next running h =>
    have same := stepRules_messageCode.step h
    refine ⟨same.1, same.2.trans hc, fun hb => ?_⟩
    suffices StopsOrKeeps a b by
      rcases this with k | k
      · rw [k] at hb; cases hb
      · exact k
    rcases step_eq_ok_iff.mp h with
      ⟨-, e⟩ | ⟨within, op, decoded, ⟨run, after, hop, hr, e⟩ | ⟨run, -, hcall, hr⟩⟩
    · cases e; exact .inl rfl
    · cases e; exact instruction_out hop hr
    · have hbyte : a.code[a.pc] = natByte WRAPPER_NAT 37 a.pc := by
        simp only [hc]; exact getElem_WRAPPER _ _
      obtain ⟨n0, n5⟩ := no_create ⟨a.pc, by rw [hc, size_WRAPPER] at within; exact within⟩
      obtain ⟨c0, c5⟩ := create_bytes a.code[a.pc].toFin
      rw [UInt8.ofFin_toFin] at c0 c5
      cases op <;> try (cases hcall; done)
      case create => exact absurd (hbyte ▸ c0 decoded) n0
      case create2 => exact absurd (hbyte ▸ c5 decoded) n5
      all_goals (cases hcall; exact callStep_out hr)

theorem quiet_path (hc : a.code = WRAPPER) (ho : a.output = .empty)
    (path : Reaches (Step TARGET_FORK) a b) :
    b.message = a.message ∧ (b.running = true → b.output = .empty) := by
  induction path with
  | refl => exact ⟨rfl, fun _ => ho⟩
  | @step a m b hs rest ih =>
    obtain ⟨h1, h2, h3⟩ := quiet_step hc hs
    cases hm : m.running with
    | true =>
      obtain ⟨i1, i2⟩ := ih h2 ((h3 hm).trans ho)
      exact ⟨i1.trans h1, i2⟩
    | false =>
      rw [rest.eq_of_stopped Step.running hm]
      exact ⟨h1, fun h => absurd h (by rw [hm]; decide)⟩

/-- Each frame of a lookup has no output, or the root. -/
theorem read_frames {message : Message TARGET_FORK} {state : TransactionState} {sub : Substate}
    {gas : Nat} {root : U256} (run : RunsContract message) (hc : message.caller ≠ SYSTEM_ADDRESS)
    (hcode : HoldsCode DEPLOYED_ADDRESS CODE state)
    (ha : answer DEPLOYED_ADDRESS state message.calldata = some root)
    (h : RunReaches TARGET_FORK Nat (.call message state sub gas) r) :
    r.message = message ∧ (r.output = .empty ∨ r.output = wordBytes root) := by
  obtain ⟨entry, entrySub, entered, hm, -, path, o⟩ :=
    reached_message (by rw [run.code]; exact contract_sends_nothing) h
  refine ⟨hm, ?_⟩
  cases hr : r.running with
  | true => exact .inl (o hr)
  | false =>
    have start : Start message gas entry entrySub (startFrame message entry entrySub gas) :=
      ⟨run.code, by rw [← run.code]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have same : storageOf entry DEPLOYED_ADDRESS = storageOf state DEPLOYED_ADDRESS :=
      funext fun slot => congrFun (keepsAt_entered codeHyp entered hcode).2 _
    obtain ⟨-, -, q⟩ := stopped_meets (get_frame run.currentTarget hc) start path hr
    rw [answer_congr same, ha] at q
    rcases q with ⟨_, e, q⟩ | ⟨-, q⟩ | ⟨q, -⟩
    · cases e; exact .inr q.2
    · exact .inl q.2
    · exact .inl q.2

end

/-! ## A whole run of the wrapper -/

section
variable {msg : Message TARGET_FORK} {state : TransactionState} {sub : Substate} {root : U256}

/-- From its first frame, the wrapper runs to its end and returns the root. Its frames, and those of
the contract, have no output or the root. One of them makes the lookup. -/
theorem wrapper_run {gas : Nat} {first : Evm TARGET_FORK Nat}
    (hcode : HoldsCode DEPLOYED_ADDRESS CODE state) (hout : msg.currentTarget ≠ SYSTEM_ADDRESS)
    (hdepth : msg.depth = 0) (hp : msg.txEnv.precompiles = some) (hg : 20000 ≤ gas)
    (hg' : gas < 2 ^ 256) (stored : lookup (storageOf state DEPLOYED_ADDRESS)
      (wordBytes (calldataHead msg.calldata)) = some root)
    (start : At WRAPPER msg 0 [] .empty gas state sub .empty first) :
    (∃ last, last.error = none ∧ last.output = wordBytes root ∧
      ∀ bound (within : GasMeter.gasHeld first.gas ≤ bound),
        runFrame (step TARGET_FORK) (step_decreases TARGET_FORK) bound
          (processRunner TARGET_FORK bound) first within = .ok last) ∧
    (∀ r, RunReaches TARGET_FORK Nat (.frame first) r →
      (r.message = msg ∨ r.message.caller = msg.currentTarget) ∧
        (r.output = .empty ∨ r.output = wordBytes root)) ∧
    ∃ r, RunReaches TARGET_FORK Nat (.frame first) r ∧ LooksUp r := by
  obtain ⟨sender, path, hat⟩ := to_call (sub := sub) (state := state) (msg := msg) hg first start
  have running : sender.running = true := hat.2.2.2.2.2.2.2.1
  obtain ⟨caller, message, resume, sent, run, hcaller, hcode', ha, ended, hended, hans, after, g,
    st, ss, resumed, hg5, hat'⟩ := the_call hcode hout hdepth hp hg hg' stored hat
  obtain ⟨last, path', stopped, he, ho⟩ := to_return hg5 after hat'
  have quiet := fun {r} => quiet_path (b := r) start.1 start.2.2.2.2.2.2.2.2.2.1
  have quiet' := fun {r} => quiet_path (b := r) hat'.1 hat'.2.2.2.2.2.2.2.2.2.1
  have own := start.2.2.1
  have own' := hat'.2.2.1
  have target : message.target ≠ none := by rw [run.target]; simp
  refine ⟨⟨last, he, ho, fun bound within => ?_⟩, fun r hr => ?_,
    sender, reaches_of_path path running, running, caller, message, resume, ended, sent,
    run.currentTarget, hended, hans.1⟩
  · -- The loop runs to the call, takes the answer, and runs to the end.
    have lt : message.gas < bound := Nat.lt_of_lt_of_le
      (step_decreases TARGET_FORK running sent).1
      (Nat.le_trans (path.gasHeld_le Step.gasHeld_le) within)
    have ran : processRunner TARGET_FORK bound caller message lt = .ok ended := by
      simp only [processRunner, run.target]; exact hended
    exact (runFrame_eq_of_reaches Step.gasHeld_le Step.runFrame_eq path within).trans
      ((runFrame_of_step_eq_child running sent lt ran resumed).trans
        (runFrame_of_reaches path' stopped _))
  · rcases split_path path hr with ⟨there, rest⟩ | hr
    · -- A frame before the call.
      obtain ⟨m, o⟩ := quiet there
      refine ⟨.inl (m.trans own), .inl (o ?_)⟩
      cases h : r.running with
      | true => rfl
      | false => rw [rest.eq_of_stopped Step.running h, h] at running; cases running
    · cases hr with
      | here => exact ⟨.inl hat.2.2.1, .inl hat.2.2.2.2.2.2.2.2.2.1⟩
      | next _ h' _ => rw [sent] at h'; cases h'
      | childRun _ h' run' =>
        -- A frame of the contract.
        rw [sent] at h'; cases h'
        rw [BurnStart.child_eq_call target] at run'
        obtain ⟨m, o⟩ := read_frames run (by rw [hcaller]; exact hout) hcode' ha run'
        exact ⟨.inr (by rw [m]; exact hcaller), o⟩
      | childTail _ h' burns resumed' tail =>
        -- A frame after the call.
        rw [sent] at h'; cases h'
        rw [BurnStart.child_eq_call target] at burns
        obtain ⟨log, burns'⟩ := (processMessage_runBurns _).1 _ _ _ _ _ rfl _ hended
        cases burns'.ended_eq burns
        rw [resumed] at resumed'; cases resumed'
        rcases split_path path' tail with ⟨there, rest⟩ | tail
        · obtain ⟨m, o⟩ := quiet' there
          refine ⟨.inl (m.trans own'), ?_⟩
          cases h : r.running with
          | true => exact .inl (o h)
          | false => rw [← rest.eq_of_stopped Step.running h]; exact .inr ho
        · cases tail with
          | here => exact ⟨.inl ((quiet' path').1.trans own'), .inr ho⟩
          | next running' _ _ => rw [stopped] at running'; cases running'
          | childRun running' _ _ => rw [stopped] at running'; cases running'
          | childTail running' _ _ _ _ => rw [stopped] at running'; cases running'

/-- The same for the message that calls the wrapper. -/
theorem wrapper_message (code : msg.code = WRAPPER)
    (address : msg.codeAddress = some WRAPPER_ADDRESS)
    (current : msg.currentTarget = WRAPPER_ADDRESS) (hv : msg.value = 0) (hdepth : msg.depth = 0)
    (hp : msg.txEnv.precompiles = some) (hg : 20000 ≤ msg.gas) (hg' : msg.gas < 2 ^ 256)
    (hcode : HoldsCode DEPLOYED_ADDRESS CODE state)
    (stored : lookup (storageOf state DEPLOYED_ADDRESS)
      (wordBytes (calldataHead msg.calldata)) = some root) :
    (∃ ended, processMessage (Meter := Nat) TARGET_FORK msg state sub = .ok ended ∧
      ended.val.error = none ∧ ended.val.output = wordBytes root) ∧
    (∀ r, RunReaches TARGET_FORK Nat (.call msg state sub msg.gas) r →
      (r.message = msg ∨ r.message.caller = WRAPPER_ADDRESS) ∧
        (r.output = .empty ∨ r.output = wordBytes root)) ∧
    ∃ r, RunReaches TARGET_FORK Nat (.call msg state sub msg.gas) r ∧ LooksUp r := by
  have noPrecompile : precompileAddress TARGET_FORK msg = none := by
    simp only [precompileAddress, address, hp, Option.bind_some]
    decide +kernel
  have noValue : ¬(msg.shouldTransferValue = true ∧ msg.value ≠ 0) := fun h => h.2 hv
  have start : At WRAPPER msg 0 [] .empty msg.gas state sub .empty
      (startFrame msg state sub msg.gas) :=
    ⟨code, by rw [← code]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨last, he, ho, ran⟩, all, r, reached, looks⟩ :=
    wrapper_run hcode (by rw [current]; decide +kernel) hdepth hp hg hg' stored start
  refine ⟨?_, fun r h => ?_,
    r, .call (.inl ⟨noValue, rfl, rfl⟩) (.body noPrecompile reached), looks⟩
  · obtain ⟨ended, h, e⟩ := ended_of_map (processMessage_map_val (state := state) noValue
      noPrecompile (ran msg.gas (Nat.le_refl _)))
    obtain ⟨e1, e2, -⟩ := rollback_sees (state := state) last
    exact ⟨ended, h, by rw [e, e1, he], by rw [e, e2, ho]⟩
  · cases h with
    | call entered run =>
      rcases entered with ⟨-, rfl, rfl⟩ | ⟨h, -⟩
      · cases run with
        | body _ run => exact current ▸ all r run
      · exact absurd h noValue

end

/-! ## The transaction -/

/-- The first frame of a transaction that sends the 32 bytes of `t` to the wrapper. -/
def wrapperFirst (env : BlockEnvironment TARGET_FORK) (included : Included) (tx : Transaction)
    (t : U256) (state : TransactionState) (sub : Substate) : FirstFrame TARGET_FORK Nat :=
  .ofMeter
    { blockEnv := env
      txEnv :=
        { origin := included.sender, gasPrice := included.gasPrice,
          blobVersionedHashes := fun _ => tx.blobHashes, precompiles := some,
          precompilesOverDelegations := false }
      caller := included.sender
      target := some WRAPPER_ADDRESS
      currentTarget := WRAPPER_ADDRESS
      gas := (allocateGas TARGET_FORK tx included.intrinsicGas).execution
      reservoir := (allocateGas TARGET_FORK tx included.intrinsicGas).reservoir
      value := 0
      calldata := wordBytes t
      codeAddress := some WRAPPER_ADDRESS
      code := WRAPPER
      depth := 0
      shouldTransferValue := true
      isStatic := false
      disablePrecompiles := false }
    (state.recordAccountRead WRAPPER_ADDRESS) sub 0
    (allocateGas TARGET_FORK tx included.intrinsicGas).execution

/-- A transaction that asks for a stored timestamp through the wrapper runs to its end and returns
the root. It meets `UserTransaction`, and one of its frames makes the lookup.

The hypotheses are those of `LookupTransaction`, with 20,000 gas for the wrapper. -/
theorem wrapper_transaction {env : BlockEnvironment TARGET_FORK} {block : BlockState}
    {included : Included} {tx : Transaction} {t root : U256} (hyp : CodeHyp WRAPPER)
    (hcode : SystemDeployed (.ofBlock block))
    (hwrapper : HoldsCode WRAPPER_ADDRESS WRAPPER (.ofBlock block))
    (stored : lookup (storageOf (.ofBlock block) DEPLOYED_ADDRESS) (wordBytes t) = some root)
    (apart : ¬Collides CODE (wordBytes root)) (target : tx.to = some WRAPPER_ADDRESS)
    (data : tx.data = wordBytes t) (value : tx.value = 0) (noAuths : tx.authorizations = [])
    (hsender : included.sender ≠ SYSTEM_ADDRESS)
    (hgas : included.intrinsicGas + 20000 ≤ tx.gas.toNat)
    (least : minimumGas TARGET_FORK included.sender tx ≤ tx.gas.toNat)
    (price : baseFeeOf env ≤ effectiveGasPrice (baseFeeOf env) tx)
    (funds : tx.gas.toNat * effectiveGasPrice (baseFeeOf env) tx +
      calculateTotalBlobGas tx * blobGasPriceOf env ≤
        ((TransactionState.ofBlock block).getAccount included.sender).balance.toNat)
    (room : (TransactionState.ofBlock block).supply < 2 ^ 256) :
    ∃ out, processTransaction env block included tx = .ok out ∧ out.error = none ∧
      out.messageOutput = wordBytes root ∧ UserTransaction env block included tx out ∧
      ¬TransactionAll Nat (fun frame => ¬LooksUp frame) env block included tx out := by
  -- The sender buys the gas, which keeps both contracts.
  obtain ⟨bought, hbought⟩ := buyGas_runs funds
  obtain ⟨hcode1, hst⟩ := keepsAt_buyGas (address := DEPLOYED_ADDRESS) codeHyp hbought hcode
  have hst : storageOf bought DEPLOYED_ADDRESS = storageOf (.ofBlock block) DEPLOYED_ADDRESS :=
    funext fun slot => congrFun hst _
  have hwrapper1 := (keepsAt_buyGas (address := WRAPPER_ADDRESS) hyp hbought hwrapper).1
  have hacc : bought.getCode (bought.getAccount WRAPPER_ADDRESS).codeHash = .ok WRAPPER := by
    rw [hwrapper1.1]; exact hwrapper1.2
  -- What the first frame does.
  let sub := startSubstate TARGET_FORK env.coinbase included.sender WRAPPER_ADDRESS tx
  let first := wrapperFirst env included tx t bought sub
  have gas : first.message.gas = tx.gas.toNat - included.intrinsicGas := rfl
  have limit := tx.gas.isLt
  obtain ⟨⟨ended, hended, he, ho⟩, all, r, reached, looks⟩ :=
    wrapper_message (msg := first.message) (state := first.state) (sub := first.substate)
      (root := root) rfl rfl rfl rfl rfl rfl (by omega) (by omega) hcode1 (by
        show lookup (storageOf bought _) (wordBytes (calldataHead (wordBytes t))) = _
        rw [calldataHead_wordBytes, hst]
        exact stored)
  have first_eq : prepareFirstFrame (Meter := Nat) env.chainId.toNat
      { first.message with code := .empty } bought sub []
      (paidWrites included.sender WRAPPER_ADDRESS tx) = .ok first :=
    prepareFirstFrame_of_value_eq_zero rfl rfl hacc fun _ => hyp.noDelegate
  -- Every run of the transaction starts from that frame.
  have prepared {out target' bought' message output settled}
      (run : TransactionRun Nat env block included tx out target' bought' message output settled) :
      prepareFirstFrame (Meter := Nat) env.chainId.toNat { message with
          reservoir := (allocateGas TARGET_FORK tx included.intrinsicGas).reservoir } bought'
        (startSubstate TARGET_FORK env.coinbase included.sender target' tx) tx.authorizations
        (paidWrites included.sender target' tx) = .ok first := by
    obtain ⟨ht, hb, hm, -⟩ := run
    simp only [messageTarget, target] at ht
    cases ht
    rw [hbought] at hb
    cases hb
    rw [transactionMessage_eq] at hm
    cases hm
    rw [noAuths]
    simp only [target, value, data, Option.isSome_some, ite_true]
    exact first_eq
  have frames {P : Evm TARGET_FORK Nat → Prop} {out} (h : ∀ r, RunReaches TARGET_FORK Nat
      (.call first.message first.state first.substate first.message.gas) r → P r) :
      TransactionAll Nat P env block included tx out := by
    intro _ _ _ _ _ run first' hf r hr
    rw [prepared run] at hf
    cases hf
    exact h r hr
  have user {out} : UserTransaction env block included tx out :=
    { notSystem := frames fun r hr _ => by
        rcases (all r hr).1 with m | m <;> rw [m]
        · exact hsender
        · decide +kernel
      noCollision := ⟨fun _ => ⟨by simp [noAuths], frames fun r hr => by
        rcases (all r hr).2 with o | o <;> rw [o]
        · exact codeHyp.not_collides_empty
        · exact apart⟩, fun h => absurd h (by decide)⟩ }
  -- The message runs to its end.
  obtain ⟨output, hcall, hoe, hoo⟩ : ∃ output, processMessageCall (Meter := Nat)
      env.chainId.toNat { first.message with code := .empty } bought sub []
      (paidWrites included.sender WRAPPER_ADDRESS tx) = .ok output ∧
      output.error = none ∧ output.output = wordBytes root := by
    have h' : processMessage TARGET_FORK first.message first.state first.substate first.meter
        first.held = .ok ended := hended
    have both := processMessageCall_error_output (target := WRAPPER_ADDRESS) rfl first_eq
    rw [h'] at both
    simp only [Except.map, he, ho] at both
    split at both
    · cases both
    · rename_i output hc
      have both := Prod.mk.inj (Except.ok.inj both)
      exact ⟨output, hc, both.1, both.2⟩
  -- The settlement gives back no more than the sender paid, so no balance overflows.
  have hbuy := (supply_buyGas hbought).1
  have hended' := (supplyLe_processMessageCall hcall).1
  have conserve := settlement_conserves least price (output.gasLeft + output.reservoir)
    output.refund
  obtain ⟨settled, used, hsettle⟩ := settleGas_runs (env := env) (state := output.state)
    (sender := included.sender) (tx := tx) (gasLeft := output.gasLeft + output.reservoir)
    (refund := output.refund) (by dsimp only at conserve; omega)
  -- The deletions never fail.
  obtain ⟨final, hfinal⟩ : ∃ final, deleteAccounts TARGET_FORK settled output = .ok final := by
    cases h : deleteAccounts TARGET_FORK settled output with
    | ok final => exact ⟨final, rfl⟩
    | error e => exact absurd h (deleteAccounts_ne_error _ _ _)
  obtain ⟨out, ran, hoe, hoo⟩ : ∃ out, runTransaction Nat env block included tx = .ok out ∧
      out.error = none ∧ out.messageOutput = wordBytes root := by
    refine ⟨_, runTransaction_eq_ok_iff.mpr ⟨WRAPPER_ADDRESS, bought, _, output, settled, used,
      final, ?_, hbought, transactionMessage_eq, ?_, hsettle, hfinal, rfl⟩, hoe, hoo⟩
    · simp only [messageTarget, target]
    · simp only [target, value, data, noAuths, Option.isSome_some, ite_true]
      exact hcall
  obtain ⟨_, _, _, _, _, run⟩ := runTransaction_eq_ok ran
  refine ⟨out, ?_, hoe, hoo, user, fun none => none run first (prepared run) r reached looks⟩
  rw [processTransaction_of_lt_glamsterdam (by decide)]
  exact ran

/-! ## A concrete block -/

/-- A world with the contract, which holds the pair `(T, R)`, the wrapper, and a user who has one
ether. The two hashes are parameters, so that no proof has to compute them. -/
def worldOf (own wrapper : Hash32) : BlockState where
  preState :=
    { accounts := (((∅ : Std.ExtTreeMap Address Account).insert
        DEPLOYED_ADDRESS { nonce := 1, balance := 0, codeHash := own }).insert
        WRAPPER_ADDRESS { nonce := 1, balance := 0, codeHash := wrapper }).insert
        USER { nonce := 0, balance := 1000000000000000000, codeHash := EMPTY_CODE_HASH }
      storage := (∅ : Std.ExtTreeMap Address (Std.ExtTreeMap Bytes32 U256)).insert
        DEPLOYED_ADDRESS (pairStorage T R)
      code := ((∅ : Std.ExtTreeMap Hash32 ByteArray).insert own CODE).insert wrapper WRAPPER }
  accountWrites := ∅
  storageWrites := ∅
  codeWrites := ∅
  storageClears := ∅

def world : BlockState := worldOf (keccak256 CODE) (keccak256 WRAPPER)

theorem wrapper_first : (keccak256 WRAPPER)[0] = 0xc7 := by
  rw [WRAPPER_eq]
  decide +kernel

theorem wrapper_codeHyp : CodeHyp WRAPPER :=
  ⟨ne_of_first wrapper_first empty_first (by decide), by rw [WRAPPER_eq]; decide +kernel⟩

theorem account_worldOf (own wrapper : Hash32) (address : Address) :
    (TransactionState.ofBlock (worldOf own wrapper)).getAccountOptional address =
      if address = USER then
        some { nonce := 0, balance := 1000000000000000000, codeHash := EMPTY_CODE_HASH }
      else if address = WRAPPER_ADDRESS then
        some { nonce := 1, balance := 0, codeHash := wrapper }
      else if address = DEPLOYED_ADDRESS then some { nonce := 1, balance := 0, codeHash := own }
      else none := by
  simp only [worldOf, TransactionState.ofBlock, TransactionState.getAccountOptional,
    EthLib.Execution.State.State.getAccountOptional, Std.ExtTreeMap.getElem?_empty,
    Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq]
  simp only [eq_comm (a := address)]

theorem holds_worldOf {own wrapper : Hash32} (h1 : own ≠ EMPTY_CODE_HASH)
    (h2 : wrapper ≠ EMPTY_CODE_HASH) (n : own ≠ wrapper) :
    let world := TransactionState.ofBlock (worldOf own wrapper)
    ((world.getAccount DEPLOYED_ADDRESS).codeHash = own ∧ world.getCode own = .ok CODE) ∧
      ((world.getAccount WRAPPER_ADDRESS).codeHash = wrapper ∧
        world.getCode wrapper = .ok WRAPPER) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [TransactionState.getAccount, account_worldOf]; rfl
  · simp only [worldOf, TransactionState.ofBlock, TransactionState.getCode,
      EthLib.Execution.State.State.getCode, h1, Std.ExtTreeMap.getElem?_empty,
      Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq, ite_false]
    simp [n.symm]
  · rw [TransactionState.getAccount, account_worldOf]; rfl
  · simp [worldOf, TransactionState.ofBlock, TransactionState.getCode,
      EthLib.Execution.State.State.getCode, h2]

theorem storage_world (slot : U256) :
    storageOf (.ofBlock world) DEPLOYED_ADDRESS slot = setPair T R (fun _ => 0) slot := by
  rw [← slot_pairStorage]
  simp [world, worldOf, storageOf, TransactionState.ofBlock, TransactionState.getStorage,
    EthLib.Execution.State.StorageMap.slot, EthLib.Execution.State.State.getStorage]

theorem supply_world : (TransactionState.ofBlock world).supply = 1000000000000000000 := by
  decide +kernel

/-- The block: its timestamp is `T`, and its parent beacon block root is `R`. -/
def block : BlockEnvironment TARGET_FORK := envOf T (U256.toBeBytes R)

/-- The transaction: 100,000 gas at a price of 1 wei, to the wrapper, with the 32 bytes of `T`. -/
def wrapperTx : Transaction := .legacy
  { nonce := 0, gasPrice := 1, gas := 100000, «to» := some WRAPPER_ADDRESS, value := 0,
    data := wordBytes T, v := 0, r := 0, s := 0 }

/-- What the inclusion checks give for the transaction. -/
def included : Included :=
  { sender := USER, intrinsicGas := intrinsicGas TARGET_FORK USER wrapperTx, gasPrice := 1,
    blobGasUsed := 0 }

/-- **The assumptions about a user transaction can hold when another contract makes the lookup.**

The start of `block` has stored its root. In that block a user calls the wrapper, which asks the
contract for the root. The transaction returns the root of the block and meets `UserTransaction`,
and one of its frames makes a lookup that succeeds. -/
theorem p_nested_lookup :
    ChainRun [block] world ∧ wrapperTx.to = some WRAPPER_ADDRESS ∧
    WRAPPER_ADDRESS ≠ DEPLOYED_ADDRESS ∧
    ∃ out, processTransaction block world included wrapperTx = .ok out ∧ out.error = none ∧
      out.messageOutput = rootBytes (parentRoot block) ∧
      UserTransaction block world included wrapperTx out ∧
      ¬TransactionAll Nat (fun frame => ¬LooksUp frame) block world included wrapperTx out := by
  obtain ⟨hcode, hwrapper⟩ := holds_worldOf codeHyp.hash_ne wrapper_codeHyp.hash_ne
    (ne_of_first code_first wrapper_first (by decide))
  have stored : storageOf (.ofBlock world) DEPLOYED_ADDRESS = setPair T R fun _ => 0 :=
    funext storage_world
  have root : rootWord (parentRoot block) = R := U256.fromBeBytes_toBeBytes R
  obtain ⟨start, chain⟩ := chain_exists [block]
  refine ⟨.other chain hcode fun slot => ?_, rfl, by decide +kernel, ?_⟩
  · rw [(p_end_to_end_storage _ _ chain).2.1 slot, storage_world]
    show _ = setPair T (rootWord (parentRoot block)) _ slot
    rw [root]
    rfl
  · rw [← wordBytes_rootWord, root]
    exact wrapper_transaction (t := T) wrapper_codeHyp hcode hwrapper
      (by rw [stored]; exact lookup_setPair (by decide) _)
      (by
        have := words_apart code_first (by decide) (rootSlot (ringIndex T))
        rwa [setPair_rootSlot] at this)
      rfl rfl rfl rfl user_ne_system (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by rw [supply_world]; decide)

end Eip4788BeaconRootVerify.Proofs.System.NestedLookup
