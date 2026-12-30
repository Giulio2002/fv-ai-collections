import EthLib.Base.Proofs.Address
import Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot
import Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot

/-!
# Stepping rules at every gas, and facts about the pinned code
-/

namespace Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Rules

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State (TransactionState)
open Eip4788BeaconRootVerify.Evm
open Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot
open Eip4788BeaconRootVerify.Spec.Eip4788BeaconRoot

section
variable {fork : Fork} {code : ByteArray} {message : Message fork} {pc : Nat} {stack : List U256}
  {memory : ByteArray} {gas : Nat} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

theorem At.oog {byte : UInt8} {op : Op} {run : Evm fork Nat → Except EvmError (Evm fork Nat)}
    (hlt : pc < code.size) (hbyte : code[pc] = byte) (decoded : Op.ofByte fork byte = some op)
    (hrun : instruction fork op = some run)
    (fails : ∀ evm : Evm fork Nat, evm.stack.val = stack → evm.gas = gas →
      run evm = .error .outOfGas) :
    Spec fork (At code message pc stack memory gas state substate returnData)
      (Faulted .outOfGas state substate) := by
  refine Logic.At.fault rfl fun evm hat => ?_
  obtain ⟨hcode, -, -, hpc, hst, -, hg, -⟩ := hat
  subst hcode hpc
  rw [step_of_instruction hlt (by rw [hbyte]; exact decoded) hrun, fails evm hst hg]
  rfl

theorem chargeGas_short {evm : Evm fork Nat} {n : Nat} (h : evm.gas < n) :
    chargeGas evm n = .error .outOfGas := by
  simp [chargeGas, GasMeter.charge, h, bind, Except.bind]

theorem popWord_cons {evm : Evm fork Nat} {x : U256} {rest : List U256}
    (h : evm.stack.val = x :: rest) :
    ∃ after, popWord evm = .ok (x, after) ∧ after.stack.val = rest ∧ after.gas = evm.gas := by
  rcases evm with ⟨pc, ⟨l, hl⟩, _⟩
  simp only at h
  subst h
  exact ⟨_, rfl, rfl, rfl⟩

theorem readFrame_short {evm : Evm fork Nat} {n : Nat} {f} (h : evm.gas < n) :
    readFrame n f evm = .error .outOfGas := by
  simp [readFrame, chargeGas_short h, bind, Except.bind]

theorem unaryOp_short {evm : Evm fork Nat} {n : Nat} {f x rest} (hst : evm.stack.val = x :: rest)
    (h : evm.gas < n) : unaryOp n f evm = .error .outOfGas := by
  obtain ⟨a, ha, -, hg⟩ := popWord_cons hst
  simp [unaryOp, ha, chargeGas_short (hg ▸ h : a.gas < n), bind, Except.bind]

theorem binaryOp_short {evm : Evm fork Nat} {n : Nat} {f x y rest}
    (hst : evm.stack.val = x :: y :: rest) (h : evm.gas < n) :
    binaryOp n f evm = .error .outOfGas := by
  obtain ⟨a, ha, hs, hg⟩ := popWord_cons hst
  obtain ⟨b, hb, -, hg'⟩ := popWord_cons hs
  simp [binaryOp, ha, hb, chargeGas_short (hg' ▸ hg ▸ h : b.gas < n), bind, Except.bind]

theorem jumpi_short {evm : Evm fork Nat} {x y rest}
    (hst : evm.stack.val = x :: y :: rest) (h : evm.gas < OPCODE_JUMPI) :
    jumpiStep evm = .error .outOfGas := by
  obtain ⟨a, ha, hs, hg⟩ := popWord_cons hst
  obtain ⟨b, hb, -, hg'⟩ := popWord_cons hs
  simp [jumpiStep, ha, hb, chargeGas_short (hg' ▸ hg ▸ h : b.gas < _), bind, Except.bind]

theorem calldataload_short {evm : Evm fork Nat} {x rest}
    (hst : evm.stack.val = x :: rest) (h : evm.gas < OPCODE_CALLDATALOAD) :
    calldataloadStep evm = .error .outOfGas := by
  obtain ⟨a, ha, -, hg⟩ := popWord_cons hst
  simp [calldataloadStep, ha, chargeGas_short (hg ▸ h : a.gas < _), bind, Except.bind]

theorem jumpdest_short {evm : Evm fork Nat} (h : evm.gas < OPCODE_JUMPDEST) :
    jumpdestStep evm = .error .outOfGas := by
  simp [jumpdestStep, chargeGas_short h, bind, Except.bind]

theorem pushN_short {evm : Evm fork Nat} {n : Fin 33}
    (h : evm.gas < if n.val = 0 then OPCODE_PUSH0 else OPCODE_PUSH) :
    pushN n evm = .error .outOfGas := by
  simp only [pushN, chargeGas_short h, bind, Except.bind]

theorem dupN_short {evm : Evm fork Nat} {n : Fin 16} (h : evm.gas < OPCODE_DUP) :
    dupN n evm = .error .outOfGas := by
  simp [dupN, chargeGas_short h, bind, Except.bind]

theorem swapN_short {evm : Evm fork Nat} {n : Fin 16} (h : evm.gas < OPCODE_SWAP) :
    swapN n evm = .error .outOfGas := by
  simp [swapN, chargeGas_short h, bind, Except.bind]

end


section
variable {fork : Fork} {code : ByteArray} {message : Message fork} {pc : Nat} {stack : List U256}
  {memory : ByteArray} {gas : Nat} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- The price of an SLOAD of `slot` by the account `own`: 2100 when cold, 100 when warm. -/
def loadPrice (own : Address) (substate : Substate) (slot : U256) : Nat :=
  if AccessKind.of (U256.toBeBytes slot) (substate.accessedStorageKeys.getD own ∅) = .cold then 2100 else 100

/-- SLOAD at every gas: it goes on when it can pay, and halts out of gas, by name, otherwise. -/
theorem sload_all (hfork : .berlin ≤ fork) {key : U256} {rest : List U256}
    {Q : Evm fork Nat → Prop} (hlt : pc < code.size) (hbyte : code[pc] = 0x54)
    (bad : gas < loadPrice message.currentTarget substate key →
      ∀ evm, Faulted .outOfGas state substate evm → Q evm)
    (next : loadPrice message.currentTarget substate key ≤ gas →
      Spec fork (At code message (pc + 1)
        (state.getStorage message.currentTarget (U256.toBeBytes key) :: rest) memory
        (gas - loadPrice message.currentTarget substate key)
        (state.recordStorageRead message.currentTarget (U256.toBeBytes key))
        { substate with accessedStorageKeys := (substate.accessedStorageKeys.insert message.currentTarget ((substate.accessedStorageKeys.getD message.currentTarget ∅).insert (U256.toBeBytes key))) }
        returnData) Q) :
    Spec fork (At code message pc (key :: rest) memory gas state substate returnData) Q := by
  rcases Nat.lt_or_ge gas (loadPrice message.currentTarget substate key) with short | enough
  · refine Spec.consequence ?_ (fun _ h => h) (bad short)
    rw [loadPrice] at short
    refine Logic.At.fault rfl fun evm hat => ?_
    obtain ⟨hcode, -, hm, hpc, hst, -, hg, -, -, -, -, hss, -⟩ := hat
    subst hcode hpc hm hss
    rw [step_of_instruction hlt (by rw [hbyte]; exact ofByte_of_decode (op := .sload) rfl (Fork.frontier_le _)) instruction_sload, sloadStep_cons hst]
    simp only [accessStorageKey, hfork, ↓reduceIte, sloadCost_of_berlin hfork]
    rw [show GasMeter.charge evm.gas _ = Except.error EvmError.outOfGas from
      ite_eq_left (by rw [hg]; exact short)]
    rfl
  · have next := next enough
    rw [loadPrice] at enough next
    exact Spec.seq (sload hfork hlt hbyte rfl enough) next

end

/-- The code as one literal, so that the stepping tactics can evaluate bytes and PUSH data. -/
theorem CODE_NAT_eq : CODE_NAT = 0x3373fffffffffffffffffffffffffffffffffffffffe14604d57602036146024575f5ffd5b5f35801560495762001fff810690815414603c575f5ffd5b62001fff01545f5260205ff35b5f5ffd5b62001fff42064281555f359062001fff015500 := by
  decide +kernel

syntax "code_fact" : tactic
macro_rules
  | `(tactic| code_fact) =>
    `(tactic| evm_code [getElem_CODE, pushData_CODE, validJumpDestinations_CODE, size_CODE, CODE_SIZE, CODE_NAT_eq])
macro "code_step" : tactic =>
  `(tactic| evm_step [getElem_CODE, pushData_CODE, validJumpDestinations_CODE, size_CODE, CODE_SIZE, CODE_NAT_eq])

/-- Closes `Spec _ (At CODE ..) (Faulted .outOfGas ..)` when the gas is below the price. -/
macro "code_oog" : tactic => `(tactic| (
  refine' At.oog ?lt ?op ?dec ?run ?fails
  case lt => code_fact
  case op => code_fact
  case dec => refine ofByte_of_decode rfl ?_; evm_fork
  case run => first
    | exact instruction_of_stackOnlyStep rfl
    | exact instruction_push _
    | exact instruction_dup _
    | exact instruction_jumpi
    | exact instruction_jumpdest
    | exact instruction_calldataload
    | exact instruction_caller
    | rfl
  case fails =>
    intro evm hst hg
    first
      | (refine readFrame_short ?_; rw [hg]; evm_prices; omega)
      | (refine unaryOp_short hst ?_; rw [hg]; evm_prices; omega)
      | (refine binaryOp_short hst ?_; rw [hg]; evm_prices; omega)
      | (refine jumpi_short hst ?_; rw [hg]; simp only [OPCODE_JUMPI, HIGH]; omega)
      | (refine calldataload_short hst ?_; rw [hg]; simp only [OPCODE_CALLDATALOAD, VERY_LOW]; omega)
      | (refine jumpdest_short ?_; rw [hg]; simp only [OPCODE_JUMPDEST]; omega)
      | (refine pushN_short ?_; rw [hg]; simp [OPCODE_PUSH, OPCODE_PUSH0, VERY_LOW, BASE]; omega)
      | (refine dupN_short ?_; rw [hg]; simp only [OPCODE_DUP, VERY_LOW]; omega)
      | (refine swapN_short ?_; rw [hg]; simp only [OPCODE_SWAP, VERY_LOW]; omega)))

/-- Only slots 0 to 16381 of the account `own` joined the accessed keys. -/
def KeysIn (own : Address) (sub ss : Substate) : Prop :=
  ∀ address key, Accessed ss address key → ¬Accessed sub address key →
    address = own ∧ ∃ slot : U256, slot.toNat ≤ LAST_SLOT ∧ key = slot.toBeBytes

/-- The accessed keys after an access of one slot of `own`. -/
abbrev touchKeys (own : Address) (ss : Substate) (slot : U256) :=
  ss.accessedStorageKeys.insert own
    ((ss.accessedStorageKeys.getD own ∅).insert slot.toBeBytes)

/-- The substate after an access of one slot of `own`. -/
abbrev touch (own : Address) (ss : Substate) (slot : U256) : Substate :=
  { ss with accessedStorageKeys := touchKeys own ss slot }

/-- After an access of `slot`, the accessed keys are the old ones and `slot`. -/
theorem accessed_touch {own : Address} {ss : Substate} {slot : U256} {address : Address}
    {key : EthLib.Base.Bytes32} :
    Accessed (touch own ss slot) address key ↔
      (address = own ∧ key = slot.toBeBytes) ∨ Accessed ss address key := by
  unfold Accessed
  by_cases ha : address = own
  · subst ha
    rw [Std.ExtTreeMap.getD_insert_self, Std.ExtTreeSet.mem_insert]
    constructor
    · rintro (e | h)
      · exact .inl ⟨rfl, (Std.LawfulEqOrd.eq_of_compare e).symm⟩
      · exact .inr h
    · rintro (⟨-, e⟩ | h)
      · exact .inl (by rw [e]; exact Std.ReflCmp.compare_self)
      · exact .inr h
  · rw [Std.ExtTreeMap.getD_insert, ite_eq_right (by simpa using fun e => ha e.symm)]
    simp [ha]

theorem KeysIn.refl (own : Address) (sub : Substate) : KeysIn own sub sub :=
  fun _ _ h n => absurd h n

theorem KeysIn.touch {own : Address} {sub ss : Substate} (h : KeysIn own sub ss) {slot : U256}
    (hs : slot.toNat ≤ LAST_SLOT) : KeysIn own sub (touch own ss slot) := by
  intro address key hin hnot
  rcases accessed_touch.mp hin with ⟨ha, hk⟩ | hin
  · exact ⟨ha, slot, hs, hk⟩
  · exact h _ _ hin hnot

/-- `KeysIn` sees only the accessed keys. -/
theorem KeysIn.congr {own : Address} {sub ss ss' : Substate} (h : KeysIn own sub ss)
    (he : ss'.accessedStorageKeys = ss.accessedStorageKeys) : KeysIn own sub ss' :=
  fun address key hin hnot => h address key (by unfold Accessed at *; rwa [he] at hin) hnot

/-- An access is warm exactly when its key was accessed before. -/
theorem accessKind_eq (own : Address) (sub : Substate) (slot : U256) [Decidable (Accessed sub own slot.toBeBytes)] :
    AccessKind.of slot.toBeBytes (sub.accessedStorageKeys.getD own ∅) =
      if Accessed sub own slot.toBeBytes then .warm else .cold := by
  unfold AccessKind.of Accessed
  split <;> simp_all

/-- An access of another slot leaves an access as warm or as cold as it was. -/
theorem accessKind_touch {own : Address} {sub : Substate} {slot other : U256} (h : slot ≠ other) :
    AccessKind.of slot.toBeBytes ((touch own sub other).accessedStorageKeys.getD own ∅) =
      AccessKind.of slot.toBeBytes (sub.accessedStorageKeys.getD own ∅) := by
  classical
  rw [accessKind_eq, accessKind_eq]
  have : Accessed (touch own sub other) own slot.toBeBytes ↔ Accessed sub own slot.toBeBytes := by
    rw [accessed_touch]
    exact ⟨fun e => e.resolve_left fun ⟨_, e⟩ => h (U256.toBeBytes_inj e), .inr⟩
  simp only [this]

theorem loadPrice_touch {own : Address} {sub : Substate} {slot other : U256} (h : slot ≠ other) :
    loadPrice own (touch own sub other) slot = loadPrice own sub slot := by
  simp only [loadPrice, accessKind_touch h]

theorem loadPrice_of_not_accessed {own : Address} {sub : Substate} {slot : U256}
    (h : ¬Accessed sub own slot.toBeBytes) : loadPrice own sub slot = 2100 := by
  classical
  simp [loadPrice, accessKind_eq, h]

theorem loadPrice_of_accessed {own : Address} {sub : Substate} {slot : U256}
    (h : Accessed sub own slot.toBeBytes) : loadPrice own sub slot = 100 := by
  classical
  simp [loadPrice, accessKind_eq, h]

theorem loadPrice_le (own : Address) (sub : Substate) (slot : U256) :
    loadPrice own sub slot ≤ 2100 := by
  unfold loadPrice; split <;> omega

theorem loadPrice_ge (own : Address) (sub : Substate) (slot : U256) :
    100 ≤ loadPrice own sub slot := by
  unfold loadPrice; split <;> omega

/-- One step at every gas, by a frame that paid `paid` before and pays `price` for the step.

When the gas is short, the frame halts out of gas, and `bad` says that this ending is allowed below
`bound`. When it is enough, the proof goes on. So a proof by `tick` covers every gas. -/
theorem step_or_halt {msg : Message TARGET_FORK} {pc paid price gas bound : Nat}
    {stack : List U256} {memory : ByteArray} {st : TransactionState} {ss : Substate}
    {Q : Evm TARGET_FORK Nat → Prop}
    (bad : gas < bound → ∀ evm, Faulted .outOfGas st ss evm → Q evm)
    (within : gas < paid + price → gas < bound)
    (short : gas < paid + price →
      Spec TARGET_FORK (At CODE msg pc stack memory (gas - paid) st ss .empty)
        (Faulted .outOfGas st ss))
    (go : paid + price ≤ gas →
      Spec TARGET_FORK (At CODE msg pc stack memory (gas - paid) st ss .empty) Q) :
    Spec TARGET_FORK (At CODE msg pc stack memory (gas - paid) st ss .empty) Q := by
  rcases Nat.lt_or_ge gas (paid + price) with h | h
  · exact Spec.consequence (short h) (fun _ h => h) (bad (within h))
  · exact go h

/-- `tick bad n` runs one opcode of price `n` at every gas, by `step_or_halt`. -/
macro "tick" bad:term:max n:num : tactic => `(tactic| (
  refine step_or_halt (price := $n) $bad (fun h => by omega) (fun h => by code_oog) (fun h => ?_)
  code_step))

/-! ## Facts about the code and the caller check -/

theorem system_word : BitVec.ofNat 256 0xfffffffffffffffffffffffffffffffffffffffe = SYSTEM_ADDRESS.toU256 := by
  decide +kernel

theorem equal_system_self :
    equal (BitVec.ofNat 256 0xfffffffffffffffffffffffffffffffffffffffe) SYSTEM_ADDRESS.toU256 = 1 :=
  ite_eq_left system_word

/-- The caller check compares all 160 bits: no other address passes. -/
theorem equal_system_of_ne {a : Address} (h : a ≠ SYSTEM_ADDRESS) :
    equal (BitVec.ofNat 256 0xfffffffffffffffffffffffffffffffffffffffe) a.toU256 = 0 :=
  ite_eq_right fun e => h (EthLib.Base.Address.toU256_injective (system_word.symm.trans e)).symm

/-- What EthLib's invariants ask of the code: its hash is not the empty one, and it delegates to
nobody. The kernel computes the hash. -/
theorem codeHyp : CodeHyp CODE where
  hash_ne h := by
    have := congrArg (fun v : Vector UInt8 32 => v[0]) h
    revert this
    rw [CODE_eq, CODE_NAT_eq]
    decide +kernel
  noDelegate := by
    simp [delegatedAddress, isValidDelegation, size_CODE, CODE_SIZE, DELEGATION_SIZE]

end Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Rules
