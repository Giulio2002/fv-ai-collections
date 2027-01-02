import AaveV3EthereumVerify.Spec.Layout

/-!
# Specification for `aave_pool_eth` (`AaveV3EthereumVerify.Spec.AavePoolEth`)

Role: Aave v3 Pool Proxy on Ethereum Mainnet
Address: `0x87870Bca3F3fD6335C3F4ce8392D69350B4fA4E2`

This module covers F-1, F-2, F-3, I-1 and I-2 of `docs/SPEC.md`, for the code of the proxy by
itself. The account that the code runs on is free: the Pool, or any contract that delegates to it.

Each call of the proxy falls in exactly one of these cases, and each case has an obligation.
* The admin calls a function of the proxy, well formed: `adminScript`.
* Anyone else calls anything else than `initialize`, or a well-formed function of the proxy:
  `delegationScript`.
* The admin calls anything else: a revert with a fixed reason.
* Anyone calls `initialize` while there is an implementation: a revert.
* Anyone calls a function of the proxy with bad arguments, or with ether where it takes none: a
  revert.

STRICT CLEAN-ROOM RULE:
- Modules under `Spec/` hold ONLY human-intent specifications, target predicates, state models,
  and security invariants (authored blind to bytecode!).
- They MUST NEVER import anything under `Proofs/`.
- Once locked in `harness_manifest.json`, the Prover MUST NOT modify files under `Spec/`.
-/

namespace AaveV3EthereumVerify.Spec.AavePoolEth

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Code.AavePoolEth

/-! ## The calls of the proxy -/

/-- The functions that the proxy keeps for its admin (F-1). -/
inductive AdminCall where
  | admin
  | implementation
  | upgradeTo (implementation : Address)
  | upgradeToAndCall (implementation : Address) (data : ByteArray)

/-- The selectors of those functions. -/
def ADMIN_SELECTORS : List Nat := [0xf851a440, 0x5c60da1b, 0x3659cfe6, 0x4f1ef286]

/-- The selector of `initialize(address,bytes)`. -/
def INITIALIZE_SELECTOR : Nat := 0xd1f57894

/-- The calldata is a well-formed call of the function, with these arguments. -/
def AdminCall.Decodes (data : ByteArray) : AdminCall → Prop
  | .admin => Args data 0xf851a440 []
  | .implementation => Args data 0x5c60da1b []
  | .upgradeTo code => Args data 0x3659cfe6 [code.toU256]
  | .upgradeToAndCall code inner => ∃ offset,
      Args data 0x4f1ef286 [code.toU256, offset] ∧ BytesAt data 4 offset inner

/-- Only `upgradeToAndCall` takes ether. -/
def AdminCall.Payable : AdminCall → Prop
  | .upgradeToAndCall _ _ => True
  | _ => False

/-- `message` calls that function of the proxy, well formed and with no ether that it refuses. -/
def Requests (message : Msg) (call : AdminCall) : Prop :=
  call.Decodes message.calldata ∧ (message.value = 0 ∨ call.Payable)

/-- `message` has the selector of a function of the proxy, and is not a well-formed call of it. -/
def Malformed (message : Msg) : Prop :=
  (∃ selector ∈ ADMIN_SELECTORS, HasSelector message.calldata selector) ∧
    ¬∃ call, Requests message call

/-- `message` calls `initialize` of the proxy, with any arguments. -/
def CallsInitialize (message : Msg) : Prop := HasSelector message.calldata INITIALIZE_SELECTOR

/-- `message` calls no function of the proxy: its selector is another one, or it has none. -/
def CallsNoProxyFunction (message : Msg) : Prop :=
  ¬CallsInitialize message ∧
    ∀ selector ∈ ADMIN_SELECTORS, ¬HasSelector message.calldata selector

/-- The proxy has an implementation: the address in the implementation slot is not zero. -/
def HasImplementation (w : World) : Prop := field (w.storage IMPLEMENTATION_SLOT) 0 20 ≠ 0

/-! ## Reference scripts -/

/-- The world after an upgrade to `implementation`.

The address fills the 20 low bytes of its slot. The 12 high bytes become zero, or stay as they were:
the documents do not say which, and `whole` tells the two apart. In a real state they are zero before,
and then both are the same. -/
def upgrade (w : World) (implementation : Address) (whole : Bool) : World :=
  if whole then w.store IMPLEMENTATION_SLOT implementation.toU256
  else w.storeField IMPLEMENTATION_SLOT 0 20 implementation.toU256

/-- F-1: `script` if `account` has code, and a revert if it has none.

The documents do not say how the proxy tells: by the size of the code, or by its hash. On every real state
both tell the same. On a state of EthLib where they differ, the proxy may do either. -/
def ifCode (w : World) (account : Address) (script : Script) : Script :=
  if HasCode w.base account ↔ HasCodeHash w.base account then
    if HasCode w.base account then script else .revert none
  else .either script (.revert none)

/-- F-1: what the proxy does for its admin. -/
def adminScript (call : AdminCall) (message : Msg) (w : World) : Script :=
  let pool := message.currentTarget
  match call with
  | .admin => .finish w #[] (encodeArgs [.word PROXY_ADMIN.toU256])
  | .implementation => .finish w #[] (encodeArgs [.word w.implementation.toU256])
  | .upgradeTo implementation =>
    let stored whole := Script.finish (upgrade w implementation whole)
      #[upgraded pool implementation] .empty
    ifCode w implementation (.either (stored true) (stored false))
  | .upgradeToAndCall implementation data =>
    -- The slot already holds the new implementation when its code runs.
    let stored whole := Script.call .delegatecall implementation data .ignored
      (upgrade w implementation whole) fun r =>
        if r.ok then .finish r.world (#[upgraded pool implementation] ++ r.logs) .empty
        else .revert (some .empty)
    ifCode w implementation (.either (stored true) (stored false))

/-- F-2: the proxy hands the whole call to its implementation, and passes on the outcome.

DELEGATECALL keeps the sender, the value and the storage, as `OutCall.Sends` says. -/
def delegationScript (message : Msg) (w : World) : Script :=
  .call .delegatecall w.implementation message.calldata .ignored w fun r =>
    if r.ok then .finish r.world r.logs r.output else .revert (some r.output)

/-! ## F-1: admin functions -/

/-- F-1, safety: for the admin, each function does exactly what the script says. -/
def f1_admin_functions : Prop :=
  Obeys CODE (fun call message _ => message.caller = PROXY_ADMIN ∧ Requests message call)
    adminScript

/-- F-1, liveness: with enough gas each function runs to its end. An upgrade needs a call that may
write, and the two getters also answer in a static call. -/
def f1_admin_functions_complete : Prop :=
  Finishes CODE
    (fun call message _ => message.caller = PROXY_ADMIN ∧ Requests message call ∧
      (message.isStatic = false ∨ call = .admin ∨ call = .implementation))
    adminScript

/-- F-1 and F-2: a call of a function of the proxy with bad arguments, or with ether where it takes
none, never succeeds, whoever sends it. It is not delegated either. -/
def f1_malformed_rejected : Prop := Rejects CODE fun message _ => Malformed message

/-- The same calls revert when they have enough gas. -/
def f1_malformed_reverts : Prop := RevertsWithGas CODE fun message _ => Malformed message

/-! ## F-2: delegation -/

/-- The calls that the proxy must hand to its implementation. -/
def IsDelegated (message : Msg) : Prop :=
  message.caller ≠ PROXY_ADMIN ∧
    (CallsNoProxyFunction message ∨ ∃ call, Requests message call)

/-- F-2, safety: a call from anyone but the admin is one DELEGATECALL to the implementation, with the
same calldata, and ends with exactly its return data or its revert data. -/
def f2_delegation : Prop :=
  Obeys (α := Unit) CODE (fun _ message _ => IsDelegated message) fun _ => delegationScript

/-- F-2, liveness: with enough gas the proxy itself never makes such a call fail. -/
def f2_delegation_complete : Prop :=
  Finishes (α := Unit) CODE (fun _ message _ => IsDelegated message) fun _ => delegationScript

/-- F-2, safety: the admin cannot use the Pool through the proxy. -/
def f2_admin_cannot_fall_back : Prop :=
  Obeys (α := Unit) CODE
    (fun _ message _ => message.caller = PROXY_ADMIN ∧ CallsNoProxyFunction message)
    fun _ _ _ => .revert (some ADMIN_CANNOT_FALL_BACK)

/-- F-2, liveness: with enough gas the admin gets that reason. -/
def f2_admin_cannot_fall_back_complete : Prop :=
  Finishes (α := Unit) CODE
    (fun _ message _ => message.caller = PROXY_ADMIN ∧ CallsNoProxyFunction message)
    fun _ _ _ => .revert (some ADMIN_CANNOT_FALL_BACK)

/-! ## F-3: `initialize(address,bytes)` -/

/-- F-3: while there is an implementation, `initialize` of the proxy never succeeds, for any sender,
any arguments and any ether. -/
def f3_initialize_rejected : Prop :=
  Rejects CODE fun message w => CallsInitialize message ∧ HasImplementation w

/-- F-3: with enough gas it reverts. -/
def f3_initialize_reverts : Prop :=
  RevertsWithGas CODE fun message w => CallsInitialize message ∧ HasImplementation w

/-! ## I-1: upgrade authority -/

/-- The one write that the proxy may do: in F-1, for its admin, it stores the address that the call
names, which has code, in the implementation slot. As in `ifCode`, the proxy may see the code by its size
or by its hash. -/
def AuthorisedUpgrade (message : Msg) (w w' : World) : Prop :=
  message.caller = PROXY_ADMIN ∧ ∃ implementation,
    (HasCode w.base implementation ∨ HasCodeHash w.base implementation) ∧
    (Requests message (.upgradeTo implementation) ∨
      ∃ data, Requests message (.upgradeToAndCall implementation data)) ∧
    ∃ whole, w' = upgrade w implementation whole

/-- I-1: no step of the code of the proxy changes anything but by an authorised upgrade.

This holds for every step of every run: at any gas, for any sender and any calldata, and also in a
run that later fails. It asks only that there is an implementation, which F-3 needs too. -/
def i1_upgrade_authority : Prop :=
  ∀ (message : Msg) (state : TransactionState) (substate : Substate) (calls : List OutCall)
    (evm after : Frame),
    CallOf CODE message → Visits message state substate calls evm →
    HasImplementation (.of evm.state message.currentTarget) →
    evm.running = true → step F evm = .ok (.next after) →
    let w := World.of evm.state message.currentTarget
    after.state.ReadsAs evm.state ∨
      ∃ w', AuthorisedUpgrade message w w' ∧ w'.Is message.currentTarget after.state

/-! ## I-2: admin separation -/

/-- I-2, first half: when the admin calls, the proxy runs no other code, except the new implementation
on the data that `upgradeToAndCall` names. So it never reaches the Pool through the fallback.

This holds at every moment of every run, and so also for a run that later fails. -/
def i2_admin_never_delegates : Prop :=
  ∀ (message : Msg) (state entry : TransactionState) (substate entrySubstate : Substate)
    (calls : List OutCall) (evm : Frame),
    CallOf CODE message → message.caller = PROXY_ADMIN →
    Entered F message state substate entry entrySubstate →
    HasImplementation (.of entry message.currentTarget) →
    Visits message state substate calls evm →
    calls = [] ∨ ∃ c implementation data, calls = [c] ∧
      Requests message (.upgradeToAndCall implementation data) ∧
      c.Sends message .delegatecall implementation data

/-- I-2, second half: when anyone else calls, the proxy does nothing but delegate.

At every moment of every run it has sent at most one call: the same calldata, to the implementation,
with the state as it was. -/
def i2_others_only_delegate : Prop :=
  ∀ (message : Msg) (state entry : TransactionState) (substate entrySubstate : Substate)
    (calls : List OutCall) (evm : Frame),
    CallOf CODE message → message.caller ≠ PROXY_ADMIN →
    Entered F message state substate entry entrySubstate →
    HasImplementation (.of entry message.currentTarget) →
    Visits message state substate calls evm →
    let w := World.of entry message.currentTarget
    calls = [] ∨ ∃ c, calls = [c] ∧
      c.Sends message .delegatecall w.implementation message.calldata ∧
      w.Is message.currentTarget c.caller.state

/-- I-2, second half: a call by anyone else succeeds only if the implementation ran and succeeded, and
then all of its effect and its answer are those of the implementation. So no function of F-1 ran. -/
def i2_others_never_administer : Prop :=
  ∀ (message : Msg) (state entry : TransactionState) (substate : Substate) (calls : List OutCall)
    (ended : Frame),
    CallOf CODE message → message.caller ≠ PROXY_ADMIN →
    HasImplementation (.of entry message.currentTarget) →
    Runs message state substate entry calls ended → ended.error = none →
    ∃ c, calls = [c] ∧ c.ended.error = none ∧ ended.output = c.ended.output ∧
      ended.state.ReadsAs c.ended.state

end AaveV3EthereumVerify.Spec.AavePoolEth
