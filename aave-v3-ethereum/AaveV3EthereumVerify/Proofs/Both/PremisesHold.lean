import AaveV3EthereumVerify.Proofs.Both.InertCode
import AaveV3EthereumVerify.Proofs.Both.Codes
import AaveV3EthereumVerify.Proofs.Both.HeavyLibraries
import AaveV3EthereumVerify.Proofs.Both.Witnesses

/-!
# The premises hold in a real transaction (`AaveV3EthereumVerify.Proofs.Both.PremisesHold`)

A statement says nothing if no run can meet its premises. `NonVacuousWitnesses` shows that `CallOf`, `Ready` and `Live` can hold.
`premises_hold_together` shows the same of
* `AsSent` and `LibrariesKeepFlag`, which the three statements about `G` in `Spec/System.lean` ask for, and
* `WellFormed`, `Affordable`, `Modest` and `ModestInAll`, which the statements about calls ask for.

They all hold in one transaction to the two contracts, as they are deployed. Small contracts stand in for the token and for the
supply library. The premise `NoCollision` of `code_never_changes` and `pool_code` is not among them.

The kernel replays what the implementation does in this transaction, as it does for `NonVacuousWitnesses`. That tells how much
gas its two callees use and what they reply. `LibrariesKeepFlag` follows from the bytes of the two small contracts, by
`Both/InertCode.lean`.
-/

namespace AaveV3EthereumVerify.Proofs.Both

open EthLib.Base (Fork U256 Address Bytes32 Hash32)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.State.TransactionState
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.System
open AaveV3EthereumVerify.Proofs.Sym

/-! ## A message has one run, so one list of calls -/

section
variable {evm caller after child a b b' : Frame} {message : Msg} {resume : Frame → Except EvmError Frame}
  {bound : Nat} {calls calls' : List OutCall}

theorem step_running (h : Step Spec.F a b) : a.running = true := by cases h <;> assumption

theorem step_unique (h : Step Spec.F a b) (h' : Step Spec.F a b') : b' = b := by
  cases h with
  | next _ h1 => cases h' with
    | next _ h2 => rw [h1] at h2; cases h2; rfl
    | halt _ h2 _ => rw [h1] at h2; cases h2
  | halt _ h1 _ => cases h' with
    | next _ h2 => rw [h1] at h2; cases h2
    | halt _ h2 _ => rw [h1] at h2; cases h2; rfl

theorem step_sends_none (h : Step Spec.F a b) (sent : step Spec.F a = .ok (.child caller message resume)) : False := by
  cases h with
  | next _ h1 => rw [h1] at sent; cases sent
  | halt _ h1 _ => rw [h1] at sent; cases sent

theorem path_unique {runChild : MessageRunner Spec.F Nat bound} (h : Path runChild a calls b) :
    ∀ {b' : Frame} {calls' : List OutCall}, Path runChild a calls' b' → b.running = false → b'.running = false →
      calls' = calls := by
  have no : ∀ {f : Frame} {P : Prop}, f.running = true → f.running = false → P := fun h h' => by
    rw [h] at h'; cases h'
  induction h with
  | here evm =>
    intro b' calls' h' stopped _
    cases h' with
    | here => rfl
    | own first _ => exact no (step_running first) stopped
    | call running => exact no running stopped
    | callHalt running => exact no running stopped
  | own first _ ih =>
    intro b' calls' h' stopped stopped'
    cases h' with
    | here => exact no (step_running first) stopped'
    | own first' tail => cases step_unique first first'; exact ih tail stopped stopped'
    | call _ sent => exact (step_sends_none first sent).elim
    | callHalt _ sent => exact (step_sends_none first sent).elim
  | call running sent lt ran resumed _ ih =>
    intro b' calls' h' stopped stopped'
    cases h' with
    | here => exact no running stopped'
    | own first _ => exact (step_sends_none first sent).elim
    | call _ sent' lt' ran' resumed' tail =>
      rw [sent] at sent'; cases sent'
      rw [ran] at ran'; cases ran'
      rw [resumed] at resumed'; cases resumed'
      rw [ih tail stopped stopped']
    | callHalt _ sent' lt' ran' failed _ =>
      rw [sent] at sent'; cases sent'
      rw [ran] at ran'; cases ran'
      rw [resumed] at failed; cases failed
  | callHalt running sent lt ran failed _ =>
    intro b' calls' h' stopped stopped'
    cases h' with
    | here => exact no running stopped'
    | own first _ => exact (step_sends_none first sent).elim
    | call _ sent' lt' ran' resumed' _ =>
      rw [sent] at sent'; cases sent'
      rw [ran] at ran'; cases ran'
      rw [failed] at resumed'; cases resumed'
    | callHalt _ sent' lt' ran' _ _ =>
      rw [sent] at sent'; cases sent'
      rw [ran] at ran'; cases ran'
      rfl

theorem runs_unique {M : Msg} {state entry entry' : TransactionState} {substate : Substate} {ended ended' : Frame}
    (h : Runs M state substate entry calls ended) (h' : Runs M state substate entry' calls' ended') :
    entry' = entry ∧ calls' = calls := by
  obtain ⟨_, _, entered, path, halted, -⟩ := h
  obtain ⟨_, _, entered', path', halted', -⟩ := h'
  obtain ⟨rfl, rfl⟩ := entered.unique entered'
  exact ⟨rfl, path_unique path path' halted halted'⟩

/-! ## The frame that sends a call -/

theorem burns_of_runner {lt : message.gas < bound}
    {child : { child : Frame // GasMeter.gasHeld child.gas ≤ message.gas }}
    (ran : processRunner Spec.F bound caller message lt = .ok child) :
    ∃ log, RunBurns Spec.F Nat (.child caller message) child.1 log := by
  unfold processRunner at ran
  unfold BurnStart.child
  split at ran <;> rename_i target <;> simp only [target]
  · exact (processMessage_runBurns message.gas).1 message _ _ _ _ rfl child ran
  · exact (processMessage_runBurns message.gas).2 message _ _ _ _ rfl child ran

theorem sender_of_path (h : Path (processRunner Spec.F bound) a calls b) : ∀ c ∈ calls, ∃ evm resume,
    RunReaches Spec.F Nat (.frame a) evm ∧ evm.message = a.message ∧ evm.running = true ∧
      step Spec.F evm = .ok (.child c.caller c.message resume) := by
  induction h with
  | here => intro c hc; cases hc
  | own first _ ih =>
    intro c hc
    obtain ⟨evm, resume, reach, same, running, sent⟩ := ih c hc
    cases first with
    | next run stepped =>
      exact ⟨evm, resume, .next run stepped reach, same.trans (message_next stepped), running, sent⟩
    | halt _ _ _ =>
      cases reach with
      | here => cases running
      | next h => cases h
      | childRun h => cases h
      | childTail h => cases h
  | call run sent lt ran resumed _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨_, _, .here _, rfl, run, sent⟩
    · obtain ⟨evm, resume, reach, same, running, sent'⟩ := ih c hc
      obtain ⟨log, burns⟩ := burns_of_runner ran
      exact ⟨evm, resume, .childTail run sent burns resumed reach, same.trans (message_resumed sent resumed), running,
        sent'⟩
  | callHalt run sent lt ran _ _ =>
    intro c hc
    rw [List.mem_singleton.mp hc]
    exact ⟨_, _, .here _, rfl, run, sent⟩

/-- The run of a message reaches the frame that sends each of its calls. -/
theorem sender_of_runs {M : Msg} {state entry : TransactionState} {substate : Substate} {ended : Frame}
    (noPrecompile : precompileAddress Spec.F M = none) (h : Runs M state substate entry calls ended) :
    ∀ c ∈ calls, ∃ evm resume,
      RunReaches Spec.F Nat (.call M state substate (GasMeter.start M.gas M.reservoir)) evm ∧ evm.message = M ∧
        evm.running = true ∧ step Spec.F evm = .ok (.child c.caller c.message resume) := by
  obtain ⟨_, _, entered, path, -, -⟩ := h
  intro c hc
  obtain ⟨evm, resume, reach, same, running, sent⟩ := sender_of_path path c hc
  exact ⟨evm, resume, .call entered (.body noPrecompile reach), same, running, sent⟩

end

/-! ## Scripts -/

/-- A run that gets to the end of a script sends the call that the script starts with. -/
theorem call_of_follows {M : Msg} {state : TransactionState} {substate : Substate} {ended : Frame} {calls : List OutCall}
    {kind : CallKind} {dest : Address} {input : ByteArray} {w : World} {next : Reply → Script}
    (h : Follows M state substate ended (.call kind dest input .required w next) calls)
    (why : ended.error = none ∨ ended.error = some .revert) (shallow : M.depth < STACK_DEPTH_LIMIT)
    (coded : HasCode w.base dest) : ∃ c rest, calls = c :: rest ∧ c.Sends M kind dest input ∧
      w.Is M.currentTarget c.caller.state ∧ Follows M state substate ended (next (c.reply M.currentTarget)) rest := by
  cases h with
  | call sent now _ tail => exact ⟨_, _, rfl, sent, now, tail⟩
  | refused deep _ => exact absurd shallow (Nat.not_lt.mpr deep)
  | noCode _ empty _ => exact absurd coded empty
  | noCodeReply _ empty _ _ _ => exact absurd coded empty
  | early stopped => exact absurd stopped (Pool.no_early why)

/-- After the call of its library, `supplyWithPermit` sends nothing more. -/
theorem none_after_library {M : Msg} {state : TransactionState} {substate : Substate} {ended : Frame}
    {calls : List OutCall} {logs : Array EthLib.Execution.Blocks.Log} {r : Reply}
    (h : Follows M state substate ended (if r.ok then closing logs r else .revert (some r.output)) calls) :
    calls = [] := by
  split at h
  · unfold closing at h
    cases h <;> rfl
  · cases h <;> rfl

/-! ## A state without foreign code that could write `G` -/

def inert (code : ByteArray) : Bool :=
  code.size != DELEGATION_SIZE && code.data.all fun b => b != 0x5d && b != 0xf0 && b != 0xf5

theorem inert_sound {code : ByteArray} (h : inert code = true) : Inert code := by
  unfold inert at h
  simp only [Bool.and_eq_true, bne_iff_ne, Array.all_eq_true] at h
  exact ⟨h.1, fun i hi => ⟨(h.2 i hi).1.1, (h.2 i hi).1.2, (h.2 i hi).2⟩⟩

theorem codes_some {x : Hash32} {code : ByteArray} : ∀ {l : List Host}, (codesOf l)[x]? = some code →
    ∃ h ∈ l, code = h.bytes
  | [], found => by
    unfold codesOf at found
    rw [Std.ExtTreeMap.getElem?_empty] at found
    cases found
  | h :: l, found => by
    unfold codesOf at found
    rw [Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · cases found; exact ⟨h, List.mem_cons_self, rfl⟩
    · obtain ⟨h', mem, same⟩ := codes_some found
      exact ⟨h', List.mem_cons_of_mem _ mem, same⟩

theorem tame_empty : Tame .empty := .inr (.inr ⟨by decide, fun _ h => absurd h (Nat.not_lt_zero _)⟩)

theorem held_before {stubs : List Host} (small : (stubs.all fun h => inert h.bytes) = true) :
    Held (before (stage stubs).hosts) := by
  intro hash code found
  unfold before genesis TransactionState.getCode TransactionState.ofBlock at found
  simp only [Std.ExtTreeMap.getElem?_empty] at found
  split at found
  · cases found; exact tame_empty
  unfold EthLib.Execution.State.State.getCode at found
  split at found
  · cases found; exact tame_empty
  dsimp only at found
  split at found
  · rename_i stored
    cases found
    obtain ⟨h, mem, rfl⟩ := codes_some stored
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .inl proxy_bytes.symm
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact .inr (.inl implementation_bytes.symm)
      · exact .inr (.inr (inert_sound (List.all_eq_true.mp small h mem)))
  · cases found

/-! ## The transaction -/

namespace Sample

set_option maxRecDepth 1000000

/-- The request that the calldata `SUPPLY_WITH_PERMIT` of `Spec/System.lean` makes. -/
def REQUEST : Request := ⟨.supplyWithPermit ASSET 5 USER 0 0 27 1 1, .empty⟩

/-- The same calldata as a number. -/
def DATA : Blob := ⟨0x2c205f000000000000000000000000022222222222222222222222222222222222222220000000000000000000000000000000000000000000000000000000000000005000000000000000000000000111111111111111111111111111111111111111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b00000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001, 260⟩

/-- The token accepts the `permit`. -/
def TOKEN : Host := accepts ASSET_N 1 0xb4c53d6381f29c6b708c2d6e03c3cdb8ea4d91eae0247cd38fb4090076a4854f

/-- The supply library calls `setUserEMode(1)` on the Pool, and insists that it works. -/
def LIBRARY : Host := enters SUPPLY_LOGIC_N

def STUBS : List Host := [TOKEN, LIBRARY]

theorem data_is : SUPPLY_WITH_PERMIT = DATA.bytes := by decide +kernel

theorem user_is : USER = addr USER_N := by decide +kernel

theorem token_at : ASSET = addr TOKEN.place := by decide +kernel

theorem token_code : accepting 1 = TOKEN.bytes := by decide +kernel

theorem library_at : SUPPLY_LOGIC = addr LIBRARY.place := by decide +kernel

theorem library_code : entering = LIBRARY.bytes := by decide +kernel

theorem token_mem : TOKEN ∈ (stage STUBS).hosts := .tail _ (.tail _ (.head _))

theorem library_mem : LIBRARY ∈ (stage STUBS).hosts := .tail _ (.tail _ (.tail _ (.head _)))

theorem decodes : REQUEST.call.Decodes SUPPLY_WITH_PERMIT :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem stubs_ready : ready STUBS = true := by decide +kernel

theorem stubs_inert : (STUBS.all fun h => inert h.bytes) = true := by decide +kernel

/-- `GUARD_SLOT` as a number. -/
def GUARD_N : Nat := 0x9b779b17422d0df92223018b32b4d1fa46e071723d6817e2486d003becc55f00

/-- Runs a call of the implementation as `Scene.run` does, but only if `G` is set, and if the reply has at most 32 bytes. -/
def runGuarded (h : Host) (q : Query) (k : Notes) : Option Outcome :=
  match (stage STUBS).run 3 h q k with
  | some r => bif Nat.beq (wordIn GUARD_N k.flags) 1 && Nat.ble r.out.size 32 then some r else none
  | none => none

/-- The implementation reverts. -/
def reverts (o : Option Outcome) : Bool :=
  match o with
  | some r => !r.ok
  | none => false

/-- The kernel replays the implementation to its end, with `runGuarded` for each of its calls. -/
theorem replayed : reverts ((stage STUBS).replay runGuarded implementationHost.par ⟨POOL_N, USER_N, DATA, true⟩ START 4096
    {} {} START 0) = true := by decide +kernel

theorem reverts_some {o : Option Outcome} (h : reverts o = true) : ∃ r, o = some r ∧ r.ok = false := by
  unfold reverts at h
  split at h
  · exact ⟨_, rfl, by simpa using h⟩
  · cases h

/-- `supplyWithPermit` calls `permit` on the asset with `G` set, and then the supply library, whatever the asset replied. -/
theorem script {M : Msg} {w : World} (clear : ¬w.Entered) : poolScript REQUEST M w =
    permitting M w.enter ASSET 5 0 27 1 1 fun w logs => supplying M w logs ASSET 5 USER 0 := by
  have same : poolScript REQUEST M w = guarded w fun w => permitting M w ASSET 5 0 27 1 1 fun w logs =>
      supplying M w logs ASSET 5 USER 0 := rfl
  rw [same]
  unfold guarded
  rw [ite_eq_right clear]

theorem runGuarded_some {h : Host} {q : Query} {k : Notes} {r : Outcome} (found : runGuarded h q k = some r) :
    (stage STUBS).run 3 h q k = some r ∧ wordIn GUARD_N k.flags = 1 ∧ r.out.size ≤ 32 := by
  unfold runGuarded at found
  split at found
  · rename_i r' ran
    cases hc : (Nat.beq (wordIn GUARD_N k.flags) 1 && Nat.ble r'.out.size 32) with
    | false => rw [hc] at found; cases found
    | true =>
      rw [hc] at found
      cases found
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
      exact ⟨ran, Nat.eq_of_beq_eq_true h1, Nat.le_of_ble_eq_true h2⟩
  · cases found

theorem flag_word {k : Notes} {s : TransactionState} (at_ : (stage STUBS).At k s) :
    flagOf s = BitVec.ofNat 256 (wordIn GUARD_N k.flags) := by
  have := at_.flags GUARD_N
  show transientOf s POOL GUARD_SLOT = _
  rw [pool_addr]
  exact this

/-- What the replay says of each call of the implementation. -/
structure Known (c : OutCall) : Prop where
  call : CallOf c.message.code c.message
  before : ∀ h ∈ (stage STUBS).hosts, h.Is c.caller.state
  after : ∀ h ∈ (stage STUBS).hosts, h.Is c.ended.state
  flag : flagOf c.caller.state = 1
  reply : c.ended.output.size ≤ 32

theorem known_of_replayed {c : OutCall} (h : (stage STUBS).Replayed runGuarded c) : Known c := by
  obtain ⟨h, q, k, r, found, -, call, -, before, -, output, after⟩ := h
  obtain ⟨-, flag, small⟩ := runGuarded_some found
  exact ⟨call, before.hosts, after.hosts, by rw [flag_word before, flag]; rfl, by rw [output, Blob.size_bytes]; exact small⟩

/-- The account of a host holds its code. -/
theorem holds_of_host {h : Host} {s : TransactionState} (is : h.Is s) : HoldsCode (addr h.place) h.bytes s := by
  obtain ⟨code, holds, pr⟩ := is.code
  rw [← show code = h.bytes from pr.eq]
  exact holds

theorem holds_token {s : TransactionState} (h : ∀ h ∈ (stage STUBS).hosts, h.Is s) : HoldsCode ASSET (accepting 1) s := by
  rw [token_at, token_code]
  exact holds_of_host (h _ token_mem)

theorem holds_library {s : TransactionState} (h : ∀ h ∈ (stage STUBS).hosts, h.Is s) : HoldsCode SUPPLY_LOGIC entering s := by
  rw [library_at, library_code]
  exact holds_of_host (h _ library_mem)

theorem hasCode_of_holds {address : Address} {code : ByteArray} {s : TransactionState} (h : HoldsCode address code s)
    (some_ : (BitVec.ofNat 256 code.size : U256) ≠ 0) : HasCode s address := by
  unfold HasCode
  rw [code_of_holds h]
  exact some_

end Sample

/-! ## The statement -/

/-- **One real transaction meets all these premises.** A user calls `supplyWithPermit` on a live Pool, with 15,000,000 gas. The
token accepts the `permit`. The supply library is `entering`, which calls `setUserEMode(1)` on the Pool and insists that this
works. It does not, since `G` is set, and the whole transaction reverts.

* First block: the transaction meets the premises of `pool_call` and of `pool_call_complete`.
* Second: this is its run. `permit` and `supply` are the calls that the implementation sends, and they are `Modest` and
  `ModestInAll`.
* Third: the transaction meets the premises of `flag_balanced`.
* Fourth: the implementation runs a guarded function in it, and is about to send the call of the library. With the third block,
  these are the premises of `flag_held_during_calls`.
* Fifth: this call, as a run of its own, meets the premises of `flag_stays_set`. In it, code that is not enrolled runs on the
  storage of the Pool. -/
def PremisesHoldTogether : Prop :=
  ∃ (request : Request) (message : Msg) (state : TransactionState) (ended : Frame) (c permit supply : OutCall)
    (start library : BurnStart F Nat) (evm inner : Frame) (resume : Frame → Except EvmError Frame),
    (CallOf Code.AavePoolEth.CODE message ∧ message.currentTarget = POOL ∧ message.caller ≠ PROXY_ADMIN ∧
      message.depth = 0 ∧ message.gas = CALL_GAS ∧ message.calldata = SUPPLY_WITH_PERMIT ∧ Ready message state ∧
      Entered F message state .empty state .empty ∧ Live state ∧ state.getAccountCode ASSET = .ok (accepting 1) ∧
      state.getAccountCode SUPPLY_LOGIC = .ok entering ∧ WellFormed request message (.of state POOL) ∧
      request.Affordable message (.of state POOL)) ∧
    (Completed message state .empty ended ∧ ended.error = some .revert ∧ Runs message state .empty state [c] ended ∧
      Runs c.message c.caller.state c.caller.substate.child c.caller.state [permit, supply] c.ended ∧
      Modest [permit, supply] ∧ ModestInAll [permit, supply]) ∧
    (start = .call message state .empty (GasMeter.start message.gas message.reservoir) ∧ AsSent start ∧
      LibrariesKeepFlag start ∧ flagOf start.state = 0 ∧ EndsAs start ended) ∧
    (RunReaches F Nat start evm ∧ OnPool Code.AavePoolEthImpl.CODE evm ∧ SelectorIn evm.message.calldata GUARDED ∧
      evm.running = true ∧ step F evm = .ok (.child supply.caller supply.message resume)) ∧
    (library = .child supply.caller supply.message ∧ AsSent library ∧ LibrariesKeepFlag library ∧
      flagOf library.state = 1 ∧ RunReaches F Nat library inner ∧ Foreign inner ∧ inner.message.code = entering)

open Sample in
theorem premises_hold_together : PremisesHoldTogether := by
  obtain ⟨all, sep, plain⟩ := ready_sound stubs_ready
  have live := before_live sep
  have begins := before_at sep all
  have held := held_before stubs_inert
  have short : SUPPLY_WITH_PERMIT.size ≤ 2 ^ 16 := by decide +kernel
  have call : CallOf Code.AavePoolEth.CODE (messageOf USER SUPPLY_WITH_PERMIT) := messageOf_call short
  have isReady : Ready (messageOf USER SUPPLY_WITH_PERMIT) (before (stage STUBS).hosts) := messageOf_ready short sep
  have asked : Query.Is ⟨POOL_N, USER_N, DATA, true⟩ (messageOf USER SUPPLY_WITH_PERMIT) := by
    rw [data_is, user_is]; exact messageOf_is (by decide)
  have stranger : USER ≠ PROXY_ADMIN := by decide +kernel
  generalize before (stage STUBS).hosts = state at live begins held isReady
  generalize hM : messageOf USER SUPPLY_WITH_PERMIT = M at call isReady asked
  have at_ : M.currentTarget = POOL := by rw [← hM]; rfl
  have data : M.calldata = SUPPLY_WITH_PERMIT := by rw [← hM]; rfl
  have depth : M.depth = 0 := by rw [← hM]; rfl
  have gas : M.gas = CALL_GAS := by rw [← hM]; rfl
  have writes : M.isStatic = false := by rw [← hM]; rfl
  have other : M.caller ≠ PROXY_ADMIN := by rw [← hM]; exact stranger
  have entered : Entered Spec.F M state .empty state .empty := .inl ⟨fun h => h.2 asked.value, rfl, rfl⟩
  have clear : flagOf state = 0 := flag_word begins
  have wf : WellFormed REQUEST M (.of state POOL) :=
    ⟨by rw [data]; exact decodes, asked.value, fun _ => by
      show (flagOf state).toNat ≤ 1
      rw [clear]; decide, trivial⟩
  -- The proxy sends one message, to the implementation.
  obtain ⟨least, fits, heavy⟩ := pool_call_complete_heavy
  obtain ⟨c, begin_, calls, ended, completed, runs, inner, ends⟩ := heavy REQUEST M state state .empty .empty call at_ other
    (by rw [depth]; decide) (by rw [gas]; exact fits) isReady entered live wf writes
  obtain ⟨_, stopped, entered', path, -, -⟩ := id runs
  obtain ⟨-, rfl⟩ := entered.unique entered'
  rcases Proxy.i2_others_only_delegate M state state .empty .empty [c] stopped call other entered
    (by rw [at_]; exact live_has live) ⟨state, .empty, entered, path⟩ with none | ⟨_, same, sends, is⟩
  · cases none
  cases same
  have share := Proxy.share_of_proxy call other (no_proxy_function wf.decodes) (selector_of_decodes wf.decodes)
    isReady.calldata (by rw [depth]; decide) (by rw [gas]; decide) path rfl sends.gas
  rw [at_] at sends is
  rw [live_implementation live] at sends
  obtain ⟨less, ran⟩ := completed_of_path path c List.mem_cons_self (by rw [sends.target]; nofun)
  have callee : CallOf Code.AavePoolEthImpl.CODE c.message := callee_of call live less sends (by rw [at_]; exact is)
  have account : c.message.currentTarget = POOL := sends.currentTarget.trans at_
  have depth' : c.message.depth = 1 := by rw [sends.depth, depth]
  -- The kernel has replayed what the implementation does with it.
  obtain ⟨r, found, no⟩ := reverts_some replayed
  have children : ∀ h q k r, runGuarded h q k = some r → q.data.size ≤ 2 ^ 16 ∧ (stage STUBS).Right 3 h q k r :=
    fun h q k r found => Scene.run_sound hashes_hold plain 3 h q k r (runGuarded_some found).1
  have asked' : Query.Is ⟨POOL_N, USER_N, DATA, true⟩ c.message := by
    have sends : c.Sends M .delegatecall (addr IMPLEMENTATION_N) DATA.bytes := by
      rw [← implementation_addr, ← data_is, ← data]; exact sends
    exact Query.child_is asked (by decide) sends
  have now : (stage STUBS).At START c.caller.state :=
    (Scene.on_iff is).mp ((Scene.on_iff (World.of_is state POOL)).mpr begins)
  obtain ⟨⟨error, -⟩, calls', runs', few, told⟩ := Scene.frame_sound hashes_hold plain children (by decide) found
    implementation_good.code (implementation_bytes ▸ callee) asked' (by rw [depth']; decide)
    (Nat.le_trans (by decide +kernel) share) now ran
  obtain ⟨rfl, rfl⟩ := runs_unique runs' inner
  have known : ∀ oc ∈ calls, Known oc := fun oc mem => known_of_replayed (told oc mem)
  have leaves : Leaves REQUEST.call calls := by
    refine ⟨⟨Nat.le_trans (List.Sublist.sum_le_sum ((List.dropLast_sublist _).map _) fun _ _ => Nat.zero_le _)
      (Nat.le_trans few (by decide)), fun oc mem => Nat.le_trans (known oc mem).reply (by decide)⟩, fun long => long.elim⟩
  obtain ⟨whole, why, handed, follows⟩ := ends leaves
  have failed : ended.error = some .revert := whole.resolve_left fun ok => by
    have := handed.success.mp ok
    rw [error, no] at this
    cases this
  -- It follows the script of `supplyWithPermit`: first the `permit`, and then the library.
  have shallow : c.message.depth < STACK_DEPTH_LIMIT := by rw [depth']; decide
  have free : ¬(World.of c.caller.state POOL).Entered := fun set => by
    have set : flagOf c.caller.state = 1 := set
    have zero : flagOf c.caller.state = 0 := flag_word now
    rw [zero] at set
    exact absurd set (by decide)
  rw [script free] at follows
  unfold permitting at follows
  have coded : HasCode c.caller.state ASSET := hasCode_of_holds (holds_token now.hosts) (by decide +kernel)
  obtain ⟨permit, rest, rfl, -, -, follows⟩ := call_of_follows follows why shallow coded
  unfold supplying Spec.library at follows
  have coded : HasCode permit.ended.state SUPPLY_LOGIC :=
    hasCode_of_holds (holds_library (known permit List.mem_cons_self).after) (by decide +kernel)
  obtain ⟨supply, rest, rfl, sends', now', follows⟩ := call_of_follows follows why shallow coded
  cases none_after_library follows
  have first := known permit List.mem_cons_self
  have second := known supply (List.mem_cons_of_mem _ List.mem_cons_self)
  have inAll : ModestInAll [permit, supply] := by
    refine ⟨Nat.le_trans few (by decide), ?_⟩
    have h1 := first.reply
    have h2 := second.reply
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  -- The whole run reaches the frame that sends the second call.
  obtain ⟨_, _, reach1, -, running1, sent1⟩ := sender_of_runs call.noPrecompile runs c List.mem_cons_self
  obtain ⟨evm, resume, reach2, same, running, sent⟩ :=
    sender_of_runs callee.noPrecompile inner supply (List.mem_cons_of_mem _ List.mem_cons_self)
  have reach : RunReaches Spec.F Nat (.call M state .empty (GasMeter.start M.gas M.reservoir)) evm := by
    refine reach1.trans (.childRun running1 sent1 ?_)
    rw [BurnStart.child_eq_call (by rw [sends.target]; nofun)]
    exact reach2
  have asSent : AsSent (.call M state .empty (GasMeter.start M.gas M.reservoir)) :=
    ⟨M, state, .empty, call.gas, call.calldata, call.precompiles, .inl ⟨call.target, rfl⟩⟩
  have keep : LibrariesKeepFlag (.call M state .empty (GasMeter.start M.gas M.reservoir)) :=
    libraries_keep_flag ⟨⟨(fit_of_sent asSent).1, .inl call.code, by rw [call.target]; nofun, fun _ => call.account, held⟩,
      rfl⟩
  -- That call runs the code of the library on the Pool.
  have run := second.call
  have called : supply.message.target ≠ none := by rw [run.target]; nofun
  have code : supply.message.code = entering := code_of_sends sends' (holds_library second.before) (by decide +kernel)
  have differs : ∀ {code : ByteArray}, code.size ≠ entering.size → supply.message.code ≠ code := fun size same =>
    size ((congrArg ByteArray.size same).symm.trans (congrArg ByteArray.size code))
  refine ⟨REQUEST, M, state, ended, c, permit, supply, _, _, evm, startFrame supply.message supply.caller.state
    supply.caller.substate.child (GasMeter.start supply.message.gas supply.message.reservoir), resume,
    ⟨call, at_, other, depth, gas, data, isReady, entered, live, code_of_holds (holds_token begins.hosts),
      code_of_holds (holds_library begins.hosts), wf, writes⟩,
    ⟨completed, failed, runs, inner, leaves.1, inAll⟩, ⟨rfl, asSent, keep, clear, completed⟩,
    ⟨reach, ⟨?_, ?_, ?_⟩, ?_, running, sent⟩,
    ⟨rfl, ?_, fun e a r => keep e a (reach.trans (.childRun running sent r)), ?_, ?_,
      ⟨sends'.currentTarget.trans account, ?_, ?_⟩, code⟩⟩
  · rw [same]; exact account
  · rw [same, sends.target]; nofun
  · rw [same]; exact callee.code
  · rw [same, sends.calldata, data]
    exact ⟨0x02c205f0, by decide, by decide +kernel, decodes.same⟩
  · rw [BurnStart.child_eq_call called]
    exact ⟨_, _, _, run.gas, run.calldata, run.precompiles, .inl ⟨run.target, rfl⟩⟩
  · rw [BurnStart.state_child]; exact second.flag
  · rw [BurnStart.child_eq_call called]
    exact .call (entered_of_sends sends') (.body run.noPrecompile (.here _))
  · exact fun on => differs (by rw [Code.AavePoolEth.size_CODE]; decide +kernel) on.2.2
  · exact fun on => differs (by rw [Code.AavePoolEthImpl.size_CODE]; decide +kernel) on.2.2

end AaveV3EthereumVerify.Proofs.Both
