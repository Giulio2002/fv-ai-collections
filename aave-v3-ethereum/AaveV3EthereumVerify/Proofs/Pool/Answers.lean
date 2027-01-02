import AaveV3EthereumVerify.Proofs.Pool.Direct
import AaveV3EthereumVerify.Proofs.Sym.Script

/-!
# How long an answer can be (`AaveV3EthereumVerify.Proofs.Pool.Answers`)

The proxy copies what it gets back, and pays for each byte of it. So for the liveness of a call through the proxy, the answers
of the implementation must have a limit. If no callee answers with more than 64 KiB, then no answer has more than 128 KiB.

`Tree.brief` is the test for it: each end of a tree gives back words, parts of words, and whole replies of the callees.
The batch has answers that the executor does not know, and three views have a list or a string. For those, the limit
comes from the script.
-/

namespace AaveV3EthereumVerify.Proofs.Sym

open EthLib.Base (U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Spec

variable {M : Msg} {e : Env} {ks : List Nat}

/-! ## The test -/

/-- The word is no more than this, when each of the replies `ks` has at most 64 KiB. -/
def W.most (ks : List Nat) : W → Option Nat
  | .lit n => some n
  | .rsize k => bif ks.any (Nat.beq k) then some (2 ^ 16) else none
  | _ => none

/-- The size of a piece is no more than this. -/
def Piece.most (ks : List Nat) : Piece → Option Nat
  | .word _ => some 32
  | .part _ _ n => some n
  | .src _ _ n => n.most ks
  | .zeros n => n.most ks

def mostOf (ks : List Nat) : List Piece → Option Nat
  | [] => some 0
  | p :: ps => match p.most ks, mostOf ks ps with
    | some a, some b => some (a + b)
    | _, _ => none

/-- These pieces have at most 128 KiB together. -/
def short (ks : List Nat) (ps : List Piece) : Bool :=
  match mostOf ks ps with
  | some n => Nat.ble n (2 ^ 17)
  | none => false

/-- Every answer in the tree is short: each revert, and with `full` each success too. `ks` are the replies so far. -/
def Tree.brief (full : Bool) : List Nat → Tree → Bool
  | _, .stuck _ => false
  | _, .cut _ => true
  | ks, .stop ps => !full || short ks ps
  | ks, .revert ps => short ks ps
  | _, .bad x => x != .revert
  | ks, .branch _ yes no => yes.brief full ks && no.brief full ks
  | ks, .read _ _ next => next.brief full ks
  | ks, .sstore _ _ next => next.brief full ks
  | ks, .tstore _ _ next => next.brief full ks
  | ks, .log _ _ next => next.brief full ks
  | ks, .call _ _ _ _ k next => next.brief full (k :: ks)

/-! ## What the test proves -/

/-- The replies `ks` have at most 64 KiB each. -/
def Light (e : Env) (ks : List Nat) : Prop := ∀ k ∈ ks, (e.b k).size ≤ 2 ^ 16

theorem W.most_sound (light : Light e ks) {n : Nat} : ∀ {w : W}, w.most ks = some n → (w.eval M e).toNat ≤ n
  | .lit m, h => by
    cases h
    show (BitVec.ofNat 256 n).toNat ≤ n
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_le ..
  | .rsize k, h => by
    have h : (bif ks.any (Nat.beq k) then some (2 ^ 16) else none) = some n := h
    cases hk : ks.any (Nat.beq k) with
    | false => rw [hk] at h; cases h
    | true =>
      rw [hk] at h
      cases h
      obtain ⟨k', hk', same⟩ := List.any_eq_true.mp hk
      obtain rfl := Nat.eq_of_beq_eq_true same
      show (BitVec.ofNat 256 (e.b k).size).toNat ≤ _
      rw [BitVec.toNat_ofNat]
      exact Nat.le_trans (Nat.mod_le ..) (light k hk')

theorem Piece.most_sound (light : Light e ks) {n : Nat} {p : Piece} (h : p.most ks = some n) :
    (p.bytes M e).size ≤ n := by
  cases p with
  | word v => cases h; exact Nat.le_of_eq (size_wordBytes _)
  | part v a m => cases h; exact Nat.le_of_eq (size_bufferBytes ..)
  | src s a m => exact Nat.le_trans (Nat.le_of_eq (size_bufferBytes ..)) (W.most_sound light (w := m) h)
  | zeros m => exact Nat.le_trans (Nat.le_of_eq (size_bufferBytes ..)) (W.most_sound light (w := m) h)

theorem mostOf_sound (light : Light e ks) : ∀ {ps : List Piece} {n : Nat}, mostOf ks ps = some n →
    (bytesOf M e ps).size ≤ n
  | [], _, _ => Nat.zero_le _
  | p :: ps, n, h => by
    unfold mostOf at h
    split at h
    · rename_i a b ha hb
      cases h
      show (p.bytes M e ++ bytesOf M e ps).size ≤ _
      rw [ByteArray.size_append]
      exact Nat.add_le_add (Piece.most_sound light ha) (mostOf_sound light hb)
    · cases h

theorem short_sound (light : Light e ks) {ps : List Piece} (h : short ks ps = true) :
    (bytesOf M e ps).size ≤ 2 ^ 17 := by
  unfold short at h
  split at h
  · rename_i n hn
    exact Nat.le_trans (mostOf_sound light hn) (Nat.le_of_ble_eq_true h)
  · cases h

/-- No callee answered with more than 64 KiB. -/
def LightCalls (calls : List OutCall) : Prop := ∀ oc ∈ calls, oc.ended.output.size ≤ 2 ^ 16

/-- The answer is short, if those of the callees are. Without `full` this is about reverts only. -/
def answering (full : Bool) : Goal where
  stop calls b := (b.error = some .revert ∨ full = true ∧ b.error = none) → LightCalls calls → b.output.size ≤ 2 ^ 17
  sent _ _ := True
  wrote _ _ _ := True

theorem Tree.holds_of_brief {full : Bool} {log0 : Array Log} {K : SFrame → Cfg → Prop} (any : ∀ s c, K s c) :
    ∀ {t : Tree} {ks : List Nat} {c : Cfg}, t.brief full ks = true → (LightCalls c.done → Light e ks) →
      t.holds K (answering full) M log0 e c
  | .stuck _, _, _, h, _ => nomatch h
  | .cut s, _, c, _, _ => any s c
  | .stop ps, ks, c, h, light => fun b _ err out _ _ why calls => by
    rcases why with why | ⟨full, -⟩
    · rw [err] at why; cases why
    · rw [out]
      refine short_sound (light calls) ?_
      unfold Tree.brief at h
      rw [full] at h
      exact h
  | .revert ps, ks, c, h, light => fun b _ _ out _ calls => by
    rw [out]
    exact short_sound (light calls) h
  | .bad x, _, c, h, _ => fun b _ err why _ => by
    rcases why with why | ⟨-, why⟩
    · rw [err] at why
      cases why
      cases h
    · rw [err] at why; cases why
  | .branch cond yes no, ks, c, h, light => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨fun _ => holds_of_brief any h1 light, fun _ => holds_of_brief any h2 light⟩
  | .read r i next, ks, c, h, light => fun _ => holds_of_brief any (t := next) h light
  | .sstore k v next, ks, c, h, light =>
    ⟨fun _ => trivial, fun _ => ⟨fun _ _ _ _ => ⟨trivial, trivial⟩, holds_of_brief any (t := next) h light⟩⟩
  | .tstore k v next, ks, c, h, light =>
    ⟨fun _ => trivial, fun _ => ⟨fun _ _ _ _ => ⟨trivial, trivial⟩, holds_of_brief any (t := next) h light⟩⟩
  | .log ts data next, ks, c, h, light => ⟨fun _ => trivial, fun _ => holds_of_brief any (t := next) h light⟩
  | .call kind dest input i k next, ks, c, h, light => by
    refine ⟨fun oc _ _ _ _ reply => ⟨fun _ _ => trivial, holds_of_brief any (t := next) h fun calls k' hk' => ?_⟩,
      fun _ _ reply => holds_of_brief any (t := next) h fun calls k' hk' => ?_⟩
    · have calls : LightCalls (c.done ++ [oc]) := calls
      rcases List.mem_cons.mp hk' with rfl | hk'
      · rw [reply]
        exact calls oc (List.mem_append_right _ List.mem_cons_self)
      · exact light (fun oc' ho => calls oc' (List.mem_append_left _ ho)) k' hk'
    · rcases List.mem_cons.mp hk' with rfl | hk'
      · rw [reply]
        exact Nat.zero_le _
      · exact light calls k' hk'

end AaveV3EthereumVerify.Proofs.Sym

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Base (U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Proofs.Sym
open AaveV3EthereumVerify.Code.AavePoolEthImpl

variable {M : Msg} {f : Fn} {state entry : TransactionState} {substate : Substate} {calls : List OutCall} {ended : Frame}

/-- The test for a function with its loops. -/
def Fn.brief (full : Bool) (f : Fn) : Bool := f.tree.brief full [] && f.loops.all fun x => x.2.brief full []

/-- The answer of a completed run of `f` has at most 128 KiB, when none of its callees answered with more than 64 KiB. -/
theorem answer_of_brief {full : Bool} (hf : f ∈ FUNCTIONS) (test : f.brief full = true) (call : CallOf CODE M)
    (free : M.value = 0) (has : HasSelector M.calldata f.selector) (runs : Runs M state substate entry calls ended)
    (why : ended.error = some .revert ∨ full = true ∧ ended.error = none) (light : LightCalls calls) :
    ended.output.size ≤ 2 ^ 17 := by
  obtain ⟨first, loops⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨entrySubstate, stopped, -, path, halted, rolled⟩ := runs
  have path : Path (processRunner F M.gas) (firstFrame M entry entrySubstate) calls stopped := path
  have good := good_of_fn (Q := answering full) hf call free has (fun _ _ => trivial) (fun _ _ _ => True)
    (fun e _ => Tree.holds_of_brief (fun _ _ => trivial) first fun _ _ hk => nomatch hk)
    (fun i x hx e c _ _ _ => Tree.holds_of_brief (fun _ _ => trivial)
      (List.all_eq_true.mp loops x (List.mem_of_getElem? hx)) fun _ _ hk => nomatch hk) path
  have error : ended.error = stopped.error := by
    rw [rolled]
    unfold rollbackOnError
    split <;> rfl
  have output : ended.output = stopped.output := by rw [rolled, output_rollbackOnError]
  rw [error] at why
  rw [output]
  refine (good.stop halted).elim (fun early => ?_) fun small => small why light
  exfalso
  rcases early with ⟨h, -⟩ | ⟨h, -⟩ <;> rcases why with why | ⟨-, why⟩ <;> rw [h] at why <;> cases why

/-- The views that answer with a list or a string. -/
def LONG_VIEWS : List Nat := [0x2083e183, 0x6c6f6ae1, 0xd1946dbc]

/-- All other functions pass the test, except for the batch. These three pass it for their reverts. -/
theorem brief_functions : ∀ f ∈ FUNCTIONS, f.selector ≠ 0xac9650d8 → f.brief (!LONG_VIEWS.contains f.selector) = true := by
  decide +kernel

/-! ## Sizes of encodings -/

theorem size_heads : ∀ (items : List Abi) (offset : Nat), (Abi.heads offset items).size = 32 * items.length
  | [], _ => by rw [Abi.heads]; rfl
  | item :: rest, offset => by
    have step : ∀ (x : U256) (k : Nat), (wordBytes x ++ Abi.heads k rest).size = 32 * (rest.length + 1) := fun x k => by
      rw [ByteArray.size_append, size_wordBytes, size_heads rest k]
      omega
    cases item <;> rw [Abi.heads] <;> first | exact step _ _ | exact fun _ h => nomatch h

theorem size_padded (data : ByteArray) : (padded data).size ≤ data.size + 31 := by
  unfold padded
  rw [size_bufferBytes]
  omega

theorem size_bytes (data : ByteArray) : (Abi.bytes data).encode.size ≤ data.size + 63 := by
  rw [Abi.encode, ByteArray.size_append, size_wordBytes]
  have := size_padded data
  omega

/-- The tails of several byte strings. -/
theorem size_tails : ∀ results : List ByteArray,
    (Abi.tails (results.map .bytes)).size ≤ (results.map ByteArray.size).sum + 63 * results.length
  | [] => by rw [List.map_nil, Abi.tails]; exact Nat.zero_le _
  | r :: rest => by
    have h1 := size_tails rest
    have h2 := size_bytes r
    have h3 : Abi.tails ((r :: rest).map .bytes) = (Abi.bytes r).encode ++ Abi.tails (rest.map .bytes) := by
      rw [List.map_cons, Abi.tails]
      exact fun _ h => nomatch h
    rw [h3, ByteArray.size_append, List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- One value that is not a word. -/
theorem size_one {item : Abi} (long : ∀ x, item ≠ .word x) : (encodeArgs [item]).size = 32 + item.encode.size := by
  have heads := size_heads [item] (32 * [item].length)
  have tails : Abi.tails [item] = item.encode ++ .empty := by
    rw [Abi.tails, Abi.tails]
    exact long
  unfold encodeArgs
  rw [Abi.encode, ByteArray.size_append, heads, tails, ByteArray.append_empty]
  rfl

theorem size_results (results : List ByteArray) :
    (encodeArgs [.list (results.map .bytes)]).size ≤ 64 + 95 * results.length + (results.map ByteArray.size).sum := by
  have tails := size_tails results
  rw [size_one (item := .list (results.map .bytes)) (fun _ h => nomatch h), Abi.encode, ByteArray.size_append,
    ByteArray.size_append, size_wordBytes, size_heads, List.length_map]
  omega

theorem size_text (text : ByteArray) : (encodeArgs [.bytes text]).size ≤ 95 + text.size := by
  have := size_bytes text
  rw [size_one (item := .bytes text) (fun _ h => nomatch h)]
  omega

theorem size_category (a b c d : U256) (text : ByteArray) :
    (encodeArgs [.struct [.word a, .word b, .word c, .word d, .bytes text]]).size ≤ 255 + text.size := by
  have := size_bytes text
  rw [size_one (item := .struct [.word a, .word b, .word c, .word d, .bytes text]) (fun _ h => nomatch h), Abi.encode,
    ByteArray.size_append, size_heads]
  have tails : Abi.tails [.word a, .word b, .word c, .word d, .bytes text] = (Abi.bytes text).encode ++ .empty := by
    rw [Abi.tails, Abi.tails, Abi.tails, Abi.tails, Abi.tails, Abi.tails]
    exact fun _ h => nomatch h
  rw [tails, ByteArray.append_empty]
  show 32 + (32 * 5 + _) ≤ _
  omega

theorem size_list (values : List U256) : (encodeArgs [.list (words values)]).size = 64 + 32 * values.length := by
  have tails : ∀ vs : List U256, Abi.tails (words vs) = .empty := fun vs => by
    induction vs with
    | nil => exact Abi.tails.eq_1
    | cons v vs ih => exact (Abi.tails.eq_2 v _).trans ih
  rw [size_one (item := .list (words values)) (fun _ h => nomatch h), Abi.encode, ByteArray.size_append,
    ByteArray.size_append, size_wordBytes, size_heads, tails]
  unfold words
  rw [List.length_map]
  show 32 + (32 + (32 * values.length + 0)) = _
  omega

/-! ## The batch -/

/-- All replies of these calls together. -/
def repliesOf (calls : List OutCall) : Nat := (calls.map fun c => c.ended.output.size).sum

theorem light_of_sum : ∀ {calls : List OutCall}, repliesOf calls ≤ 2 ^ 16 → LightCalls calls
  | [], _ => fun _ h => nomatch h
  | c :: rest, h => by
    have h : c.ended.output.size + repliesOf rest ≤ 2 ^ 16 := h
    intro oc ho
    rcases List.mem_cons.mp ho with rfl | ho
    · omega
    · exact light_of_sum (calls := rest) (by omega) oc ho

theorem no_early (why : ended.error = none ∨ ended.error = some .revert) : ¬StoppedEarly M state ended := by
  rintro ⟨h | ⟨h, -⟩, -⟩ <;> rcases why with why | why <;> rw [h] at why <;> cases why

theorem size_reason (out : ByteArray) : (if out.size = 0 then FAILED_CALL else out).size ≤ out.size + 4 := by
  split
  · exact Nat.le_trans (by decide : FAILED_CALL.size ≤ 4) (Nat.le_add_left ..)
  · exact Nat.le_add_right ..

/-- A batch of at most 256 calls answers with at most 128 KiB, if its callees answered with at most 64 KiB in total. The
Pool has code, so each call of the batch is sent. -/
theorem answer_of_batch (why : ended.error = none ∨ ended.error = some .revert) :
    ∀ (elements results : List ByteArray) (logs : Array Log) (w : World) (calls : List OutCall),
      Follows M state substate ended (batching M.currentTarget elements results logs w) calls → (∀ oc ∈ calls, Natural oc) →
      HasCode w.base M.currentTarget → (results.map ByteArray.size).sum + repliesOf calls ≤ 2 ^ 16 →
      results.length + elements.length ≤ 256 → ended.output.size ≤ 2 ^ 17
  | [], results, logs, w, calls, h, _, _, small, few => by
    unfold batching at h
    cases h with
    | finish _ returned _ _ =>
      rw [returned]
      have := size_results results
      have few : results.length + 0 ≤ 256 := few
      omega
    | early stopped => exact absurd stopped (no_early why)
  | element :: rest, results, logs, w, calls, h, natural, code, small, few => by
    have few : results.length + (rest.length + 1) ≤ 256 := few
    unfold batching at h
    cases h with
    | @call _ _ _ _ _ _ c more sent now _ tail =>
      have small : (results.map ByteArray.size).sum + (c.ended.output.size + repliesOf more) ≤ 2 ^ 16 := small
      have tail : Follows M state substate ended (if c.ended.error.isNone = true then batching M.currentTarget rest
          (results ++ [c.ended.output]) (logs ++ (c.reply M.currentTarget).logs) (.of c.ended.state M.currentTarget)
        else .revert (some (if c.ended.output.size = 0 then FAILED_CALL else c.ended.output))) more := tail
      by_cases ok : c.ended.error.isNone = true
      · rw [ite_eq_left ok] at tail
        refine answer_of_batch why rest _ _ _ more tail (fun oc ho => natural oc (List.mem_cons_of_mem _ ho)) ?_ ?_ ?_
        · exact (natural c List.mem_cons_self).coded (by rw [sent.target]; rfl) _ (hasCode_of_is now code)
        · rw [List.map_append, List.sum_append]
          show (results.map ByteArray.size).sum + (c.ended.output.size + 0) + repliesOf more ≤ 2 ^ 16
          omega
        · rw [List.length_append]
          show results.length + 1 + rest.length ≤ 256
          omega
      · rw [ite_eq_right ok] at tail
        cases tail with
        | revert _ reason =>
          rw [reason _ rfl]
          have := size_reason c.ended.output
          omega
        | early stopped => exact absurd stopped (no_early why)
    | refused _ tail =>
      have tail : Follows M state substate ended (.revert (some FAILED_CALL)) calls := tail
      cases tail with
      | revert _ reason => rw [reason _ rfl]; decide
      | early stopped => exact absurd stopped (no_early why)
    | noCode _ empty _ => exact absurd code empty
    | noCodeReply _ empty _ _ _ => exact absurd code empty
    | early stopped => exact absurd stopped (no_early why)

/-! ## Every request -/

/-- A well-formed call of one of these functions, when the answer of `f` is known to be short. -/
theorem answer_of_args {sel : Nat} {heads : List U256} {full : Bool} (A : Args M.calldata sel heads)
    (known : (FUNCTIONS.any fun f => Nat.beq f.selector sel && f.brief full) = true) (call : CallOf CODE M) (free : M.value = 0)
    (runs : Runs M state substate entry calls ended) (why : ended.error = some .revert ∨ full = true ∧ ended.error = none)
    (light : LightCalls calls) : ended.output.size ≤ 2 ^ 17 := by
  obtain ⟨f, hf, test⟩ := List.any_eq_true.mp known
  obtain ⟨same, test⟩ := Bool.and_eq_true_iff.mp test
  have has : HasSelector M.calldata f.selector := by
    rw [Nat.eq_of_beq_eq_true same]
    exact ⟨by have := A.size; omega, A.same⟩
  exact answer_of_brief hf test call free has runs why light

theorem length_reservesList (w : World) : w.reservesList.length ≤ w.reservesCount.toNat := by
  unfold World.reservesList
  refine Nat.le_trans (List.length_filter_le ..) ?_
  rw [List.length_map, List.length_range]

/-- Whatever a request asks for, the answer has at most 128 KiB, when the callees answered with at most 64 KiB in total. -/
theorem answer_of_request {request : Request} (call : CallOf CODE M) (code : HasCode entry M.currentTarget)
    (wf : WellFormed request M (.of entry M.currentTarget)) (afford : request.Affordable M (.of entry M.currentTarget))
    (runs : Runs M state substate entry calls ended)
    (follows : Follows M state substate ended (poolScript request M (.of entry M.currentTarget)) calls)
    (why : ended.error = none ∨ ended.error = some .revert) (small : repliesOf calls ≤ 2 ^ 16) :
    ended.output.size ≤ 2 ^ 17 := by
  have light := light_of_sum small
  have usual : ∀ {sel heads}, Args M.calldata sel heads →
      (FUNCTIONS.any fun f => Nat.beq f.selector sel && f.brief true) = true → ended.output.size ≤ 2 ^ 17 := fun A known =>
    answer_of_args A known call wf.value runs (why.elim (fun h => .inr ⟨rfl, h⟩) .inl) light
  have long : ∀ {sel heads out w}, Args M.calldata sel heads →
      (FUNCTIONS.any fun f => Nat.beq f.selector sel && f.brief false) = true →
      Follows M state substate ended (.finish w #[] out) calls → out.size ≤ 2 ^ 17 → ended.output.size ≤ 2 ^ 17 := by
    intro sel heads out w A known h fits
    rcases why with ok | reverted
    · cases h with
      | finish _ returned _ _ => rw [returned]; exact fits
      | early stopped => exact absurd stopped (no_early (.inl ok))
    · exact answer_of_args A known call wf.value runs (.inl reverted) light
  have decodes := wf.decodes
  obtain ⟨asked, label⟩ := request
  cases asked with
  | multicall items =>
    obtain ⟨-, few, -⟩ := afford
    exact answer_of_batch why items [] #[] _ calls follows (fun oc ho => (Runs.real (p := anySize) (by decide)
      call.gas runs rfl oc ho).natural) code (by show 0 + _ ≤ _; omega) (by show 0 + _ ≤ _; omega)
  | flashLoan _ _ _ _ _ _ _ => obtain ⟨_, ⟨_, _, _, _, A, -⟩, -⟩ := decodes; exact usual A (by decide +kernel)
  | flashLoanSimple _ _ _ _ _ => obtain ⟨_, A, -⟩ := decodes; exact usual A (by decide +kernel)
  | mintToTreasury _ => obtain ⟨_, A, -⟩ := decodes; exact usual A (by decide +kernel)
  | configureEModeCategory _ _ _ _ _ _ => obtain ⟨_, _, A, -⟩ := decodes; exact usual A (by decide +kernel)
  | view function => cases function with
    | getEModeCategoryData id =>
      have few : label.size ≤ 1024 := afford
      exact long decodes (by simp only [PoolView.head]; decide +kernel) follows
        (Nat.le_trans (size_category _ _ _ _ label) (by omega))
    | getEModeCategoryLabel id =>
      have few : label.size ≤ 1024 := afford
      exact long decodes (by simp only [PoolView.head]; decide +kernel) follows
        (Nat.le_trans (size_text label) (by omega))
    | getReservesList =>
      have few : (World.of entry M.currentTarget).reservesCount.toNat ≤ 128 := afford
      have := length_reservesList (.of entry M.currentTarget)
      exact long decodes (by decide +kernel) follows (by rw [size_list]; omega)
    | _ => exact usual decodes (by simp only [PoolView.head]; decide +kernel)
  | _ => exact usual decodes (by decide +kernel)

end AaveV3EthereumVerify.Proofs.Pool
