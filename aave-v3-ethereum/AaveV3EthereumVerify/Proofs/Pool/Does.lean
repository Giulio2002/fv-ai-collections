import AaveV3EthereumVerify.Proofs.Sym.Script
import AaveV3EthereumVerify.Proofs.Pool.Calls
import AaveV3EthereumVerify.Proofs.Pool.Initialize

/-!
# The steps that the functions share (`AaveV3EthereumVerify.Proofs.Pool.Does`)

One lemma for each run of tree nodes that the compiler repeats from function to function, against the piece of the
reference model that it implements: the checks of the arguments, the reentrancy flag, a question, a library call and
the usual ends.
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Base (U256 Address toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.AavePoolEthImpl
open AaveV3EthereumVerify.Proofs.Sym
open AaveV3EthereumVerify.Code.AavePoolEthImpl

variable {K : SFrame → Cfg → Prop} {static : Prop} {M : Msg} {state : TransactionState} {substate : Substate}
  {whole : Script} {e : Env} {c : Cfg} {s : Script} {F : Facts}

/-! ## Sizes -/

/-- The calldata and the replies are positive signed words, and precompiles are where the protocol puts them. -/
structure Small (M : Msg) (e : Env) : Prop where
  calldata : M.calldata.size < 2 ^ 255
  reply : ∀ k, (e.b k).size < 2 ^ 255
  precompiles : M.txEnv.precompiles = some

theorem small_of {L : Limits} {code : ByteArray} (call : CallOf code M) (hold : L.Hold M e) (h1 : L.calldata < 2 ^ 255)
    (h2 : L.reply < 2 ^ 255) : Small M e :=
  ⟨Nat.lt_of_le_of_lt hold.calldata h1, fun k => Nat.lt_of_le_of_lt (hold.reply k) h2, call.precompiles⟩

theorem bufferBytes_whole (b : ByteArray) : bufferBytes b 0 b.size = b := by
  refine EthLib.Base.eq_of_byteAtOrZero (size_bufferBytes ..) fun i => ?_
  rw [byteAtOrZero_bufferBytes, Nat.zero_add]
  split
  · rfl
  · rename_i h
    exact (EthLib.Base.byteAtOrZero_of_size_le (Nat.le_of_not_lt h)).symm

theorem bytesOf_passOn (small : Small M e) (k : Nat) : bytesOf M e [.src (.ret k) (.lit 0) (.rsize k)] = e.b k := by
  show bufferBytes (e.b k) 0 (BitVec.ofNat 256 (e.b k).size).toNat ++ ByteArray.empty = _
  rw [ByteArray.append_empty, ofNat_toNat (Nat.lt_trans (small.reply k) (by decide)), bufferBytes_whole]

/-! ## Arguments -/

theorem eval_argBytes (h1 : 4 ≤ M.calldata.size) (h2 : M.calldata.size < 2 ^ 255) :
    (argBytes.eval M e).toNat = M.calldata.size - 4 := by
  show (BitVec.ofNat 256 _ + BitVec.ofNat 256 M.calldata.size : U256).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The heads are all there. -/
theorem args_long {sel : Nat} {heads : List U256} (A : Args M.calldata sel heads) (small : Small M e) {n : Nat}
    (hn : n = 32 * heads.length) : (W.bin .slt argBytes (.lit n)).eval M e = 0 := by
  have h1 := A.size
  have h2 := small.calldata
  have h3 := eval_argBytes (M := M) (e := e) (by omega) h2
  refine ite_eq_right ?_
  rw [toSigned_of_lt (by rw [h3]; omega), h3, toSigned_of_lt (by rw [W.eval_lit, ofNat_toNat (by omega)]; omega),
    W.eval_lit, ofNat_toNat (by omega)]
  omega

/-- A head of the arguments, as the code reads it. -/
theorem args_word {sel : Nat} {heads : List U256} (A : Args M.calldata sel heads) (i : Nat) {v : U256}
    (h : heads[i]? = some v) {n : Nat} (hn : n = 4 + 32 * i := by rfl) (small : n < 2 ^ 256 := by decide) :
    (cd n).eval M e = v := by
  obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.mp h
  rw [← hv, ← A.words i hi]
  show loadWord M.calldata (BitVec.ofNat 256 n).toNat 32 = loadWord M.calldata (4 + 32 * i) 32
  rw [ofNat_toNat small, hn]

theorem fits_address {a : W} {x : Address} (h : a.eval M e = x.toU256) : (fits a B160).eval M e ≠ 0 :=
  fits_iff.mpr (h ▸ toNat_address x)

theorem mask_num {n m : Nat} (hn : n ≤ 256) (hm : m = 2 ^ n - 1) (x : BitVec n) :
    numWord x &&& BitVec.ofNat 256 m = numWord x := by
  have small : (numWord x).toNat < 2 ^ n := by
    rw [BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt
  apply BitVec.eq_of_toNat_eq
  have : 2 ^ n ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) hn
  have : 0 < 2 ^ n := Nat.two_pow_pos n
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hm, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt small]

theorem fits_num {a : W} {n m : Nat} {x : BitVec n} (h : a.eval M e = numWord x) (hm : m = 2 ^ n - 1 := by rfl)
    (hn : n ≤ 256 := by decide) : (fits a m).eval M e ≠ 0 := by
  refine (W.true_iff _).mp ?_
  show a.eval M e = a.eval M e &&& BitVec.ofNat 256 m
  rw [h, mask_num hn hm]

theorem bool_word (b : Bool) : isZero (isZero (boolWord b)) = boolWord b := by cases b <;> decide

theorem isBool_bool {a : W} {b : Bool} (h : a.eval M e = boolWord b) : (isBool a).eval M e ≠ 0 := by
  refine (W.true_iff _).mp ?_
  show a.eval M e = isZero (isZero (a.eval M e))
  rw [h, bool_word]

theorem holds_nil : Facts.Hold M e [] := fun _ h => nomatch h

theorem holds_cons {cond : W} (h : cond.eval M e ≠ 0) (hF : F.Hold M e) : Facts.Hold M e ((cond, true) :: F) := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact ⟨fun _ => rfl, fun _ => h⟩
  · exact hF f hf

/-! ## The reentrancy flag -/

theorem guard_slot : (G.eval M e : U256) = GUARD_SLOT := by
  show BitVec.ofNat 256 0x9b779b17422d0df92223018b32b4d1fa46e071723d6817e2486d003becc55f00 = GUARD_SLOT
  decide

theorem error_bytes {n : Nat} (h : n < 2 ^ 32) : bytesOf M e [head n] = customError n := bytesOf_call h []

/-- The word of a `bool` that is not 0 is 1. -/
theorem eq_one {x : U256} (h : x.toNat ≤ 1) (h' : x ≠ 0) : x = 1 := by
  apply BitVec.eq_of_toNat_eq
  have : x.toNat ≠ 0 := fun h0 => h' (BitVec.eq_of_toNat_eq h0)
  show x.toNat = 1
  omega

theorem does_guarded {i : Nat} {next : Tree} {body : World → Script} (may : M.isStatic = true → static)
    (flag : (c.w.transient GUARD_SLOT).toNat ≤ 1)
    (go : Does K static M state substate whole e next { c with w := c.w.enter } (body c.w.enter)) :
    Does K static M state substate whole e
      (.read (.tload G) i <| .branch (.var i) (error 0x3ee5aeb5) <| .tstore G (.lit 1) next) c (guarded c.w body) := by
  refine .read fun h => ?_
  have h : e.w i = c.w.transient GUARD_SLOT := h.trans (congrArg c.w.transient guard_slot)
  unfold guarded
  refine .branch (fun set => ?_) fun clear => ?_
  · have set : e.w i ≠ 0 := set
    have : c.w.Entered := eq_one flag (h ▸ set)
    rw [ite_eq_left this]
    exact .reverts (error_bytes (by decide))
  · have clear : e.w i = 0 := clear
    have : ¬c.w.Entered := fun h1 => by
      have h1 : c.w.transient GUARD_SLOT = 1 := h1
      rw [← h, clear] at h1
      exact absurd h1 (by decide)
    rw [ite_eq_right this]
    refine .tstore may ?_
    rw [guard_slot]
    exact go

/-- A function that looks at the flag, and does not set it. -/
theorem does_unentered {i : Nat} {next : Tree} {body : Script} (flag : (c.w.transient GUARD_SLOT).toNat ≤ 1)
    (go : Does K static M state substate whole e next c body) :
    Does K static M state substate whole e (.read (.tload G) i <| .branch (.var i) (error 0x3ee5aeb5) next) c
      (unentered c.w body) := by
  refine .read fun h => ?_
  have h : e.w i = c.w.transient GUARD_SLOT := h.trans (congrArg c.w.transient guard_slot)
  unfold unentered
  refine .branch (fun set => ?_) fun clear => ?_
  · have set : e.w i ≠ 0 := set
    have : c.w.Entered := eq_one flag (h ▸ set)
    rw [ite_eq_left this]
    exact .refuses
  · have clear : e.w i = 0 := clear
    have : ¬c.w.Entered := fun h1 => by
      have h1 : c.w.transient GUARD_SLOT = 1 := h1
      rw [← h, clear] at h1
      exact absurd h1 (by decide)
    rw [ite_eq_right this]
    exact go

/-! ## Questions -/

/-- The flag of a call says whether it succeeded. -/
theorem flag_iff {r : Reply} {x : U256} (h : x = if r.ok then 1 else 0) : x ≠ 0 ↔ r.ok = true := by
  cases hr : r.ok <;> rw [hr] at h <;> subst h <;> decide

/-- What the code finds out about a reply that should be one word. -/
theorem short_iff_reply (small : Small M e) {k n : Nat} (hn : n < 2 ^ 255) :
    (W.bin .slt (.rsize k) (.lit n)).eval M e ≠ 0 ↔ (e.b k).size < n := by
  rw [← W.true_iff]
  show EthLib.Base.U256.toSigned (BitVec.ofNat 256 (e.b k).size) < EthLib.Base.U256.toSigned (BitVec.ofNat 256 n) ↔ _
  have h := small.reply k
  rw [toSigned_of_lt (by rw [ofNat_toNat (by omega)]; exact h), toSigned_of_lt (by rw [ofNat_toNat (by omega)]; exact hn),
    ofNat_toNat (by omega), ofNat_toNat (by omega)]
  omega

/-- A question whose answer is a word. `bad` is what the code does with an answer of another type. -/
theorem does_ask {α : Type} {d : W} {input : List Piece} {j k : Nat} {next : Tree} {dest : Address} {bytes : ByteArray}
    {type : W} {parse : U256 → Option α} {decode : Reply → Option α} {rest : α → Script} (small : Small M e)
    (hd : toAddressMasked (d.eval M e) = dest) (hi : bytesOf M e input = bytes)
    (isWord : ∀ r : Reply, decode r = r.asWord.bind parse)
    (types : type.eval M e ≠ 0 ↔ (parse ((W.rload k (.lit 0)).eval M e)).isSome = true)
    (go : ∀ a done, parse ((W.rload k (.lit 0)).eval M e) = some a →
      Does K static M state substate whole e next ⟨c.w, c.logs, done⟩ (rest a)) :
    Does K static M state substate whole e
      (.call .staticcall d input j k <|
        .branch (.var j) (refuse (.bin .slt (.rsize k) (.lit 0x20)) <| need type next) <| passOn k) c
      (Spec.ask c.w dest bytes decode rest) := by
  refine .ask rfl hd hi (fun h => nomatch h) fun r done flag reply => ?_
  have word : (W.rload k (.lit 0)).eval M e = loadWord r.output 0 32 := by
    show loadWord (e.b k) (BitVec.ofNat 256 0).toNat 32 = _
    rw [reply]
    rfl
  refine .branch (fun ok => .branch (fun short => ?_) fun long => .branch (fun fine => ?_) fun wrong => ?_) fun failed => ?_
  · have short := (short_iff_reply small (by decide)).mp short
    have : decode r = none := by
      rw [isWord, Reply.asWord, ite_eq_right (fun h => by rw [reply] at short; omega)]
      rfl
    rw [this]
    exact .refuses
  · have long := (not_congr (short_iff_reply small (by decide))).mp (fun h => h long)
    have ok := (flag_iff flag).mp ok
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (types.mp fine)
    have : decode r = some a := by
      rw [isWord, Reply.asWord, ite_eq_left ⟨ok, by rw [reply] at long; omega⟩, ← word]
      exact ha
    rw [this]
    exact go a done ha
  · have long := (not_congr (short_iff_reply small (by decide))).mp (fun h => h long)
    have ok := (flag_iff flag).mp ok
    have : decode r = none := by
      rw [isWord, Reply.asWord, ite_eq_left ⟨ok, by rw [reply] at long; omega⟩, ← word]
      exact Option.not_isSome_iff_eq_none.mp fun h => types.mpr h wrong
    rw [this]
    exact .refuses
  · have : ¬r.ok = true := fun ok => (flag_iff flag).mpr ok failed
    have : decode r = none := by
      rw [isWord, Reply.asWord, ite_eq_right (fun h => this h.1)]
      rfl
    rw [this]
    exact .refuses

/-- The address that a word holds. -/
def parseAddress (x : U256) : Option Address := if x.toNat < 2 ^ 160 then some (toAddressMasked x) else none

theorem parseAddress_eq {x : U256} {a : Address} (ha : parseAddress x = some a) : x = a.toU256 := by
  unfold parseAddress at ha
  by_cases h : x.toNat < 2 ^ 160
  · rw [ite_eq_left h] at ha
    rw [← Option.some.inj ha]
    refine BitVec.eq_of_toNat_eq ?_
    rw [EthLib.Base.toNat_toU256_toAddressMasked, Nat.mod_eq_of_lt h]
  · rw [ite_eq_right h] at ha
    cases ha

theorem parseAddress_some {x : U256} : x.toNat < 2 ^ 160 ↔ (parseAddress x).isSome = true := by
  unfold parseAddress
  by_cases h : x.toNat < 2 ^ 160
  · rw [ite_eq_left h]
    exact ⟨fun _ => rfl, fun _ => h⟩
  · rw [ite_eq_right h]
    exact ⟨fun h' => absurd h' h, fun h' => nomatch h'⟩

/-- The provider names an address. -/
theorem does_askProvider {input : List Piece} {j k : Nat} {next : Tree} {bytes : ByteArray} {rest : Address → Script}
    (small : Small M e) (hi : bytesOf M e input = bytes)
    (go : ∀ a done, (W.rload k (.lit 0)).eval M e = a.toU256 →
      Does K static M state substate whole e next ⟨c.w, c.logs, done⟩ (rest a)) :
    Does K static M state substate whole e
      (.call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) input j k <|
        .branch (.var j) (refuse (.bin .slt (.rsize k) (.lit 0x20)) <| need (fits (.rload k (.lit 0)) B160) next) <|
          passOn k) c (askProvider c.w bytes rest) :=
  does_ask small to_provider hi (parse := parseAddress) (fun _ => rfl) (fits_iff.trans parseAddress_some)
    fun a done ha => go a done (parseAddress_eq ha)

/-- A contract confirms or denies something. -/
theorem does_askBool {d : W} {input : List Piece} {j k : Nat} {next : Tree} {dest : Address} {bytes : ByteArray}
    {rest : Bool → Script} (small : Small M e) (hd : toAddressMasked (d.eval M e) = dest)
    (hi : bytesOf M e input = bytes)
    (go : ∀ b done, (W.rload k (.lit 0)).eval M e = boolWord b →
      Does K static M state substate whole e next ⟨c.w, c.logs, done⟩ (rest b)) :
    Does K static M state substate whole e
      (.call .staticcall d input j k <|
        .branch (.var j) (refuse (.bin .slt (.rsize k) (.lit 0x20)) <| need (isBool (.rload k (.lit 0))) next) <|
          passOn k) c (Spec.ask c.w dest bytes Reply.asBool rest) := by
  refine does_ask small hd hi (parse := fun w => if w = 1 then some true else if w = 0 then some false else none)
    (fun _ => rfl) ?_ fun a done ha => go a done ?_
  · rw [← W.true_iff]
    generalize (W.rload k (.lit 0)) = a
    show a.eval M e = isZero (isZero (a.eval M e)) ↔ _
    generalize a.eval M e = x
    by_cases h0 : x = 0
    · subst h0; decide
    · by_cases h1 : x = 1
      · subst h1; decide
      · have : isZero (isZero x) = 1 := by
          have : isZero x = 0 := Classical.not_not.mp fun h => h0 ((isZero_ne_zero _).mp h)
          rw [this]
          rfl
        rw [this, ite_eq_right h1, ite_eq_right h0]
        exact ⟨fun h => absurd h h1, fun h => nomatch h⟩
  · split at ha
    · rename_i h
      cases ha
      exact h
    · split at ha
      · rename_i h
        cases ha
        exact h
      · cases ha

/-! ## Library calls -/

/-- A library call behind a check that the library has code. -/
theorem does_library {lib i j k n : Nat} {input : List Piece} {next : Tree} {dest : Address} {args : List Abi}
    {rest : Reply → Script} (small : Small M e) (hd : toAddressMasked (BitVec.ofNat 256 lib) = dest)
    (hi : bytesOf M e input = encodeCall n args)
    (go : ∀ (r : Reply) (done : List OutCall), r.ok = true → e.b k = r.output →
      Does K static M state substate whole e next ⟨r.world, c.logs ++ r.logs, done⟩ (rest r)) :
    Does K static M state substate whole e
      (.read (.codesize (.lit lib)) i <| need (.var i) <| .call .delegatecall (.lit lib) input j k <|
        .branch (.var j) next (passOn k)) c (library c.w dest n args rest) := by
  refine .read fun h => ?_
  have h : e.w i = codeSizeWord c.w.base dest := h.trans (congrArg (codeSizeWord c.w.base) hd)
  refine .branch (fun has => ?_) fun none => ?_
  · have has : HasCode c.w.base dest := codesize_iff.mp (h ▸ has)
    refine .call (by decide) rfl hd hi (fun _ => has) fun r done flag reply => .branch (fun ok => ?_) fun failed => ?_
    · have ok := (flag_iff flag).mp ok
      rw [ite_eq_left ok]
      exact go r done ok reply
    · rw [ite_eq_right fun ok => (flag_iff flag).mpr ok failed]
      exact .reverts ((bytesOf_passOn small k).trans reply)
  · exact .noCode (by decide) fun has => codesize_iff.mpr has (h ▸ none)

/-! ## Ends -/

/-- The end of a guarded function without a result. -/
theorem does_closing {r : Reply} {done : List OutCall} (may : M.isStatic = true → static) :
    Does K static M state substate whole e (.tstore G (.lit 0) <| .stop []) ⟨r.world, c.logs ++ r.logs, done⟩
      (closing c.logs r) := by
  refine .tstore may ?_
  rw [guard_slot]
  exact .finish rfl rfl rfl

/-- The end of a guarded function that returns a word of the library. -/
theorem does_closingWith {k : Nat} {r : Reply} {done : List OutCall} (small : Small M e)
    (may : M.isStatic = true → static) (ok : r.ok = true) (reply : e.b k = r.output) :
    Does K static M state substate whole e
      (refuse (.bin .slt (.rsize k) (.lit 0x20)) <| .tstore G (.lit 0) <| .stop [.word (.rload k (.lit 0))])
      ⟨r.world, c.logs ++ r.logs, done⟩ (closingWith c.logs r) := by
  unfold closingWith Reply.asWord
  refine .branch (fun short => ?_) fun long => ?_
  · have short := (short_iff_reply small (by decide)).mp short
    rw [ite_eq_right (fun h => by rw [reply] at short; omega)]
    exact .refuses
  · have long := (not_congr (short_iff_reply small (by decide))).mp (fun h => h long)
    rw [ite_eq_left ⟨ok, by rw [reply] at long; omega⟩]
    refine .tstore may ?_
    rw [guard_slot]
    refine .finish rfl rfl ?_
    show wordBytes (loadWord (e.b k) (BitVec.ofNat 256 0).toNat 32) ++ ByteArray.empty = _
    rw [reply, ByteArray.append_empty]
    rfl

end AaveV3EthereumVerify.Proofs.Pool
