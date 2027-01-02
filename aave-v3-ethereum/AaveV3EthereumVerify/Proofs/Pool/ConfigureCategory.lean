import AaveV3EthereumVerify.Proofs.Pool.AllGetters
import AaveV3EthereumVerify.Proofs.Pool.NewLabel

/-!
# F-22: `configureEModeCategory` (`AaveV3EthereumVerify.Proofs.Pool.ConfigureCategory`)

The function checks a member of the struct, writes it, and goes on to the next. Then it writes the label: one loop wipes
the words that the old label had more than the new one, and one loop copies the words of the new label.
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Base (U256 Address toAddressMasked byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.AavePoolEthImpl
open AaveV3EthereumVerify.Proofs.Sym
open AaveV3EthereumVerify.Code.AavePoolEthImpl

variable {K : SFrame → Cfg → Prop} {static : Prop} {M : Msg} {state : TransactionState} {substate : Substate}
  {whole : Script} {e : Env} {c : Cfg} {F : Facts} {w w0 : World}

/-! ## The words that the code computes -/

/-- All bits set. -/
abbrev ONES : W := .lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

theorem eval_keep {s : W} {r : Nat} (h : (s.eval M e).toNat = 8 * r) (hr : r < 32) :
    (W.un .not (.bin .shr s ONES)).eval M e = firstBytes r := by
  show ~~~(bitwiseShr (s.eval M e) (BitVec.ofNat 256 _)) = _
  unfold bitwiseShr firstBytes
  rw [ite_eq_left (by omega), h]
  rfl

theorem eval_shl {n k : Nat} {x : W} (hx : x.eval M e = natWord k) (hn : n < 256) (small : k * 2 ^ n < 2 ^ 256) :
    (W.bin .shl (.lit n) x).eval M e = natWord (k * 2 ^ n) := by
  have pos : 0 < 2 ^ n := Nat.two_pow_pos n
  have le : k ≤ k * 2 ^ n := Nat.le_mul_of_pos_right k pos
  show bitwiseShl (BitVec.ofNat 256 n) (x.eval M e) = _
  unfold bitwiseShl
  rw [ofNat_toNat (Nat.lt_trans hn (by decide)), ite_eq_left hn, hx]
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_shiftLeft, word_toNat (by omega), word_toNat small, Nat.shiftLeft_eq, Nat.mod_eq_of_lt small]

/-- The number of bits of the last word of a text. -/
theorem eval_rest {x : W} {k : Nat} (hx : x.eval M e = natWord k) (small : k < 2 ^ 250) :
    ((W.bin .and (.bin .shl (.lit 3) x) (.lit 0xf8)).eval M e).toNat = 8 * (k % 32) := by
  show ((W.bin .shl (.lit 3) x).eval M e &&& BitVec.ofNat 256 0xf8).toNat = _
  rw [eval_shl hx (by decide) (by omega), BitVec.toNat_and, word_toNat (by omega), ofNat_toNat (by decide)]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, show 0xf8 = 2 ^ 3 * (2 ^ 5 - 1) from rfl, Nat.testBit_two_pow_mul,
    show 8 * (k % 32) = 2 ^ 3 * (k % 2 ^ 5) from rfl, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow]
  by_cases h3 : 3 ≤ i <;> by_cases h5 : i - 3 < 5 <;> simp [h3, h5]

/-! ## The text in the calldata -/

/-- The calldata holds the text from the byte `p` on. -/
structure TextAt (data : ByteArray) (p : Nat) (text : ByteArray) : Prop where
  fits : p + text.size < 2 ^ 250
  content : bufferBytes data p text.size = text

theorem TextAt.byte {data text : ByteArray} {p i : Nat} (at_ : TextAt data p text) (h : i < text.size) :
    byteAtOrZero data (p + i) = byteAtOrZero text i := by
  have := byteAtOrZero_bufferBytes data p text.size i
  rw [at_.content, ite_eq_left h] at this
  exact this.symm

/-- A whole word of the text. -/
theorem TextAt.word {text : ByteArray} {p i : Nat} {x : W} (at_ : TextAt M.calldata p text)
    (hx : x.eval M e = natWord (p + 32 * i)) (h : 32 * (i + 1) ≤ text.size) :
    (W.cdload x).eval M e = loadWord text (32 * i) 32 := by
  have fits := at_.fits
  show loadWord M.calldata (x.eval M e).toNat 32 = _
  rw [hx, word_toNat (by omega)]
  have all : firstBytes 32 = BitVec.allOnes 256 := by decide
  have := cut_word (data := M.calldata) (text := text) (p := p + 32 * i) (q := 32 * i) (r := 32) (Nat.le_refl _)
    (fun j hj => by rw [Nat.add_assoc]; exact at_.byte (by omega)) (fun j h h' => absurd h' (by omega))
  rw [all, BitVec.and_allOnes] at this
  exact this

/-- The last word of the text, when only some of its bytes belong to it. -/
theorem TextAt.part {text : ByteArray} {p i r : Nat} {x : W} (at_ : TextAt M.calldata p text)
    (hx : x.eval M e = natWord (p + 32 * i)) (hr : r ≤ 32) (h : 32 * i + r = text.size) :
    (W.cdload x).eval M e &&& firstBytes r = loadWord text (32 * i) 32 := by
  have fits := at_.fits
  show loadWord M.calldata (x.eval M e).toNat 32 &&& _ = _
  rw [hx, word_toNat (by omega)]
  exact cut_word hr (fun j hj => by rw [Nat.add_assoc]; exact at_.byte (by omega))
    fun j h h' => EthLib.Base.byteAtOrZero_of_size_le (by omega)

/-! ## What the loops keep -/

namespace Job

variable {j : Job}

/-- What holds at the two loops. At the first one, the words of the old label from `i` on are still to be wiped. At the
second one, `i` words of the new label are there. -/
def Inv (j : Job) (w0 : World) (M : Msg) (state : TransactionState) (substate : Substate) (whole : Script) :
    Nat → List U256 → Cfg → Prop
  | 0, l, c => c.logs = #[] ∧ Left M state substate whole c.done (j.target w0) ∧ j.Writing w0 0 c.w ∧
      ∃ i p, TextAt M.calldata p j.new ∧ chunks j.new ≤ i ∧ i < 2 ^ 60 ∧
        l[0]? = some (chunkSlot j.slot i) ∧ l[1]? = some (chunkSlot j.slot (chunks j.old)) ∧ l[6]? = some j.slot ∧
        l[7]? = some (natWord p) ∧ l[8]? = some (natWord j.new.size)
  | 1, l, c => c.logs = #[] ∧ Left M state substate whole c.done (j.target w0) ∧
      ∃ i p, TextAt M.calldata p j.new ∧ 32 ≤ j.new.size ∧ 32 * i ≤ j.new.size ∧ j.Writing w0 i c.w ∧
        l[0]? = some (natWord (32 * i)) ∧ l[1]? = some (chunkSlot j.slot i) ∧
        l[2]? = some (natWord (j.new.size / 32 * 32)) ∧ l[4]? = some (natWord (32 * i)) ∧ l[5]? = some j.slot ∧
        l[6]? = some (natWord p) ∧ l[7]? = some (natWord j.new.size)
  | _, _, _ => False

/-- The function does its job from the tree `t` on. -/
abbrev Goes (j : Job) (w0 : World) (static : Prop) (M : Msg) (state : TransactionState) (substate : Substate)
    (whole : Script) (e : Env) (t : Tree) (c : Cfg) : Prop :=
  Does (fun s c => j.Inv w0 M state substate whole s.pc (s.stack.map (W.eval M e)) c) static M state substate whole e t c
    (j.target w0)

/-! ## The end -/

/-- The word in the slot of a label of 32 bytes or more. -/
theorem long_head {len : W} (hlen : len.eval M e = natWord j.new.size) (long : 32 ≤ j.new.size)
    (small : j.new.size < 2 ^ 64) : (plus 1 (.bin .shl (.lit 1) len)).eval M e = stringWord j.new := by
  rw [eval_add eval_lit (eval_shl hlen (by decide) (by omega))]
  unfold stringWord
  rw [ite_eq_right (by omega)]
  congr 1
  omega

/-- The word in the slot of a shorter label. -/
theorem short_head {len x : W} (hlen : len.eval M e = natWord j.new.size) (short : j.new.size < 32)
    (cut : x.eval M e &&& firstBytes j.new.size = loadWord j.new 0 32) :
    (W.bin .or (.bin .shl (.lit 1) len) (.bin .and (.un .not (.bin .shr (.bin .shl (.lit 3) len) ONES)) x)).eval M e =
      stringWord j.new := by
  have bits : ((W.bin .shl (.lit 3) len).eval M e).toNat = 8 * j.new.size := by
    rw [eval_shl hlen (by decide) (by omega), word_toNat (by omega)]
    omega
  show (W.bin .shl (.lit 1) len).eval M e ||| ((W.un .not (.bin .shr (.bin .shl (.lit 3) len) ONES)).eval M e &&&
    x.eval M e) = _
  rw [eval_keep bits short, BitVec.and_comm, cut, eval_shl hlen (by decide) (by omega), BitVec.or_comm]
  unfold stringWord
  rw [ite_eq_left short, show j.new.size * 2 ^ 1 = 2 * j.new.size by omega]

/-- The last writes. -/
theorem ends (fine : j.Fine) (may : M.isStatic = true → static) {slot v : W} (hs : slot.eval M e = j.slot)
    (hv : v.eval M e = stringWord j.new) (writing : j.Writing w0 (chunks j.new) c.w) (logs : c.logs = #[]) :
    j.Goes w0 static M state substate whole e (.sstore slot v <| .tstore G (.lit 0) <| .stop []) c := by
  refine .sstore may <| .tstore may <| .finishIn ?_ logs rfl
  rw [guard_slot, hs, hv]
  exact writing.finish fine

/-- Writes the label, when the words of the old one are gone. -/
def storing (slot start len : W) (rest : List W) : Tree :=
  .branch (.bin .eq (.bin .gt len (.lit 0x1f)) (.lit 1)) (.goto 1 (.lit 0 :: .hash1 slot ::
    .bin .and len (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0) ::
    .bin .gt len (.lit 0x1f) :: .lit 0 :: slot :: start :: len :: rest)) <|
  .branch len (
    .sstore slot (.bin .or (.bin .shl (.lit 1) len) (.bin .and (.un .not (.bin .shr (.bin .shl (.lit 3) len) ONES))
      (.cdload start))) <|
    .tstore G (.lit 0) <|
    .stop []) <|
  .sstore slot (.bin .or (.bin .shl (.lit 1) len) (.bin .and (.un .not (.bin .shr (.bin .shl (.lit 3) len) ONES))
    (.lit 0))) <|
  .tstore G (.lit 0) <|
  .stop []

theorem goes_storing (fine : j.Fine) (may : M.isStatic = true → static) {slot start len : W} {rest : List W} {p : Nat}
    (text : TextAt M.calldata p j.new) (hs : slot.eval M e = j.slot) (hp : start.eval M e = natWord p)
    (hlen : len.eval M e = natWord j.new.size) (writing : j.Writing w0 0 c.w) (logs : c.logs = #[]) :
    j.Goes w0 static M state substate whole e (storing slot start len rest) c := by
  have small := fine.new
  have above : (W.bin .gt len (.lit 0x1f)).eval M e = if 31 < j.new.size then 1 else 0 := by
    show (if (BitVec.ofNat 256 0x1f).toNat < (len.eval M e).toNat then (1 : U256) else 0) = _
    rw [hlen, word_toNat (by omega), ofNat_toNat (by decide)]
  have iff : (W.bin .eq (.bin .gt len (.lit 0x1f)) (.lit 1)).eval M e ≠ 0 ↔ 31 < j.new.size := by
    rw [← W.true_iff]
    show (W.bin .gt len (.lit 0x1f)).eval M e = 1 ↔ _
    rw [above]
    by_cases h : 31 < j.new.size
    · rw [ite_eq_left h]
      exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [ite_eq_right h]
      exact ⟨fun h => absurd h (by decide), fun h' => absurd h' h⟩
  have none_left : j.new.size < 32 → chunks j.new = 0 := fun h => ite_eq_left h
  refine .branch (fun long left => ?_) fun short => .branch (fun some => ?_) fun none => ?_
  · have long := iff.mp long
    refine ⟨logs, left, 0, p, text, long, Nat.zero_le _, writing, rfl, ?_, ?_, rfl, congrArg some hs, congrArg some hp,
      congrArg some hlen⟩
    · show some (keccak (wordBytes (slot.eval M e))) = _
      rw [hs, chunk_zero]
    · show some (len.eval M e &&& BitVec.ofNat 256 _) = _
      refine congrArg some (BitVec.eq_of_toNat_eq ?_)
      rw [whole_words, hlen, word_toNat (by omega), word_toNat (by omega)]
      omega
  · have short : j.new.size < 32 := Nat.lt_of_not_le fun h => iff.mpr h short
    refine ends fine may hs (short_head hlen short ?_) (by rw [none_left short]; exact writing) logs
    exact text.part (i := 0) hp (by omega) (Nat.zero_add _)
  · have short : j.new.size < 32 := Nat.lt_of_not_le fun h => iff.mpr h short
    have zero : j.new.size = 0 := by
      have := congrArg BitVec.toNat (hlen.symm.trans none)
      rwa [word_toNat (by omega)] at this
    refine ends fine may hs (short_head hlen short ?_) (by rw [none_left short]; exact writing) logs
    rw [ByteArray.size_eq_zero_iff.mp zero]
    show (0 : U256) &&& firstBytes 0 = loadWord .empty 0 32
    decide +kernel

/-! ## The loops -/

theorem wipe_goes (fine : j.Fine) (may : M.isStatic = true → static)
    (inv : j.Inv w0 M state substate whole 0 ((⟨0x4f8c, [none, none, none, none, none, some 0x4fca, none, none, none,
      some 0x20be, none, none, none, some 0x40c, none]⟩ : Place).vars e) c) :
    configureEModeCategoryLoop0.holds (fun s c => j.Inv w0 M state substate whole s.pc (s.stack.map (W.eval M e)) c)
      (doing static M state substate whole) M substate.logs e c := by
  obtain ⟨logs, left, writing, i, p, text, le, few, h0, h1, h6, h7, h8⟩ := inv
  have w0_ : e.w 0 = chunkSlot j.slot i := Option.some.inj h0
  have w1 : e.w 1 = chunkSlot j.slot (chunks j.old) := Option.some.inj h1
  have w6 : e.w 6 = j.slot := Option.some.inj h6
  have w7 : e.w 7 = natWord p := Option.some.inj h7
  have w8 : e.w 8 = natWord j.new.size := Option.some.inj h8
  have bound := fine.few
  have room : textAt j.slot + 2 ^ 60 ≤ 2 ^ 256 := (far_apart j.id).1
  refine (?_ : j.Goes w0 static M state substate whole e (.branch (.bin .lt (.var 0) (.var 1)) (
    .sstore (.var 0) (.lit 0) <| .goto 0 [plus 1 (.var 0), .var 1, .var 2, .var 3, .var 4, .lit 0x4fca, .var 6, .var 7,
      .var 8, .lit 0x20be, .var 10, .var 11, .var 12, .lit 0x40c, .var 14]) <|
    storing (.var 6) (.var 7) (.var 8) _) c) left
  refine .branch (fun lt => .sstore may fun left => ?_) fun _ => goes_storing fine may text w6 w7 w8 writing logs
  have lt : (e.w 0).toNat < (e.w 1).toNat := (W.true_iff _).mpr lt
  rw [w0_, w1, chunk_nat (by omega), chunk_nat (by omega)] at lt
  have lt : i < chunks j.old := Nat.lt_of_add_lt_add_left lt
  refine ⟨logs, left, ?_, i + 1, p, text, by omega, by omega, ?_, congrArg some w1, congrArg some w6, congrArg some w7,
    congrArg some w8⟩
  · show j.Writing w0 0 (c.w.store (e.w 0) 0)
    rw [w0_]
    exact writing.wipe fine le lt
  · show some (BitVec.ofNat 256 1 + e.w 0) = _
    rw [w0_, chunk_next]

theorem copy_goes (fine : j.Fine) (may : M.isStatic = true → static)
    (inv : j.Inv w0 M state substate whole 1 ((⟨0x500a, [none, none, none, none, none, none, none, none, some 0x20be,
      none, none, none, some 0x40c, none]⟩ : Place).vars e) c) :
    configureEModeCategoryLoop1.holds (fun s c => j.Inv w0 M state substate whole s.pc (s.stack.map (W.eval M e)) c)
      (doing static M state substate whole) M substate.logs e c := by
  obtain ⟨logs, left, i, p, text, long, le, writing, h0, h1, h2, h4, h5, h6, h7⟩ := inv
  have small := fine.new
  have fits := text.fits
  have w0_ : (W.var 0).eval M e = natWord (32 * i) := Option.some.inj h0
  have w1 : e.w 1 = chunkSlot j.slot i := Option.some.inj h1
  have w2 : (W.var 2).eval M e = natWord (j.new.size / 32 * 32) := Option.some.inj h2
  have w4 : (W.var 4).eval M e = natWord (32 * i) := Option.some.inj h4
  have w5 : (W.var 5).eval M e = j.slot := Option.some.inj h5
  have w6 : (W.var 6).eval M e = natWord p := Option.some.inj h6
  have w7 : (W.var 7).eval M e = natWord j.new.size := Option.some.inj h7
  have all : chunks j.new = (j.new.size + 31) / 32 := ite_eq_right (by omega)
  refine (?_ : j.Goes w0 static M state substate whole e configureEModeCategoryLoop1 c) left
  refine .branch (fun lt => .sstore may fun left => ?_) fun no => .branch (fun part => .sstore may ?_) fun whole_ => ?_
  · have lt : ((W.var 0).eval M e).toNat < ((W.var 2).eval M e).toNat := (W.true_iff _).mpr lt
    rw [w0_, w2, word_toNat (by omega), word_toNat (by omega)] at lt
    have value : (W.cdload (.bin .add (.var 4) (.var 6))).eval M e = loadWord j.new (32 * i) 32 :=
      text.word (eval_as (eval_add w4 w6) (Nat.add_comm _ _)) (by omega)
    refine ⟨logs, left, i + 1, p, text, long, by omega, ?_, ?_, ?_, congrArg some w2, ?_, congrArg some w5,
      congrArg some w6, congrArg some w7⟩
    · show j.Writing w0 (i + 1) (c.w.store (e.w 1) _)
      rw [w1, value]
      exact writing.copy fine (by omega)
    · exact congrArg some (eval_as (eval_add eval_lit w0_) (by omega))
    · show some (BitVec.ofNat 256 1 + e.w 1) = _
      rw [w1, chunk_next]
    · exact congrArg some (eval_as (eval_add eval_lit w4) (by omega))
  all_goals
    have no : ¬((W.var 0).eval M e).toNat < ((W.var 2).eval M e).toNat :=
      fun h => (W.true_iff (.bin .lt (.var 0) (.var 2))).mp h no
    rw [w0_, w2, word_toNat (by omega), word_toNat (by omega)] at no
    have last : i = j.new.size / 32 := by omega
  · have part : ((W.var 2).eval M e).toNat < ((W.var 7).eval M e).toNat := (W.true_iff _).mpr part
    rw [w2, w7, word_toNat (by omega), word_toNat (by omega)] at part
    have value : (W.bin .and (.cdload (.bin .add (.var 6) (.var 4))) (.un .not (.bin .shr (.bin .and (.bin .shl
        (.lit 3) (.var 7)) (.lit 0xf8)) ONES))).eval M e = loadWord j.new (32 * i) 32 := by
      show (W.cdload (.bin .add (.var 6) (.var 4))).eval M e &&& (W.un .not (.bin .shr (.bin .and (.bin .shl
        (.lit 3) (.var 7)) (.lit 0xf8)) ONES)).eval M e = _
      rw [eval_keep (eval_rest w7 (by omega)) (by omega)]
      exact text.part (eval_add w6 w4) (by omega) (by omega)
    refine ends fine may w5 (long_head w7 long small) ?_ logs
    show j.Writing w0 (chunks j.new) (c.w.store (e.w 1) _)
    rw [w1, value, show chunks j.new = i + 1 by omega]
    exact writing.copy fine (by omega)
  · have whole_ : ¬((W.var 2).eval M e).toNat < ((W.var 7).eval M e).toNat :=
      fun h => (W.true_iff (.bin .lt (.var 2) (.var 7))).mp h whole_
    rw [w2, w7, word_toNat (by omega), word_toNat (by omega)] at whole_
    refine ends fine may w5 (long_head w7 long small) ?_ logs
    rw [show chunks j.new = i by omega]
    exact writing

end Job

/-! ## The arguments -/

theorem eval_sub {x y : W} {i k : Nat} (hx : x.eval M e = natWord i) (hy : y.eval M e = natWord k) (le : k ≤ i)
    (small : i < 2 ^ 256) : (W.bin .sub x y).eval M e = natWord (i - k) := by
  show x.eval M e - y.eval M e = _
  rw [hx, hy]
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_sub, word_toNat small, word_toNat (by omega), word_toNat (by omega)]
  omega

/-- Two positive numbers, compared as signed ones. -/
theorem slt_iff {x y : W} {i k : Nat} (hx : x.eval M e = natWord i) (hy : y.eval M e = natWord k) (hi : i < 2 ^ 255)
    (hk : k < 2 ^ 255) : (W.bin .slt x y).eval M e ≠ 0 ↔ i < k := by
  rw [← W.true_iff]
  show EthLib.Base.U256.toSigned (x.eval M e) < EthLib.Base.U256.toSigned (y.eval M e) ↔ _
  rw [hx, hy, toSigned_of_lt (by rw [word_toNat (by omega)]; exact hi), toSigned_of_lt (by rw [word_toNat (by omega)]; exact hk),
    word_toNat (by omega), word_toNat (by omega)]
  omega

theorem sgt_iff {x y : W} {i k : Nat} (hx : x.eval M e = natWord i) (hy : y.eval M e = natWord k) (hi : i < 2 ^ 255)
    (hk : k < 2 ^ 255) : (W.bin .sgt x y).eval M e ≠ 0 ↔ k < i := by
  rw [← W.true_iff]
  show EthLib.Base.U256.toSigned (y.eval M e) < EthLib.Base.U256.toSigned (x.eval M e) ↔ _
  rw [hx, hy, toSigned_of_lt (by rw [word_toNat (by omega)]; exact hk), toSigned_of_lt (by rw [word_toNat (by omega)]; exact hi),
    word_toNat (by omega), word_toNat (by omega)]
  omega

/-- A number that fits into 64 bits. -/
theorem not_wide {x : W} {k : Nat} (hx : x.eval M e = natWord k) (small : k < 2 ^ 64) :
    (W.bin .gt x (.lit 0xffffffffffffffff)).eval M e = 0 := by
  refine Classical.not_not.mp fun h => ?_
  have h : (BitVec.ofNat 256 0xffffffffffffffff).toNat < (x.eval M e).toNat := (W.true_iff _).mpr h
  rw [hx, word_toNat (by omega), ofNat_toNat (by decide)] at h
  omega

/-- The code finds these words in the struct, and the label behind it. -/
structure Struct (M : Msg) (e : Env) (j : Job) (p : Nat) : Prop where
  id : (cd 4).eval M e = numWord j.id
  near : (W.bin .gt (cd 0x24) (.lit 0xffffffffffffffff)).eval M e = 0
  long : (W.bin .slt (.bin .sub size (plus 4 (cd 0x24))) (.lit 0xa0)).eval M e = 0
  ltv : (W.cdload (plus 4 (cd 0x24))).eval M e = numWord j.ltv
  threshold : (W.cdload (plus 0x24 (cd 0x24))).eval M e = numWord j.threshold
  bonus : (W.cdload (plus 0x44 (cd 0x24))).eval M e = numWord j.bonus
  isolated : (W.cdload (plus 0x64 (cd 0x24))).eval M e = boolWord j.isolated
  inside : (W.bin .slt (.cdload (plus 0x84 (cd 0x24))) (plus
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1 (.bin .sub size (plus 4 (cd 0x24))))).eval M e ≠ 0
  length : LENGTH.eval M e = natWord j.new.size
  short : j.new.size < 2 ^ 64
  start : (plus 0x24 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24))))).eval M e = natWord p
  fits : (W.bin .sgt (plus 0x24 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24))))) (.bin .sub size LENGTH)).eval M e = 0
  text : TextAt M.calldata p j.new

theorem struct_of {j : Job} (total : M.calldata.size < 2 ^ 255)
    (wf : (PoolCall.configureEModeCategory j.id j.ltv j.threshold j.bonus j.isolated j.new).Decodes M.calldata) :
    ∃ p, Struct M e j p := by
  obtain ⟨start, atLabel, A, near, long, members, B⟩ := wf
  have a1 : (cd 0x24).eval M e = natWord start.toNat := (args_word A 1 rfl).trans (natWord_toNat start).symm
  have near' := B.near
  have short := B.short
  have fits := B.fits
  have size_ : size.eval M e = natWord M.calldata.size := rfl
  have member : ∀ (i : Nat) (v : U256) (n : Nat), [numWord j.ltv, numWord j.threshold, numWord j.bonus,
      boolWord j.isolated, atLabel][i]? = some v → n = 4 + 32 * i → i < 5 → (W.cdload (plus n (cd 0x24))).eval M e = v := by
    intro i v n hv hn hi
    rw [← members, List.getElem?_map, List.getElem?_range hi] at hv
    rw [← Option.some.inj hv]
    show loadWord M.calldata ((plus n (cd 0x24)).eval M e).toNat 32 = loadWord M.calldata (4 + start.toNat + 32 * i) 32
    rw [eval_add eval_lit a1, word_toNat (by omega), hn]
    congr 1
    omega
  have at_ : (W.cdload (plus 0x84 (cd 0x24))).eval M e = natWord atLabel.toNat :=
    (member 4 _ _ rfl rfl (by decide)).trans (natWord_toNat atLabel).symm
  have rest : (W.bin .sub size (plus 4 (cd 0x24))).eval M e = natWord (M.calldata.size - (4 + start.toNat)) :=
    eval_sub size_ (eval_add eval_lit a1) (by omega) (by omega)
  have length : LENGTH.eval M e = natWord j.new.size := by
    show loadWord M.calldata ((plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24))))).eval M e).toNat 32 = _
    rw [eval_add eval_lit (eval_add a1 at_), word_toNat (by omega), ← Nat.add_assoc]
    exact BitVec.eq_of_toNat_eq (B.count.trans (word_toNat (by omega)).symm)
  have first : (plus 0x24 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24))))).eval M e =
      natWord (4 + start.toNat + atLabel.toNat + 32) :=
    eval_as (eval_add eval_lit (eval_add a1 at_)) (by omega)
  refine ⟨4 + start.toNat + atLabel.toNat + 32, args_word A 0 rfl, not_wide a1 near, ?_, member 0 _ _ rfl rfl (by decide),
    member 1 _ _ rfl rfl (by decide), member 2 _ _ rfl rfl (by decide), member 3 _ _ rfl rfl (by decide), ?_, length, short,
    first, ?_, by omega, B.content⟩
  · exact Classical.not_not.mp fun h => by
      have := (slt_iff rest eval_lit (by omega) (by decide)).mp h
      omega
  · have less : (plus 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1
        (.bin .sub size (plus 4 (cd 0x24)))).eval M e = natWord (M.calldata.size - (4 + start.toNat) - 31) := by
      show BitVec.ofNat 256 _ + (W.bin .sub size (plus 4 (cd 0x24))).eval M e = _
      rw [rest]
      refine BitVec.eq_of_toNat_eq ?_
      rw [BitVec.toNat_add, ofNat_toNat (by decide), word_toNat (by omega), word_toNat (by omega)]
      omega
    exact (slt_iff at_ less (by omega) (by omega)).mpr (by omega)
  · have room : (W.bin .sub size LENGTH).eval M e = natWord (M.calldata.size - j.new.size) :=
      eval_sub size_ length (by omega) (by omega)
    exact Classical.not_not.mp fun h => by
      have := (sgt_iff first room (by omega) (by omega)).mp h
      omega

/-! ## From the start to the loops -/

/-- One member of the struct is written. -/
theorem does_member {i : Nat} {slot v : W} {key value : U256} {byte bytes : Nat} {next : Tree} {s : Script}
    (may : M.isStatic = true → static) (hs : slot.eval M e = key)
    (hv : e.w i = c.w.storage key → v.eval M e = setField (c.w.storage key) byte bytes value)
    (go : Does K static M state substate whole e next { c with w := c.w.storeField key byte bytes value } s) :
    Does K static M state substate whole e (.read (.sload slot) i <| .sstore slot v next) c s := by
  refine .read fun h => .sstore may ?_
  have h : e.w i = c.w.storage key := h.trans (congrArg c.w.storage hs)
  rw [hs, hv h]
  exact go

/-- The slot behind a text of `k` bytes that starts at the hash of `s`. -/
theorem eval_behind {slot len : W} {s : U256} {k : Nat} (hs : slot.eval M e = s) (hlen : len.eval M e = natWord k)
    (small : k < 2 ^ 250) :
    (W.bin .add (.hash1 slot) (.bin .shr (.lit 5) (plus 0x1f len))).eval M e = chunkSlot s ((k + 31) / 32) := by
  have count := words_nat (M := M) (e := e) (length := len) (by rw [hlen, word_toNat (by omega)]; omega)
  rw [hlen, word_toNat (by omega)] at count
  show keccak (wordBytes (slot.eval M e)) + (wordsOf len).eval M e = _
  unfold chunkSlot
  rw [hs, ← count, natWord_toNat]

/-- Where the bytes of the new label start. -/
def START : W := plus 0x24 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24))))

/-- What lies below the arguments of the function that writes the label. -/
def BELOW : List W := [.lit 0x20be, LABEL, plus 4 (cd 0x24), cd 4, .lit 0x40c, sel]

/-- From the read of the old label on. `n` is its length. -/
def labelling (n : W) : Tree :=
  .branch (.bin .gt n (.lit 0x1f)) (
    .branch (.bin .lt LENGTH (.lit 0x20))
      (.goto 0 (TEXT :: slotAfter n :: LABEL :: n :: LENGTH :: .lit 0x4fca :: LABEL :: START :: LENGTH :: BELOW)) <|
    .goto 0 (slotAfter LENGTH :: slotAfter n :: LABEL :: n :: LENGTH :: .lit 0x4fca :: LABEL :: START :: LENGTH :: BELOW)) <|
  Job.storing LABEL START LENGTH BELOW

theorem category_goes {j : Job} (fine : j.Fine) (may : M.isStatic = true → static) (small : Small M e)
    (flag : (w.transient GUARD_SLOT).toNat ≤ 1)
    (wf : (PoolCall.configureEModeCategory j.id j.ltv j.threshold j.bonus j.isolated j.new).Decodes M.calldata)
    (holds : w.HoldsString j.slot j.old) :
    Does (fun s c => j.Inv w.enter M state substate whole s.pc (s.stack.map (W.eval M e)) c) static M state substate whole e
      configureEModeCategoryTree ⟨w, #[], []⟩
      (configuring M w fun w => if j.id = 0 then .revert (some EMODE_CATEGORY_RESERVED) else j.target w) := by
  obtain ⟨p, S⟩ := struct_of (e := e) small.calldata wf
  obtain ⟨_, _, A, -⟩ := wf
  have a0 := S.id
  have f0 : (fits (cd 4) 0xff).eval M e ≠ 0 := fits_num a0
  have hF := holds_cons f0 holds_nil
  have hk : (W.hash2 (low' (cd 4) 0xff) (.lit 0x37)).eval M e = j.key := slot_number hF (b := cd 4) (by decide +kernel) a0
  have hs : (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))).eval M e = j.slot := slot_category hF a0 (by decide +kernel)
  have bit : (Pool.flag (.cdload (plus 0x64 (cd 0x24)))).eval M e = boolWord j.isolated := by
    show isZero (isZero (W.eval M e _)) = _
    rw [S.isolated, bool_word]
  refine .no (args_long A small rfl) <| .yes f0 <| .no S.near <| .no S.long <| does_configuring small may flag fun done =>
    does_nonzero a0 fun _ => .yes (fits_num S.ltv) <| does_member (c := ⟨w.enter, #[], done⟩) (byte := 0)
      (bytes := 2) (value := numWord j.ltv) may hk (fun h => ?_) <|
    .yes (fits_num S.threshold) <| does_member (byte := 2) (bytes := 2) (value := numWord j.threshold) may hk (fun h => ?_) <|
    .yes (fits_num S.bonus) <| does_member (byte := 4) (bytes := 2) (value := numWord j.bonus) may hk (fun h => ?_) <|
    .yes (isBool_bool S.isolated) <| does_member (byte := 22) (bytes := 1) (value := boolWord j.isolated) may hk
      (fun h => ?_) <|
    .yes S.inside <| .no (not_wide S.length S.short) <| .no S.fits ?_
  · rw [setField_low _ _ (m := 0xffff) (keep := BitVec.ofNat 256
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000) rfl (by decide), ← S.ltv, ← h, BitVec.or_comm,
      BitVec.and_comm (e.w 3), BitVec.and_comm _ (BitVec.ofNat 256 0xffff)]
    rfl
  · rw [setField_code _ _ (keep := BitVec.ofNat 256 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff)
      (d := 0x10000) (m := 0xffff) rfl (by decide) rfl (by decide), ← S.threshold, ← h, BitVec.mul_comm,
      BitVec.and_comm _ (BitVec.ofNat 256 0xffff)]
    rfl
  · rw [setField_code _ _ (keep := BitVec.ofNat 256 0xffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffff)
      (d := 0x100000000) (m := 0xffff) rfl (by decide) rfl (by decide), ← S.bonus, ← h, BitVec.mul_comm,
      BitVec.and_comm _ (BitVec.ofNat 256 0xffff)]
    rfl
  · rw [setField_code _ _ (keep := BitVec.ofNat 256 0xffffffffffffffffff00ffffffffffffffffffffffffffffffffffffffffffff)
      (d := 0x100000000000000000000000000000000000000000000) (m := 0xff) rfl (by decide) rfl (by decide), bool_cut, ← bit,
      ← h, BitVec.mul_comm]
    rfl
  have bound := fine.old
  have short := S.short
  have few := fine.few
  refine .read fun h => ?_
  have word : (W.var 7).eval M e = stringWord j.old := by
    rw [← holds.head, show (W.var 7).eval M e = (j.numbers w.enter).storage _ from h, hs]
    exact Job.numbers_other _ (label_slot_ne j.id)
  have writing := Job.Writing.start fine w.enter
  refine does_length (next := labelling) word (by omega) fun n hn =>
    .branch (fun long => .branch (fun fresh left => ?_) fun fresh left => ?_) fun _ =>
      Job.goes_storing (c := ⟨j.numbers w.enter, #[], done⟩) fine may S.text hs S.start S.length writing rfl
  all_goals
    have long : (BitVec.ofNat 256 0x1f).toNat < (n.eval M e).toNat := (W.true_iff _).mpr long
    rw [hn, word_toNat (by omega), ofNat_toNat (by decide)] at long
    have last : chunks j.old = (j.old.size + 31) / 32 := ite_eq_right (by omega)
  · have fresh : (LENGTH.eval M e).toNat < (BitVec.ofNat 256 0x20).toNat := (W.true_iff _).mpr fresh
    rw [S.length, word_toNat (by omega), ofNat_toNat (by decide)] at fresh
    refine ⟨rfl, left, writing, 0, p, S.text, Nat.le_of_eq (ite_eq_left fresh), by decide, ?_, ?_, congrArg some hs,
      congrArg some S.start, congrArg some S.length⟩
    · show some (keccak (wordBytes (LABEL.eval M e))) = _
      rw [show LABEL.eval M e = j.slot from hs, chunk_zero]
    · rw [last]
      exact congrArg some (eval_behind hs hn (by omega))
  · have fresh : ¬(LENGTH.eval M e).toNat < (BitVec.ofNat 256 0x20).toNat :=
      fun h => (W.true_iff (.bin .lt LENGTH (.lit 0x20))).mp h fresh
    rw [S.length, word_toNat (by omega), ofNat_toNat (by decide)] at fresh
    have here : chunks j.new = (j.new.size + 31) / 32 := ite_eq_right (by omega)
    refine ⟨rfl, left, writing, chunks j.new, p, S.text, Nat.le_refl _, by omega, ?_, ?_, congrArg some hs,
      congrArg some S.start, congrArg some S.length⟩
    · rw [here]
      exact congrArg some (eval_behind hs S.length (by omega))
    · rw [last]
      exact congrArg some (eval_behind hs hn (by omega))

/-! ## The requirement -/

/-- `configureEModeCategory` leaves the category as the model says. -/
theorem category_configured {j : Job} {M : Msg} {state entry : TransactionState} {substate entrySubstate : Substate}
    {ended : Frame} (call : CallOf CODE M) (entered : Entered Spec.F M state substate entry entrySubstate)
    (wf : WellFormed ⟨.configureEModeCategory j.id j.ltv j.threshold j.bonus j.isolated j.new, j.old⟩ M
      (.of entry M.currentTarget)) (completed : Completed M state substate ended) :
    ∃ calls, Runs M state substate entry calls ended ∧ Follows M state substate ended (poolScript
      ⟨.configureEModeCategory j.id j.ltv j.threshold j.bonus j.isolated j.new, j.old⟩ M (.of entry M.currentTarget)) calls := by
  obtain ⟨rfl, rfl⟩ := entry_eq entered wf.value
  obtain ⟨_, _, A, -⟩ := wf.decodes
  have has := has_of_args A
  have assumes : (World.of entry M.currentTarget).HoldsString j.slot j.old ∧ j.old.size < 2 ^ 32 ∧
    LabelApart j.id (max (chunks j.old) (chunks j.new)) := wf.assumes
  have fine : j.Fine := by
    obtain ⟨_, _, _, _, _, _, B⟩ := wf.decodes
    exact ⟨assumes.2.1, B.short, assumes.2.2⟩
  obtain ⟨calls, stopped, runs, sent, ends, why⟩ := outcome_of_good
    (Q := doing True M entry entrySubstate (poolScript
      ⟨.configureEModeCategory j.id j.ltv j.threshold j.bonus j.isolated j.new, j.old⟩ M (.of entry M.currentTarget)))
    call entered completed fun calls last path => good_of_fn (f := configureEModeCategoryFn) (member 26 rfl) call wf.value has
      doing_start (j.Inv (World.of entry M.currentTarget).enter M entry entrySubstate _)
      (fun e hold => category_goes fine (fun _ => trivial) (small_of call hold (by decide) (by decide)) (flag_of wf has)
        wf.decodes assumes.1 .all)
      (fun i x hx e c hold _ inv => by
        match i, hx with
        | 0, hx => cases hx; exact Job.wipe_goes fine (fun _ => trivial) inv
        | 1, hx => cases hx; exact Job.copy_goes fine (fun _ => trivial) inv) path
  exact ⟨calls, runs, follows_of_good sent ends why⟩

theorem f22_configuration : AavePoolEthImpl.f22_configuration := by
  intro request M state entry substate entrySubstate ended call entered ⟨hn, wf⟩ completed
  suffices h : ∃ calls, Runs M state substate entry calls ended ∧
      Follows M state substate ended (poolScript request M (.of entry M.currentTarget)) calls from
    let ⟨calls, runs, follows⟩ := h
    ⟨calls, runs, .inl follows⟩
  by_cases h : ∃ id ltv threshold bonus isolated label,
    request.call = .configureEModeCategory id ltv threshold bonus isolated label
  · obtain ⟨id, ltv, threshold, bonus, isolated, label, h⟩ := h
    obtain ⟨_, old⟩ := request
    cases h
    exact category_configured (j := ⟨id, ltv, threshold, bonus, isolated, old, label⟩) call entered wf completed
  · obtain ⟨f, hf, straight, serves⟩ := configuration_serves hn wf fun id ltv threshold bonus isolated label same =>
      h ⟨id, ltv, threshold, bonus, isolated, label, same⟩
    exact follows_of_serves hf straight call entered wf serves completed

end AaveV3EthereumVerify.Proofs.Pool
