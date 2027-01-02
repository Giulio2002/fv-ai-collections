import AaveV3EthereumVerify.Proofs.Pool.Mint
import AaveV3EthereumVerify.Proofs.Pool.Operations
import AaveV3EthereumVerify.Proofs.Pool.Trees.Loans
import AaveV3EthereumVerify.Proofs.Pool.Writes

/-!
# F-15: `flashLoan` (`AaveV3EthereumVerify.Proofs.Pool.Loans`)

The code copies three arrays and the `bytes` of its caller to memory, asks two questions, and then copies the arrays
once more, word by word, into the input of the library. The words that the three loops write are one list, `written`:
each array with its length in front. So every turn of each loop adds one word at the end of this list.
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
  {whole : Script} {e : Env} {c : Cfg} {F : Facts} {label : ByteArray} {w : World}

/-! ## Numbers in words -/

theorem eval_times32 {a : W} {n : Nat} (h : a.eval M e = natWord n) : (Loan.times32 a).eval M e = natWord (32 * n) := by
  show BitVec.ofNat 256 0x20 * a.eval M e = _
  rw [h]
  exact (BitVec.ofNat_mul ..).symm

theorem eval_sum {a b : W} {m n : Nat} (ha : a.eval M e = natWord m) (hb : b.eval M e = natWord n) :
    (W.bin .add a b).eval M e = natWord (m + n) := by
  show a.eval M e + b.eval M e = _
  rw [ha, hb]
  exact (BitVec.ofNat_add ..).symm

/-- The distance of two words that are `n` apart. -/
theorem toNat_apart {m n : Nat} (h : m + n < 2 ^ 256) : (natWord (m + n) - natWord m).toNat = n := by
  show (BitVec.ofNat 256 (m + n) - BitVec.ofNat 256 m).toNat = _
  rw [BitVec.toNat_sub, ofNat_toNat h, ofNat_toNat (by omega)]
  omega

/-! ## Words and bytes in memory -/

/-- All of a range that holds words. -/
theorem whole_joined {j : Nat} {n : W} {vs : List U256} (hb : e.b j = joined vs)
    (hn : n.eval M e = natWord (32 * vs.length)) (short : vs.length < 2 ^ 200) :
    bytesOf M e [Loan.whole j n] = joined vs := by
  show bufferBytes (e.b j) 0 (n.eval M e).toNat ++ ByteArray.empty = _
  rw [ByteArray.append_empty, hb, hn, show natWord (32 * vs.length) = BitVec.ofNat 256 _ from rfl, ofNat_toNat (by omega),
    ← size_joined]
  exact bufferBytes_whole _

theorem whole_word {j : Nat} {v : U256} (hb : e.b j = wordBytes v) :
    bytesOf M e [Loan.whole j (.lit 0x20)] = wordBytes v := by
  show bufferBytes (e.b j) 0 (BitVec.ofNat 256 0x20).toNat ++ ByteArray.empty = _
  rw [ByteArray.append_empty, hb, ofNat_toNat (by decide), ← size_wordBytes v]
  exact bufferBytes_whole _

theorem whole_bytes {j : Nat} {n : W} {data : ByteArray} (hb : e.b j = data) (hn : n.eval M e = natWord data.size)
    (short : data.size < 2 ^ 64) : bytesOf M e [Loan.whole j n] = data := by
  show bufferBytes (e.b j) 0 (n.eval M e).toNat ++ ByteArray.empty = _
  rw [ByteArray.append_empty, hb, hn, toNat_natWord short]
  exact bufferBytes_whole _

/-- One more word after the others. -/
theorem whole_next {j : Nat} {n a : W} {vs : List U256} {v : U256} (hb : e.b j = joined vs)
    (hn : n.eval M e = natWord (32 * vs.length)) (short : vs.length < 2 ^ 200) (ha : a.eval M e = v) :
    bytesOf M e [Loan.whole j n, .word a] = joined (vs ++ [v]) := by
  rw [joined_append, ← whole_joined hb hn short, ← ha]
  exact congrArg (· ++ (wordBytes (a.eval M e) ++ ByteArray.empty)) ByteArray.append_empty.symm

/-- The word number `k` of a range that holds words. -/
theorem word_of_joined {j k : Nat} {a : W} {vs : List U256} (hb : e.b j = joined vs) (ha : (a.eval M e).toNat = 32 * k)
    (hk : k < vs.length) : (W.rload j a).eval M e = vs[k] := by
  show loadWord (e.b j) (a.eval M e).toNat 32 = _
  have split : vs = vs.take k ++ vs[k] :: vs.drop (k + 1) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  have bytes : joined vs = joined (vs.take k) ++ (wordBytes vs[k] ++ joined (vs.drop (k + 1))) :=
    (congrArg joined split).trans (joined_append _ _)
  rw [hb, ha, bytes]
  exact loadWord_at (by rw [size_joined, List.length_take_of_le (Nat.le_of_lt hk)])

theorem take_next {vs : List U256} {k : Nat} (hk : k < vs.length) : vs.take (k + 1) = vs.take k ++ [vs[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  rfl

/-- The elements of an array, as the code copies them from the calldata. -/
theorem array_joined {values : List U256} {at_ : U256} (B : ArrayAt M.calldata 4 at_ values) :
    bufferBytes M.calldata (4 + at_.toNat + 32) (32 * values.length) = joined values := by
  have each := B.each
  generalize 4 + at_.toNat + 32 = s at each
  clear B
  induction values generalizing s with
  | nil =>
    refine EthLib.Base.eq_of_byteAtOrZero (size_bufferBytes ..) fun i => ?_
    rw [byteAtOrZero_bufferBytes, ite_eq_right (by show ¬i < 32 * 0; omega)]
    rfl
  | cons v vs ih =>
    have first : loadWord M.calldata (s + 32 * 0) 32 = v := each 0 (Nat.zero_lt_succ _)
    have rest := ih (s + 32) fun i hi => by
      have := each (i + 1) (Nat.succ_lt_succ hi)
      rwa [show s + 32 * (i + 1) = s + 32 + 32 * i by omega] at this
    show _ = wordBytes v ++ joined vs
    rw [← rest, ← first, Logic.wordBytes_loadWord_eq_bufferBytes]
    refine EthLib.Base.eq_of_byteAtOrZero ?_ fun i => ?_
    · rw [ByteArray.size_append, size_bufferBytes, size_bufferBytes, size_bufferBytes, List.length_cons]
      omega
    · rw [EthLib.Base.byteAtOrZero_append, size_bufferBytes, byteAtOrZero_bufferBytes, byteAtOrZero_bufferBytes,
        byteAtOrZero_bufferBytes, List.length_cons]
      by_cases h : i < 32
      · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_left h, Nat.mul_zero, Nat.add_zero]
      · rw [ite_eq_right h, show s + 32 + (i - 32) = s + i by omega]
        by_cases h' : i < 32 * (vs.length + 1)
        · rw [ite_eq_left h', ite_eq_left (by omega)]
        · rw [ite_eq_right h', ite_eq_right (by omega)]

/-- Zeros after some data, up to a whole number of words. -/
theorem padded_zeros {data : ByteArray} {j : Nat} {n : W} (hb : e.b j = data) (hn : n.eval M e = natWord data.size)
    (short : data.size < 2 ^ 64) :
    bytesOf M e [Loan.whole j n, .zeros (.bin .sub (.bin .and (plus 0x1f n) (.lit
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) n)] = padded data := by
  have hn' : (n.eval M e).toNat = data.size := by rw [hn]; exact toNat_natWord short
  have up := W.ceiled_spec (M := M) (e := e) (w := .bin .and (plus 0x1f n) (.lit
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) (n := n) rfl (by rw [hn']; unfold P; omega)
  rw [hn'] at up
  have rest : ((W.bin .sub (.bin .and (plus 0x1f n) (.lit
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) n).eval M e).toNat =
      (data.size + 31) / 32 * 32 - data.size := by
    show (W.eval M e (.bin .and _ _) - n.eval M e).toNat = _
    rw [BitVec.toNat_sub, up, hn']
    omega
  show bufferBytes (e.b j) 0 (n.eval M e).toNat ++ (bufferBytes .empty 0 _ ++ ByteArray.empty) = bufferBytes data 0 _
  rw [hb, hn', rest, bufferBytes_whole, ByteArray.append_empty]
  refine EthLib.Base.eq_of_byteAtOrZero ?_ fun i => ?_
  · rw [ByteArray.size_append, size_bufferBytes, size_bufferBytes]
    omega
  · rw [EthLib.Base.byteAtOrZero_append, byteAtOrZero_bufferBytes, byteAtOrZero_bufferBytes, Nat.zero_add, Nat.zero_add]
    by_cases h : i < data.size
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, EthLib.Base.byteAtOrZero_of_size_le (by omega : data.size ≤ i)]
      split <;> split <;> rfl

/-! ## The loops -/

/-- The arguments of `flashLoan`. In the calldata the assets are any words, `raw`. The code goes on with `assets`, these
words cut to 20 bytes. -/
structure Order where
  receiver : Address
  raw : List U256
  assets : List U256
  amounts : List U256
  modes : List U256
  onBehalfOf : Address
  params : ByteArray
  referral : BitVec 16

namespace Order

variable {q : Order} {waived : Bool}

/-- What is known about the arguments of a well-formed call. -/
structure Fine (q : Order) : Prop where
  assets : q.assets.length < 2 ^ 64
  amounts : q.amounts.length < 2 ^ 64
  modes : q.modes.length < 2 ^ 64
  params : q.params.size < 2 ^ 64
  cut : q.assets = q.raw.map fun v => (toAddressMasked v).toU256

theorem Fine.length (fine : q.Fine) : q.raw.length = q.assets.length := by rw [fine.cut, List.length_map]

/-- The words that the loops have written, after `k` turns of the first, the second and the third loop. -/
def first (q : Order) (k : Nat) : List U256 := natWord q.assets.length :: q.assets.take k
def second (q : Order) (k : Nat) : List U256 :=
  q.first q.assets.length ++ natWord q.amounts.length :: q.amounts.take k
def third (q : Order) (k : Nat) : List U256 := q.second q.amounts.length ++ natWord q.modes.length :: q.modes.take k

theorem length_first {k : Nat} (h : k ≤ q.assets.length) : (q.first k).length = 1 + k := by
  show (q.assets.take k).length + 1 = _
  rw [List.length_take_of_le h, Nat.add_comm]

theorem length_second {k : Nat} (h : k ≤ q.amounts.length) :
    (q.second k).length = 2 + q.assets.length + k := by
  show (q.first q.assets.length ++ natWord q.amounts.length :: q.amounts.take k).length = _
  rw [List.length_append, length_first (Nat.le_refl _), List.length_cons, List.length_take_of_le h]
  omega

theorem length_third {k : Nat} (h : k ≤ q.modes.length) :
    (q.third k).length = 3 + q.assets.length + q.amounts.length + k := by
  show (q.second q.amounts.length ++ natWord q.modes.length :: q.modes.take k).length = _
  rw [List.length_append, length_second (Nat.le_refl _), List.length_cons, List.length_take_of_le h]
  omega

/-- The arguments of the library. -/
def args (q : Order) (M : Msg) (w : World) (waived : Bool) : List Abi :=
  words [RESERVES, RESERVES_LIST, EMODE_CATEGORIES, userConfigSlot q.onBehalfOf] ++
    [.struct [.word M.caller.toU256, .word q.receiver.toU256, .list (words q.assets), .list (words q.amounts),
      .list (words q.modes), .word STRATEGY.toU256, .word q.onBehalfOf.toU256, .bytes q.params,
      .word (numWord q.referral), .word w.premium, .word PROVIDER.toU256, .word M.currentTarget.toU256,
      .word (boolWord waived)]]

/-- What is left to do after the two questions. -/
def last (q : Order) (M : Msg) (w : World) (waived : Bool) : Script :=
  library w FLASH_LOAN_LOGIC 0x2e7263ea (q.args M w waived) fun r => .finish r.world r.logs .empty

/-- What the three loops share. The words below the loop on the stack are at the places of the first loop, or `i` further
down. The loops have written the words `ws`, and the call of the library is still to come. -/
structure Between (q : Order) (M : Msg) (state : TransactionState) (substate : Substate) (whole : Script) (w : World)
    (waived : Bool) (i : Nat) (v : Nat → U256) (ws : List U256) (c : Cfg) : Prop where
  slot : v (11 + i) = userConfigSlot q.onBehalfOf
  params : v (20 + i) = natWord q.params.size
  modes : v (23 + i) = natWord q.modes.length
  amounts : v (25 + i) = natWord q.amounts.length
  assets : v (27 + i) = natWord q.assets.length
  written : natWord 0x20 + v (33 + i) = natWord (32 * ws.length)
  world : c.w = w
  logs : c.logs = #[]
  left : Left M state substate whole c.done (q.last M w waived)

/-- The value of variable `j`, from a list of them. -/
abbrev at_ (l : List U256) (j : Nat) : U256 := l.getD j 0

theorem at_vars {h : Point} {j : Nat} (hj : j < h.count) : at_ (h.vars e) j = e.w j := by
  show (((List.range h.count).map e.w)).getD j 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

namespace Between

variable {i : Nat} {v : Nat → U256} {ws : List U256}

theorem vars {h : Point} (b : q.Between M state substate whole w waived i (at_ (h.vars e)) ws c)
    (hc : 33 + i < h.count) : q.Between M state substate whole w waived i e.w ws c where
  slot := (at_vars (by omega)).symm.trans b.slot
  params := (at_vars (by omega)).symm.trans b.params
  modes := (at_vars (by omega)).symm.trans b.modes
  amounts := (at_vars (by omega)).symm.trans b.amounts
  assets := (at_vars (by omega)).symm.trans b.assets
  written := (congrArg (natWord 0x20 + ·) (at_vars (by omega))).symm.trans b.written
  world := b.world
  logs := b.logs
  left := b.left

/-- One more word is written. -/
theorem next (b : q.Between M state substate whole w waived i v ws c) {v' : Nat → U256} {i' : Nat} (x : U256)
    (slot : v' (11 + i') = v (11 + i)) (params : v' (20 + i') = v (20 + i)) (modes : v' (23 + i') = v (23 + i))
    (amounts : v' (25 + i') = v (25 + i)) (assets : v' (27 + i') = v (27 + i))
    (written : v' (33 + i') = natWord 0x20 + v (33 + i)) :
    q.Between M state substate whole w waived i' v' (ws ++ [x]) c where
  slot := slot.trans b.slot
  params := params.trans b.params
  modes := modes.trans b.modes
  amounts := amounts.trans b.amounts
  assets := assets.trans b.assets
  written := by
    rw [written, b.written, List.length_append]
    refine (BitVec.ofNat_add ..).symm.trans (congrArg (BitVec.ofNat 256) ?_)
    show 0x20 + 32 * ws.length = 32 * (ws.length + 1)
    omega
  world := b.world
  logs := b.logs
  left := b.left

/-- The offset of the array that comes next, which the code keeps in the input. -/
theorem offset (b : q.Between M state substate whole w waived i e.w ws c) :
    (plus 0x1c0 (.var (33 + i))).eval M e = natWord (0x1a0 + 32 * ws.length) := by
  show BitVec.ofNat 256 0x1c0 + e.w (33 + i) = _
  refine Eq.trans ?_ (BitVec.ofNat_add ..).symm
  rw [show BitVec.ofNat 256 (32 * ws.length) = natWord (32 * ws.length) from rfl, ← b.written, ← BitVec.add_assoc]
  rfl

/-- The sizes of the three arrays. -/
theorem bytes1 (b : q.Between M state substate whole w waived i e.w ws c) :
    (Loan.n1 i).eval M e = natWord (32 * q.assets.length) := eval_times32 (a := .var (27 + i)) b.assets

theorem bytes2 (b : q.Between M state substate whole w waived i e.w ws c) :
    (Loan.n2 i).eval M e = natWord (32 * q.amounts.length) := eval_times32 (a := .var (25 + i)) b.amounts

theorem bytes3 (b : q.Between M state substate whole w waived i e.w ws c) :
    (Loan.n3 i).eval M e = natWord (32 * q.modes.length) := eval_times32 (a := .var (23 + i)) b.modes

/-- The size of the `bytes`. -/
theorem bytes4 (b : q.Between M state substate whole w waived i e.w ws c) :
    (W.var (20 + i)).eval M e = natWord q.params.size := b.params

end Between

/-- What holds at the three loops: how many elements are copied, and what lies in the ranges of the point. -/
def Inv (q : Order) (M : Msg) (state : TransactionState) (substate : Substate) (whole : Script) (w : World) :
    Nat → List U256 → List ByteArray → Cfg → Prop
  | 0, l, blocks, c => ∃ k waived, k ≤ q.assets.length ∧ at_ l 0 = natWord k ∧ at_ l 1 = natWord (0x240 + 32 * k) ∧
      q.Between M state substate whole w waived 0 (at_ l) (q.first k) c ∧
      blocks = [joined q.raw, joined q.amounts, joined q.modes, q.params, wordBytes w.premium,
        wordBytes (boolWord waived), joined (q.first k)]
  | 1, l, blocks, c => ∃ k waived, k ≤ q.amounts.length ∧ at_ l 0 = natWord k ∧
      at_ l 1 = natWord (0x260 + 32 * q.assets.length + 32 * k) ∧
      q.Between M state substate whole w waived 1 (at_ l) (q.second k) c ∧
      blocks = [joined q.amounts, joined q.raw, joined q.modes, q.params,
        wordBytes (natWord (0x1a0 + 32 * (q.first q.assets.length).length)), wordBytes w.premium,
        wordBytes (boolWord waived), joined (q.second k)]
  | _, l, blocks, c => ∃ k waived, k ≤ q.modes.length ∧ at_ l 0 = natWord k ∧
      at_ l 1 = natWord (0x280 + (32 * q.amounts.length + 32 * q.assets.length) + 32 * k) ∧
      q.Between M state substate whole w waived 1 (at_ l) (q.third k) c ∧
      blocks = [joined q.modes, joined q.raw, joined q.amounts, q.params,
        wordBytes (natWord (0x1a0 + 32 * (q.first q.assets.length).length)),
        wordBytes (natWord (0x1a0 + 32 * (q.second q.amounts.length).length)), wordBytes w.premium,
        wordBytes (boolWord waived), joined (q.third k)]

theorem holds_not {cond : W} (h : cond.eval M e = 0) (hF : F.Hold M e) : Facts.Hold M e ((cond, false) :: F) := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact ⟨fun h1 => absurd h h1, fun h1 => nomatch h1⟩
  · exact hF f hf

/-- The next element lies in its array. -/
theorem inArray_hold {n k len from_ : Nat} {r : W × W} (h0 : e.w 0 = natWord k) (h1 : e.w 1 = natWord (from_ + 32 * k))
    (hn : e.w n = natWord len) (ha : r.1.eval M e = natWord from_) (hm : r.2.eval M e = natWord (32 * len))
    (hk : k ≤ len) (short : len < 2 ^ 64) (near : from_ < 2 ^ 100) : (Loan.inArray n r).Hold M e := by
  have big : ∀ {x : Nat}, x < 2 ^ 200 → (natWord x).toNat = x := fun h => ofNat_toNat (by omega)
  refine holds_not ?_ (holds_not ?_ holds_nil)
  · refine ite_eq_right ?_
    show ¬(e.w 1).toNat < (r.1.eval M e).toNat
    rw [h1, ha, big (by omega), big (by omega)]
    omega
  · show (if (e.w 0).toNat < (e.w n).toNat then (1 : U256) else 0) &&&
      (if ((W.add' r.1 r.2).eval M e).toNat < ((plus 0x20 (.var 1)).eval M e).toNat then (1 : U256) else 0) = 0
    have sum : ((W.add' r.1 r.2).eval M e).toNat = from_ + 32 * len := by
      rw [W.eval_add', ha, hm]
      exact (congrArg BitVec.toNat (BitVec.ofNat_add ..).symm).trans (big (by omega))
    have next : ((plus 0x20 (.var 1)).eval M e).toNat = 0x20 + (from_ + 32 * k) :=
      toNat_plus ((congrArg BitVec.toNat h1).trans (big (by omega))) (by omega)
    rw [h0, hn, sum, next, big (by omega), big (by omega)]
    by_cases h : k < len
    · rw [ite_eq_right (by omega : ¬from_ + 32 * len < 0x20 + (from_ + 32 * k))]
      exact BitVec.and_zero
    · rw [ite_eq_right h]
      exact BitVec.zero_and

theorem gives (fine : q.Fine) : Point.Gives M Loan.points fun i l blocks _ c =>
    q.Inv M state substate whole w i l blocks c := by
  have assets := fine.assets
  have amounts := fine.amounts
  have modes := fine.modes
  intro i h hi e blocks g c inv
  match i, hi with
  | 0, hi =>
    cases hi
    obtain ⟨k, waived, hk, h0, h1, b, -⟩ := inv
    have b := b.vars (by decide)
    exact inArray_hold ((at_vars (by decide)).symm.trans h0) ((at_vars (by decide)).symm.trans h1) b.assets rfl
      b.bytes1 hk fine.assets (by decide)
  | 1, hi =>
    cases hi
    obtain ⟨k, waived, hk, h0, h1, b, -⟩ := inv
    have b := b.vars (by decide)
    exact inArray_hold ((at_vars (by decide)).symm.trans h0) ((at_vars (by decide)).symm.trans h1) b.amounts
      (eval_sum rfl b.bytes1) b.bytes2 hk fine.amounts (by omega)
  | 2, hi =>
    cases hi
    obtain ⟨k, waived, hk, h0, h1, b, -⟩ := inv
    have b := b.vars (by decide)
    exact inArray_hold ((at_vars (by decide)).symm.trans h0) ((at_vars (by decide)).symm.trans h1) b.modes
      (eval_sum rfl (eval_sum b.bytes2 b.bytes1)) b.bytes3 hk fine.modes
      (by omega)
  | _ + 3, hi => cases hi

/-! ## The turns -/

theorem first_next {k : Nat} (h : k < q.assets.length) : q.first (k + 1) = q.first k ++ [q.assets[k]] :=
  congrArg (_ :: ·) (take_next h)

theorem second_start : q.second 0 = q.first q.assets.length ++ [natWord q.amounts.length] := rfl

theorem second_next {k : Nat} (h : k < q.amounts.length) : q.second (k + 1) = q.second k ++ [q.amounts[k]] := by
  show _ ++ _ :: q.amounts.take (k + 1) = (_ ++ _ :: q.amounts.take k) ++ _
  rw [take_next h, List.append_assoc]
  rfl

theorem third_start : q.third 0 = q.second q.amounts.length ++ [natWord q.modes.length] := rfl

theorem third_next {k : Nat} (h : k < q.modes.length) : q.third (k + 1) = q.third k ++ [q.modes[k]] := by
  show _ ++ _ :: q.modes.take (k + 1) = (_ ++ _ :: q.modes.take k) ++ _
  rw [take_next h, List.append_assoc]
  rfl

theorem list_cons {α : Type} {a b : α} {as bs : List α} (h : a = b) (t : as = bs) : a :: as = b :: bs := by rw [h, t]

/-- The test of a loop. -/
theorem goes_on {n k len : Nat} (h0 : e.w 0 = natWord k) (hn : e.w n = natWord len) (hk : k ≤ len) (short : len < 2 ^ 64) :
    (W.bin .lt (.var 0) (.var n)).True M e ↔ k < len := by
  show (e.w 0).toNat < (e.w n).toNat ↔ _
  rw [h0, hn, toNat_natWord short, toNat_natWord (by omega)]

theorem count_up {k len : Nat} (h0 : e.w 0 = natWord k) (hk : k ≤ len) (short : len < 2 ^ 64) :
    (plus 1 (.var 0)).eval M e = natWord (k + 1) :=
  (congrArg (BitVec.ofNat 256 1 + ·) h0).trans (next_number (by omega))

theorem step_up {from_ k len : Nat} (h1 : e.w 1 = natWord (from_ + 32 * k)) (hk : k ≤ len) (short : len < 2 ^ 64)
    (near : from_ < 2 ^ 100) : (plus 0x20 (.var 1)).eval M e = natWord (from_ + 32 * (k + 1)) :=
  (congrArg (BitVec.ofNat 256 0x20 + ·) h1).trans (next_word (by omega))

/-- The offset of the next element in its array. -/
theorem offset_of {from_ k len : Nat} {a : W} (h1 : e.w 1 = natWord (from_ + 32 * k)) (ha : a.eval M e = natWord from_)
    (hk : k ≤ len) (short : len < 2 ^ 64) (near : from_ < 2 ^ 100) :
    ((W.bin .sub (.var 1) a).eval M e).toNat = 32 * k := by
  show (e.w 1 - a.eval M e).toNat = _
  rw [h1, ha]
  exact toNat_apart (by omega)

theorem turn1 (fine : q.Fine) {bound : Nat} (inv : q.Inv M state substate whole w 0 (Loan.point1.vars e)
    (Loan.point1.blocks e) c) : Loan.turn1.holds (fun s c => ∀ g < bound, q.Inv M state substate whole w s.pc
      (s.stack.map (W.eval M e)) (s.out.map (bytesOf M e)) c) (doing True M state substate whole) M substate.logs e c := by
  obtain ⟨k, waived, hk, h0, h1, b, blocks⟩ := inv
  have b := b.vars (by decide)
  have h0 : e.w 0 = natWord k := (at_vars (by decide)).symm.trans h0
  have h1 : e.w 1 = natWord (0x240 + 32 * k) := (at_vars (by decide)).symm.trans h1
  have blocks : [e.b 2, e.b 3, e.b 4, e.b 5, e.b 6, e.b 7, e.b 8] = _ := blocks
  simp only [List.cons.injEq, and_true] at blocks
  obtain ⟨b2, b3, b4, b5, b6, b7, b8⟩ := blocks
  have short1 := fine.assets
  have short2 := fine.amounts
  have short3 := fine.modes
  have same := fine.length
  have r2 := whole_joined (M := M) b2 (by rw [same]; exact b.bytes1) (by omega)
  have r3 := whole_joined (M := M) b3 b.bytes2 (by omega)
  have r4 := whole_joined (M := M) b4 b.bytes3 (by omega)
  have r5 := whole_bytes (M := M) b5 b.bytes4 fine.params
  have r6 := whole_word (M := M) b6
  have r7 := whole_word (M := M) b7
  have len : (q.first k).length < 2 ^ 200 := by rw [length_first hk]; omega
  refine ⟨fun more => ?_, fun last => ?_⟩
  · have more := (goes_on h0 b.assets hk short1).mp more
    have load : (W.rload 2 (plus (2 ^ 256 - 0x240) (.var 1))).eval M e = q.raw[k] := by
      refine word_of_joined b2 ?_ (same ▸ more)
      show (BitVec.ofNat 256 (2 ^ 256 - 0x240) + e.w 1).toNat = _
      rw [h1, show natWord (0x240 + 32 * k) = BitVec.ofNat 256 _ from rfl, BitVec.toNat_add, ofNat_toNat (by decide),
        ofNat_toNat (by omega)]
      omega
    have load : (low B160 (.rload 2 (plus (2 ^ 256 - 0x240) (.var 1)))).eval M e = q.assets[k] := by
      rw [cut_address', load]
      simp only [fine.cut, List.getElem_map]
    intro g _
    refine ⟨k + 1, waived, more, count_up h0 hk short1, step_up h1 hk short1 (by decide), ?_, ?_⟩
    · rw [first_next more]
      exact b.next _ rfl rfl rfl rfl rfl rfl
    · rw [first_next more]
      exact list_cons r2 <| list_cons r3 <| list_cons r4 <| list_cons r5 <| list_cons r6 <| list_cons r7 <|
        list_cons (whole_next b8 b.written len load) rfl
  · have all : k = q.assets.length := Nat.le_antisymm hk (Nat.le_of_not_lt fun h => last ((goes_on h0 b.assets hk short1).mpr h))
    subst all
    intro g _
    have at_ : (plus 0x260 (Loan.n1 0)).eval M e = natWord (0x260 + 32 * q.assets.length) := eval_sum rfl b.bytes1
    refine ⟨0, waived, Nat.zero_le _, rfl, at_, ?_, ?_⟩
    · rw [second_start]
      exact b.next _ rfl rfl rfl rfl rfl rfl
    · rw [second_start]
      refine list_cons r3 <| list_cons r2 <| list_cons r4 <| list_cons r5 <| list_cons ?_ <| list_cons r6 <| list_cons r7 <|
        list_cons (whole_next b8 b.written len b.amounts) rfl
      show wordBytes ((plus 0x1c0 (.var 33)).eval M e) ++ ByteArray.empty = _
      rw [b.offset, ByteArray.append_empty]

theorem turn2 (fine : q.Fine) {bound : Nat} (inv : q.Inv M state substate whole w 1 (Loan.point2.vars e)
    (Loan.point2.blocks e) c) : Loan.turn2.holds (fun s c => ∀ g < bound, q.Inv M state substate whole w s.pc
      (s.stack.map (W.eval M e)) (s.out.map (bytesOf M e)) c) (doing True M state substate whole) M substate.logs e c := by
  obtain ⟨k, waived, hk, h0, h1, b, blocks⟩ := inv
  have b := b.vars (by decide)
  have h0 : e.w 0 = natWord k := (at_vars (by decide)).symm.trans h0
  have h1 : e.w 1 = natWord (0x260 + 32 * q.assets.length + 32 * k) := (at_vars (by decide)).symm.trans h1
  have blocks : [e.b 2, e.b 3, e.b 4, e.b 5, e.b 6, e.b 7, e.b 8, e.b 9] = _ := blocks
  simp only [List.cons.injEq, and_true] at blocks
  obtain ⟨b2, b3, b4, b5, b6, b7, b8, b9⟩ := blocks
  have short1 := fine.assets
  have short2 := fine.amounts
  have short3 := fine.modes
  have r2 := whole_joined (M := M) b2 b.bytes2 (by omega)
  have r3 := whole_joined (M := M) b3 (by rw [fine.length]; exact b.bytes1) (by rw [fine.length]; omega)
  have r4 := whole_joined (M := M) b4 b.bytes3 (by omega)
  have r5 := whole_bytes (M := M) b5 b.bytes4 fine.params
  have r6 := whole_word (M := M) b6
  have r7 := whole_word (M := M) b7
  have r8 := whole_word (M := M) b8
  have len : (q.second k).length < 2 ^ 200 := by rw [length_second hk]; omega
  refine ⟨fun more => ?_, fun last => ?_⟩
  · have more := (goes_on h0 b.amounts hk short2).mp more
    have load : (W.rload 2 (.bin .sub (.var 1) (plus 0x260 (Loan.n1 1)))).eval M e = q.amounts[k] :=
      word_of_joined b2 (offset_of h1 (eval_sum rfl b.bytes1) hk short2 (by omega)) more
    intro g _
    refine ⟨k + 1, waived, more, count_up h0 hk short2, step_up h1 hk short2 (by omega), ?_, ?_⟩
    · rw [second_next more]
      exact b.next _ rfl rfl rfl rfl rfl rfl
    · rw [second_next more]
      exact list_cons r2 <| list_cons r3 <| list_cons r4 <| list_cons r5 <| list_cons r6 <| list_cons r7 <| list_cons r8 <|
        list_cons (whole_next b9 b.written len load) rfl
  · have all : k = q.amounts.length := Nat.le_antisymm hk (Nat.le_of_not_lt fun h => last ((goes_on h0 b.amounts hk short2).mpr h))
    subst all
    intro g _
    have at_ : (plus 0x280 (Loan.s2 1)).eval M e =
        natWord (0x280 + (32 * q.amounts.length + 32 * q.assets.length)) := eval_sum rfl (eval_sum b.bytes2 b.bytes1)
    refine ⟨0, waived, Nat.zero_le _, rfl, at_, ?_, ?_⟩
    · rw [third_start]
      exact b.next _ rfl rfl rfl rfl rfl rfl
    · rw [third_start]
      refine list_cons r4 <| list_cons r3 <| list_cons r2 <| list_cons r5 <| list_cons r6 <| list_cons ?_ <| list_cons r7 <|
        list_cons r8 <| list_cons (whole_next b9 b.written len b.modes) rfl
      show wordBytes ((plus 0x1c0 (.var 34)).eval M e) ++ ByteArray.empty = _
      rw [b.offset, ByteArray.append_empty]

/-! ## The input of the library -/

theorem heads_words : ∀ (vs : List U256) (n : Nat), Abi.heads n (words vs) = joined vs
  | [], _ => rfl
  | v :: vs, n => congrArg (wordBytes v ++ ·) (heads_words vs n)

theorem tails_words : ∀ vs : List U256, Abi.tails (words vs) = .empty
  | [] => rfl
  | _ :: vs => tails_words vs

theorem length_words (vs : List U256) : (words vs).length = vs.length := List.length_map ..

/-- All that comes after the words of the struct. -/
theorem joined_third (q : Order) : joined (q.third q.modes.length) =
    wordBytes (natWord q.assets.length) ++ (joined q.assets ++ (wordBytes (natWord q.amounts.length) ++
      (joined q.amounts ++ (wordBytes (natWord q.modes.length) ++ joined q.modes)))) := by
  unfold third second first
  rw [List.take_length, List.take_length, List.take_length, joined_append, joined_append]
  simp only [joined, ByteArray.append_assoc]

theorem encode_args (q : Order) (M : Msg) (w : World) (waived : Bool) :
    encodeCall 0x2e7263ea (q.args M w waived) = selectorBytes 0x2e7263ea ++
      (joined [RESERVES, RESERVES_LIST, EMODE_CATEGORIES, userConfigSlot q.onBehalfOf, natWord 0xa0, M.caller.toU256,
        q.receiver.toU256, natWord 0x1a0, natWord (0x1a0 + 32 * (q.first q.assets.length).length),
        natWord (0x1a0 + 32 * (q.second q.amounts.length).length), STRATEGY.toU256, q.onBehalfOf.toU256,
        natWord (0x1a0 + 32 * (q.third q.modes.length).length), numWord q.referral, w.premium, PROVIDER.toU256,
        M.currentTarget.toU256, boolWord waived] ++
      (joined (q.third q.modes.length) ++ (wordBytes (natWord q.params.size) ++ padded q.params))) := by
  have o1 : 0x1a0 + 32 * (q.first q.assets.length).length = 32 * 13 + (32 + 32 * q.assets.length) := by
    rw [length_first (Nat.le_refl _)]; omega
  have o2 : 0x1a0 + 32 * (q.second q.amounts.length).length =
      32 * 13 + (32 + 32 * q.assets.length) + (32 + 32 * q.amounts.length) := by
    rw [length_second (Nat.le_refl _)]; omega
  have o3 : 0x1a0 + 32 * (q.third q.modes.length).length =
      32 * 13 + (32 + 32 * q.assets.length) + (32 + 32 * q.amounts.length) + (32 + 32 * q.modes.length) := by
    rw [length_third (Nat.le_refl _)]; omega
  rw [joined_third, o1, o2, o3]
  show encodeCall 0x2e7263ea [.word RESERVES, .word RESERVES_LIST, .word EMODE_CATEGORIES,
    .word (userConfigSlot q.onBehalfOf), .struct [.word M.caller.toU256, .word q.receiver.toU256, .list (words q.assets),
      .list (words q.amounts), .list (words q.modes), .word STRATEGY.toU256, .word q.onBehalfOf.toU256, .bytes q.params,
      .word (numWord q.referral), .word w.premium, .word PROVIDER.toU256, .word M.currentTarget.toU256,
      .word (boolWord waived)]] = _
  simp only [encodeCall, encodeArgs, Abi.encode, Abi.heads, Abi.tails, heads_words, tails_words, length_words, joined,
    List.length_cons, List.length_nil, ByteArray.size_append, size_wordBytes, size_joined, ByteArray.append_assoc,
    ByteArray.append_empty]

/-- One more word in front of an input. -/
theorem piece_cons {p : Piece} {ps : List Piece} {v : U256} {vs : List U256} {rest : ByteArray}
    (h : p.bytes M e = wordBytes v) (t : bytesOf M e ps = joined vs ++ rest) :
    bytesOf M e (p :: ps) = joined (v :: vs) ++ rest := by
  show p.bytes M e ++ bytesOf M e ps = (wordBytes v ++ joined vs) ++ rest
  rw [h, t, ByteArray.append_assoc]

theorem word_cons {a : W} {ps : List Piece} {v : U256} {vs : List U256} {rest : ByteArray} (h : a.eval M e = v)
    (t : bytesOf M e ps = joined vs ++ rest) : bytesOf M e (.word a :: ps) = joined (v :: vs) ++ rest :=
  piece_cons (congrArg wordBytes h) t

theorem bytes_of_one {p : Piece} {b : ByteArray} (h : bytesOf M e [p] = b) : p.bytes M e = b :=
  ByteArray.append_empty.symm.trans h

theorem val_provider : (W.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e).eval M e = PROVIDER.toU256 := by
  show BitVec.ofNat 256 0x2f39d218133afab8f2b819b1066c7e434ad94e9e = _
  decide

/-- An address stays as it is when it is masked. -/
theorem val_masked {a : W} {x : Address} (h : a.eval M e = x.toU256) : (low B160 a).eval M e = x.toU256 := by
  show BitVec.ofNat 256 B160 &&& a.eval M e = _
  rw [h, BitVec.and_comm, mask_address]

theorem val_masked' {a : W} {x : Address} (h : a.eval M e = x.toU256) : (low' a B160).eval M e = x.toU256 := by
  show a.eval M e &&& BitVec.ofNat 256 B160 = _
  rw [h, mask_address]

/-- And so does a `uint16`. -/
theorem val_referral {a : W} {x : BitVec 16} (h : a.eval M e = numWord x) :
    (low 0xffff (low' a 0xffff)).eval M e = numWord x := by
  show BitVec.ofNat 256 0xffff &&& (a.eval M e &&& BitVec.ofNat 256 0xffff) = _
  have same := mask_num (n := 16) (m := 0xffff) (by decide) (by decide) x
  rw [h, same, BitVec.and_comm, same]

theorem val_answer {a : W} {b : Bool} (h : a.eval M e = boolWord b) : (flag a).eval M e = boolWord b := by
  show isZero (isZero (a.eval M e)) = _
  rw [h]
  cases b <;> decide

/-- A whole range of one word, as a word. -/
theorem val_first {j : Nat} {v : U256} (h : e.b j = wordBytes v) : (W.rload j (.lit 0)).eval M e = v := by
  show loadWord (e.b j) 0 32 = v
  rw [h]
  exact Logic.loadWord_wordBytes v

/-- The input of the library is the encoding of the model. -/
theorem input_is (fine : q.Fine) {at1 at2 at3 at4 : U256}
    (A : Args M.calldata 0xab9c4b5d [q.receiver.toU256, at1, at2, at3, q.onBehalfOf.toU256, at4, numWord q.referral])
    (b : q.Between M state substate whole w waived 1 e.w (q.third q.modes.length) c) (b5 : e.b 5 = q.params)
    (b6 : e.b 6 = wordBytes (natWord (0x1a0 + 32 * (q.first q.assets.length).length)))
    (b7 : e.b 7 = wordBytes (natWord (0x1a0 + 32 * (q.second q.amounts.length).length)))
    (b8 : e.b 8 = wordBytes w.premium) (b9 : e.b 9 = wordBytes (boolWord waived))
    (b10 : e.b 10 = joined (q.third q.modes.length)) :
    bytesOf M e Loan.loanInput = encodeCall 0x2e7263ea (q.args M w waived) := by
  have a0 : (cd 4).eval M e = q.receiver.toU256 := args_word A 0 rfl
  have a4 : (cd 0x84).eval M e = q.onBehalfOf.toU256 := args_word A 4 rfl
  have a6 : (cd 0xc4).eval M e = numWord q.referral := args_word A 6 rfl
  have short1 := fine.assets
  have short2 := fine.amounts
  have short3 := fine.modes
  have len : (q.third q.modes.length).length < 2 ^ 200 := by rw [length_third (Nat.le_refl _)]; omega
  have tail : bytesOf M e [Loan.whole 10 (plus 0x20 (.var 34)), .word (.var 21), Loan.whole 5 (.var 21),
      .zeros (.bin .sub (.bin .and (plus 0x1f (.var 21))
        (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) (.var 21))] =
      joined [] ++ (joined (q.third q.modes.length) ++ (wordBytes (natWord q.params.size) ++ padded q.params)) := by
    show (Loan.whole 10 (plus 0x20 (.var 34))).bytes M e ++ (wordBytes (e.w 21) ++ bytesOf M e [_, _]) =
      ByteArray.empty ++ _
    rw [bytes_of_one (whole_joined (n := plus 0x20 (.var 34)) b10 b.written len), padded_zeros b5 b.bytes4 fine.params, ByteArray.empty_append]
    exact congrArg (fun x => joined (q.third q.modes.length) ++ (wordBytes x ++ padded q.params)) b.params
  rw [encode_args]
  show (head 0x2e7263ea).bytes M e ++ bytesOf M e Loan.loanInput.tail = _
  rw [Sym.bytes_head (by decide)]
  refine congrArg (selectorBytes 0x2e7263ea ++ ·) ?_
  exact word_cons rfl <| word_cons rfl <| word_cons rfl <| word_cons b.slot <| word_cons rfl <|
    word_cons (val_masked (val_masked rfl)) <| word_cons (val_masked (val_masked a0)) <| word_cons rfl <|
    piece_cons (bytes_of_one (whole_word b6)) <| piece_cons (bytes_of_one (whole_word b7)) <| word_cons val_strategy <|
    word_cons (val_masked (val_masked' a4)) <| word_cons b.offset <| word_cons (val_referral a6) <|
    word_cons (val_first b8) <| word_cons val_provider <| word_cons (val_masked' rfl) <|
    word_cons (val_answer (val_first b9)) tail

theorem turn3 (fine : q.Fine) {at1 at2 at3 at4 : U256} (small : Small M e)
    (A : Args M.calldata 0xab9c4b5d [q.receiver.toU256, at1, at2, at3, q.onBehalfOf.toU256, at4, numWord q.referral])
    {bound : Nat} (inv : q.Inv M state substate whole w 2 (Loan.point3.vars e) (Loan.point3.blocks e) c) :
    Loan.turn3.holds (fun s c => ∀ g < bound, q.Inv M state substate whole w s.pc
      (s.stack.map (W.eval M e)) (s.out.map (bytesOf M e)) c) (doing True M state substate whole) M substate.logs e c := by
  obtain ⟨k, waived, hk, h0, h1, b, blocks⟩ := inv
  have b := b.vars (by decide)
  have h0 : e.w 0 = natWord k := (at_vars (by decide)).symm.trans h0
  have h1 : e.w 1 = natWord (0x280 + (32 * q.amounts.length + 32 * q.assets.length) + 32 * k) :=
    (at_vars (by decide)).symm.trans h1
  have blocks : [e.b 2, e.b 3, e.b 4, e.b 5, e.b 6, e.b 7, e.b 8, e.b 9, e.b 10] = _ := blocks
  simp only [List.cons.injEq, and_true] at blocks
  obtain ⟨b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := blocks
  have short1 := fine.assets
  have short2 := fine.amounts
  have short3 := fine.modes
  refine ⟨fun more => ?_, fun last => ?_⟩
  · have more := (goes_on h0 b.modes hk short3).mp more
    have r2 := whole_joined (M := M) b2 b.bytes3 (by omega)
    have r3 := whole_joined (M := M) b3 (by rw [fine.length]; exact b.bytes1) (by rw [fine.length]; omega)
    have r4 := whole_joined (M := M) b4 b.bytes2 (by omega)
    have r5 := whole_bytes (M := M) b5 b.bytes4 fine.params
    have r6 := whole_word (M := M) b6
    have r7 := whole_word (M := M) b7
    have r8 := whole_word (M := M) b8
    have r9 := whole_word (M := M) b9
    have len : (q.third k).length < 2 ^ 200 := by rw [length_third hk]; omega
    have load : (W.rload 2 (.bin .sub (.var 1) (plus 0x280 (Loan.s2 1)))).eval M e = q.modes[k] :=
      word_of_joined b2 (offset_of h1 (eval_sum rfl (eval_sum b.bytes2 b.bytes1)) hk short3 (by omega)) more
    intro g _
    refine ⟨k + 1, waived, more, count_up h0 hk short3, step_up h1 hk short3 (by omega), ?_, ?_⟩
    · rw [third_next more]
      exact b.next _ rfl rfl rfl rfl rfl rfl
    · rw [third_next more]
      exact list_cons r2 <| list_cons r3 <| list_cons r4 <| list_cons r5 <| list_cons r6 <| list_cons r7 <| list_cons r8 <|
        list_cons r9 <| list_cons (whole_next b10 b.written len load) rfl
  · have all : k = q.modes.length := Nat.le_antisymm hk (Nat.le_of_not_lt fun h => last ((goes_on h0 b.modes hk short3).mpr h))
    subst all
    have left : Left M state substate whole c.done (library c.w FLASH_LOAN_LOGIC 0x2e7263ea (q.args M w waived)
        fun r => .finish r.world r.logs .empty) := by rw [b.world]; exact b.left
    refine does_library small (by decide) (input_is fine A b b5 b6 b7 b8 b9 b10) (fun r calls ok reply => ?_) left
    exact .finish rfl (by rw [b.logs]; exact Array.empty_append) rfl

theorem bytes_word {a : W} {v : U256} (h : a.eval M e = v) : bytesOf M e [.word a] = wordBytes v := by
  show wordBytes (a.eval M e) ++ ByteArray.empty = _
  rw [ByteArray.append_empty, h]

/-- The arrays and the `bytes`, as the decoder copies them. -/
theorem copied_array {n : Nat} {at_ : U256} {values : List U256} (B : ArrayAt M.calldata 4 at_ values)
    (ha : (cd n).eval M e = at_) (len : (Loan.count n).eval M e = natWord values.length) :
    bytesOf M e [.src .calldata (Loan.content n) (Loan.times32 (Loan.count n))] = joined values := by
  have near := B.near
  have short := B.short
  show bufferBytes M.calldata ((plus 0x24 (cd n)).eval M e).toNat ((Loan.times32 (Loan.count n)).eval M e).toNat ++
    ByteArray.empty = _
  rw [ByteArray.append_empty, toNat_plus (congrArg BitVec.toNat ha) (by omega), eval_times32 len,
    show natWord (32 * values.length) = BitVec.ofNat 256 _ from rfl, ofNat_toNat (by omega),
    show 0x24 + at_.toNat = 4 + at_.toNat + 32 by omega]
  exact array_joined B

theorem copied_bytes {n : Nat} {at_ : U256} {data : ByteArray} (B : BytesAt M.calldata 4 at_ data)
    (ha : (cd n).eval M e = at_) : bytesOf M e [.src .calldata (Loan.content n) (Loan.count n)] = data := by
  have near := B.near
  show bufferBytes M.calldata ((plus 0x24 (cd n)).eval M e).toNat ((Loan.count n).eval M e).toNat ++ ByteArray.empty = _
  rw [ByteArray.append_empty, toNat_plus (congrArg BitVec.toNat ha) (by omega), bytes_length B ha,
    toNat_natWord B.short, show 0x24 + at_.toNat = 4 + at_.toNat + 32 by omega]
  exact B.content

/-- From the start to the first loop. -/
theorem start (fine : q.Fine) {at1 at2 at3 at4 : U256} (small : Small M e)
    (A : Args M.calldata 0xab9c4b5d [q.receiver.toU256, at1, at2, at3, q.onBehalfOf.toU256, at4, numWord q.referral])
    (B1 : ArrayAt M.calldata 4 at1 q.raw) (B2 : ArrayAt M.calldata 4 at2 q.amounts)
    (B3 : ArrayAt M.calldata 4 at3 q.modes) (B4 : BytesAt M.calldata 4 at4 q.params)
    (once : (w.transient GUARD_SLOT).toNat ≤ 1) {bound : Nat} {script : Script}
    (is : script = unentered w (askProvider w GET_ACL_MANAGER fun acl =>
      ask w acl (isFlashBorrowerCall M.caller) Reply.asBool fun waived => q.last M w waived)) :
    Loan.start.holds (fun s c => ∀ g ≤ bound, q.Inv M state substate script w s.pc
      (s.stack.map (W.eval M e)) (s.out.map (bytesOf M e)) c) (doing True M state substate script) M substate.logs e
      ⟨w, #[], []⟩ := by
  have a0 : (cd 4).eval M e = q.receiver.toU256 := args_word A 0 rfl
  have a1 : (cd 0x24).eval M e = at1 := args_word A 1 rfl
  have a2 : (cd 0x44).eval M e = at2 := args_word A 2 rfl
  have a3 : (cd 0x64).eval M e = at3 := args_word A 3 rfl
  have a4 : (cd 0x84).eval M e = q.onBehalfOf.toU256 := args_word A 4 rfl
  have a5 : (cd 0xa4).eval M e = at4 := args_word A 5 rfl
  have a6 : (cd 0xc4).eval M e = numWord q.referral := args_word A 6 rfl
  have f6 : (fits (cd 0xc4) 0xffff).eval M e ≠ 0 := fits_num a6
  have big := small.calldata
  subst is
  refine (Does.no (args_long A small rfl) <| .yes (fits_address a0) <|
    .no (array_near B1 a1) <| .yes (array_start B1 a1 big) <| .no (array_short B1 a1) <| .no (array_inside B1 a1 big) <|
    .no (array_near B2 a2) <| .yes (array_start B2 a2 big) <| .no (array_short B2 a2) <| .no (array_inside B2 a2 big) <|
    .no (array_near B3 a3) <| .yes (array_start B3 a3 big) <| .no (array_short B3 a3) <| .no (array_inside B3 a3 big) <|
    .yes (fits_address a4) <|
    .no (bytes_near B4 a5) <| .yes (bytes_start B4 a5 big) <| .no (bytes_short B4 a5) <| .no (bytes_inside B4 a5 big) <|
    .yes f6 <| does_unentered once <| .read fun premium => does_askProvider small input_aclManager fun acl done ha =>
    does_askBool small (to_reply ha) input_flashBorrower fun waived done hb => ?_) .all
  intro left g _
  have premium : e.w 1 = w.storage (BitVec.ofNat 256 0x3a) := premium
  have l0 : (Loan.count 0x24).eval M e = natWord q.raw.length := array_length B1 a1
  have l1 : (Loan.count 0x24).eval M e = natWord q.assets.length := by rw [l0, fine.length]
  have l2 : (Loan.count 0x44).eval M e = natWord q.amounts.length := array_length B2 a2
  have l3 : (Loan.count 0x64).eval M e = natWord q.modes.length := array_length B3 a3
  have slot : (W.hash2 (low' (cd 0x84) B160) (.lit 0x35)).eval M e = userConfigSlot q.onBehalfOf :=
    val_slot (val_masked' a4)
  have written : natWord 0x20 + natWord 0 = natWord (32 * (q.first 0).length) := by
    rw [length_first (Nat.zero_le _)]
    decide
  refine ⟨0, waived, Nat.zero_le _, rfl, rfl, ?_, ?_⟩
  · exact ⟨slot, bytes_length B4 a5, l3, l2, l1, written, rfl, rfl, left⟩
  have premium : (low 0xffffffffffffffffffffffffffffffff (.var 1)).eval M e = w.premium := by
    refine (BitVec.and_comm ..).trans ?_
    exact val_low (n := 16) (a := .var 1) premium
  exact list_cons (copied_array B1 a1 l0) <| list_cons (copied_array B2 a2 l2) <| list_cons (copied_array B3 a3 l3) <|
    list_cons (copied_bytes B4 a5) <| list_cons (bytes_word premium) <| list_cons (bytes_word (val_answer hb)) <|
    list_cons ((bytes_word l1).trans ByteArray.append_empty.symm) rfl

end Order

/-! ## F-15 -/

/-- A call of `flashLoan` whose assets are any words does what the model says for these words, cut to 20 bytes. -/
theorem flashLoan_follows {receiver onBehalfOf : Address} {raw amounts modes : List U256} {assets : List Address}
    {params : ByteArray} {referral : BitVec 16} {entry : TransactionState} {entrySubstate : Substate} {ended : Frame}
    (call : CallOf CODE M) (entered : Entered Spec.F M state substate entry entrySubstate) (free : M.value = 0)
    (once : ((World.of entry M.currentTarget).transient GUARD_SLOT).toNat ≤ 1)
    (cut : assets = raw.map toAddressMasked)
    (decodes : FlashLoanArgs M.calldata receiver raw amounts modes onBehalfOf params referral)
    (completed : Completed M state substate ended) :
    ∃ calls, Runs M state substate entry calls ended ∧ Follows M state substate ended
      (poolScript ⟨.flashLoan receiver assets amounts modes onBehalfOf params referral, label⟩ M
        (.of entry M.currentTarget)) calls := by
  obtain ⟨rfl, rfl⟩ := entry_eq entered free
  obtain ⟨at1, at2, at3, at4, A, B1, B2, B3, B4⟩ := decodes
  have has := has_of_args A
  let q : Order := ⟨receiver, raw, assets.map Address.toU256, amounts, modes, onBehalfOf, params, referral⟩
  have fine : q.Fine := ⟨by
    show (assets.map Address.toU256).length < _
    rw [cut, List.length_map, List.length_map]
    exact B1.short, B2.short, B3.short, B4.short, by
    show assets.map Address.toU256 = _
    rw [cut, List.map_map]
    rfl⟩
  have good : ∀ calls last, Path (processRunner EthLib.Base.Fork.fusaka M.gas) (firstFrame M entry entrySubstate)
      calls last → Good anySize M (doing True M entry entrySubstate
        (poolScript ⟨.flashLoan receiver assets amounts modes onBehalfOf params referral, label⟩ M
          (.of entry M.currentTarget))) calls last := by
    intro calls last path
    refine Point.good (n := STEPS) (m := STEPS) (stops := fun s => Loan.points.any fun h => Nat.beq h.pc s.pc)
      (fits_of call) (holds_of call) (by decide) (by decide +kernel) Loan.dests (I := fun i l blocks _ c =>
        q.Inv M entry entrySubstate (poolScript ⟨.flashLoan receiver assets amounts modes onBehalfOf params referral,
          label⟩ M (.of entry M.currentTarget)) (.of entry M.currentTarget) i l blocks c)
      (Order.gives fine) (fun i h hi e c g hold _ _ inv => ?_)
      (fun e _ => known_hold (by decide) call free has) doing_start (fun e hold => ?_) path (by real_calls)
    · match i, hi with
      | 0, hi => cases hi; rw [Loan.turn1_is]; exact Order.turn1 fine inv
      | 1, hi => cases hi; rw [Loan.turn2_is]; exact Order.turn2 fine inv
      | 2, hi => cases hi; rw [Loan.turn3_is]; exact Order.turn3 fine (small_of call hold (by decide) (by decide)) A inv
      | _ + 3, hi => cases hi
    · rw [Loan.start_is]
      exact Order.start (q := q) fine (small_of call hold (by decide) (by decide)) A B1 B2 B3 B4 once rfl
  obtain ⟨calls, stopped, runs, sent, ends, why⟩ := outcome_of_good call entered completed good
  exact ⟨calls, runs, follows_of_good sent ends why⟩

/-- `flashLoan` does what the script says, whatever the gas. -/
theorem loan_follows {request : Request} {entry : TransactionState} {entrySubstate : Substate} {ended : Frame}
    (call : CallOf CODE M) (entered : Entered Spec.F M state substate entry entrySubstate) (hn : request.call.requirement = 15)
    (wf : WellFormed request M (.of entry M.currentTarget)) (completed : Completed M state substate ended) :
    ∃ calls, Runs M state substate entry calls ended ∧
      Follows M state substate ended (poolScript request M (.of entry M.currentTarget)) calls := by
  obtain ⟨request, label⟩ := request
  cases request with
  | flashLoan receiver assets amounts modes onBehalfOf params referral =>
    obtain ⟨raw, decodes, cut⟩ : ∃ raw : List U256,
        FlashLoanArgs M.calldata receiver raw amounts modes onBehalfOf params referral ∧
        assets = raw.map toAddressMasked := wf.decodes
    have has : HasSelector M.calldata 0xab9c4b5d := by
      obtain ⟨_, _, _, _, A, _⟩ := decodes
      exact has_of_args A
    exact flashLoan_follows (label := label) (assets := assets) call entered wf.value (flag_of wf has) cut
      decodes completed
  | view v => cases v <;> cases hn
  | _ => cases hn

theorem f15_flash_loan : AavePoolEthImpl.f15_flash_loan :=
  fun _ _ _ _ _ _ _ call entered ⟨hn, wf⟩ completed =>
    let ⟨calls, runs, follows⟩ := loan_follows call entered hn wf completed
    ⟨calls, runs, .inl follows⟩

end AaveV3EthereumVerify.Proofs.Pool
