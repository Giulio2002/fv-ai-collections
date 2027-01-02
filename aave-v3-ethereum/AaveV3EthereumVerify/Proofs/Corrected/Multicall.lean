import AaveV3EthereumVerify.Proofs.Corrected.Batch
import AaveV3EthereumVerify.Proofs.Corrected.Rules
import AaveV3EthereumVerify.Proofs.Pool.Cells
import AaveV3EthereumVerify.Proofs.Pool.EnoughLoans
import AaveV3EthereumVerify.Proofs.Pool.Mint
import AaveV3EthereumVerify.Spec.AavePoolEthImpl

/-!
# F-5: `multicall` (`AaveV3EthereumVerify.Proofs.Corrected.Multicall`)

The invariant says where the results lie in memory: the pointer of each one leads to its length and its bytes, or to the
zero at `0x60`, if the reply was empty. The last loop then copies them into the output, and the invariant says how far this
is done. All the rest is arithmetic with addresses.

With `b`, the invariant also counts the gas and the room that the results take. So the same proof shows that 14,500,000 gas is
enough for a batch of up to 256 small elements.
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
  {whole : Script} {e : Env} {c : Cfg} {F : Facts} {label : ByteArray} {w : World} {memory memory' : ByteArray}

namespace Batch

/-! ## The output -/

/-- The heads of these results, when the first tail is `n` bytes after them. -/
abbrev headsOf (n : Nat) (results : List ByteArray) : ByteArray := Abi.heads n (results.map .bytes)

/-- Their tails. -/
abbrev tailsOf (results : List ByteArray) : ByteArray := Abi.tails (results.map .bytes)

theorem tails_append : ∀ (xs : List ByteArray) (r : ByteArray),
    tailsOf (xs ++ [r]) = tailsOf xs ++ (wordBytes (natWord r.size) ++ padded r)
  | [], r => by
    show (wordBytes (natWord r.size) ++ padded r) ++ ByteArray.empty = ByteArray.empty ++ _
    rw [ByteArray.append_empty, ByteArray.empty_append]
  | x :: xs, r => by
    show (Abi.bytes x).encode ++ tailsOf (xs ++ [r]) = ((Abi.bytes x).encode ++ tailsOf xs) ++ _
    rw [tails_append xs r, ByteArray.append_assoc]

theorem heads_append : ∀ (xs : List ByteArray) (r : ByteArray) (n : Nat),
    headsOf n (xs ++ [r]) = headsOf n xs ++ wordBytes (natWord (n + (tailsOf xs).size))
  | [], r, n => by
    show wordBytes (natWord n) ++ ByteArray.empty = ByteArray.empty ++ wordBytes (natWord (n + 0))
    rw [ByteArray.append_empty, ByteArray.empty_append, Nat.add_zero]
  | x :: xs, r, n => by
    show wordBytes (natWord n) ++ headsOf (n + (Abi.bytes x).encode.size) (xs ++ [r]) =
      (wordBytes (natWord n) ++ headsOf (n + (Abi.bytes x).encode.size) xs) ++
        wordBytes (natWord (n + ((Abi.bytes x).encode ++ tailsOf xs).size))
    rw [heads_append xs r _, ByteArray.append_assoc, ByteArray.size_append, Nat.add_assoc]

theorem size_heads : ∀ (xs : List ByteArray) (n : Nat), (headsOf n xs).size = 32 * xs.length
  | [], _ => rfl
  | x :: xs, n => by
    show (wordBytes (natWord n) ++ headsOf (n + (Abi.bytes x).encode.size) xs).size = 32 * (xs.length + 1)
    rw [ByteArray.size_append, size_wordBytes, size_heads xs]
    omega

/-- The whole output. -/
theorem output_eq (results : List ByteArray) : encodeArgs [.list (results.map .bytes)] =
    wordBytes (natWord 0x20) ++ wordBytes (natWord results.length) ++ headsOf (32 * results.length) results ++
      tailsOf results := by
  show (wordBytes (natWord 0x20) ++ ByteArray.empty) ++ ((wordBytes (natWord (results.map Abi.bytes).length) ++
    (Abi.heads (32 * (results.map Abi.bytes).length) (results.map .bytes) ++ tailsOf results)) ++ ByteArray.empty) = _
  rw [List.length_map]
  simp only [ByteArray.append_empty, ByteArray.append_assoc]

/-- The bytes and the zeros behind them. -/
theorem padded_eq (r : ByteArray) : ∃ zeros : ByteArray, padded r = r ++ zeros ∧
    zeros.size = (r.size + 31) / 32 * 32 - r.size ∧ ∀ i, byteAtOrZero zeros i = 0 := by
  refine ⟨bufferBytes .empty 0 ((r.size + 31) / 32 * 32 - r.size), ?_, size_bufferBytes .., fun i => ?_⟩
  · refine EthLib.Base.eq_of_byteAtOrZero ?_ fun i => ?_
    · show (bufferBytes r 0 _).size = _
      rw [size_bufferBytes, ByteArray.size_append, size_bufferBytes]
      omega
    · show byteAtOrZero (bufferBytes r 0 _) i = _
      rw [EthLib.Base.byteAtOrZero_append, byteAtOrZero_bufferBytes, byteAtOrZero_bufferBytes, Nat.zero_add]
      by_cases h : i < r.size
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, EthLib.Base.byteAtOrZero_of_size_le (Nat.le_of_not_lt h)]
        split <;> split <;> rfl
  · rw [byteAtOrZero_bufferBytes]
    split <;> rfl

theorem size_padded (r : ByteArray) : (padded r).size = (r.size + 31) / 32 * 32 := by
  show (bufferBytes r 0 _).size = _
  rw [size_bufferBytes, Nat.mul_comm]

/-! ## The invariant -/

/-- The words at the start of the memory. -/
structure Low (memory : ByteArray) (free n : Nat) : Prop where
  free : Holding memory 0x40 (wordBytes (natWord free))
  zero : Holding memory 0x60 (wordBytes (natWord 0))
  context : Holding memory 0x80 (wordBytes (natWord 0))
  number : Holding memory 0xa0 (wordBytes (natWord n))

/-- The pointer at `a` leads to the result `r`, which lies between `bottom` and `top`. For an empty result, it may also lead
to the zero at `0x60`. -/
def Leads (memory : ByteArray) (bottom top a : Nat) (r : ByteArray) : Prop :=
  (Holding memory a (wordBytes (natWord 0x60)) ∧ r = .empty) ∨
    ∃ p, Holding memory a (wordBytes (natWord p)) ∧ bottom ≤ p ∧ p + 0x20 + r.size ≤ top ∧
      Holding memory p (wordBytes (natWord r.size)) ∧ Holding memory (p + 0x20) r

/-- The pointers and the results behind them stay, when nothing is written there. -/
theorem Leads.stay {bottom top top' a : Nat} {r : ByteArray} (h : Leads memory bottom top a r)
    (stay : ∀ q bs, Holding memory q bs → (q = a ∧ bs.size = 32 ∨ bottom ≤ q ∧ q + bs.size ≤ top) → Holding memory' q bs)
    (more : top ≤ top') : Leads memory' bottom top' a r := by
  rcases h with ⟨h, empty⟩ | ⟨p, h, low, high, size, bytes⟩
  · exact .inl ⟨stay _ _ h (.inl ⟨rfl, size_wordBytes _⟩), empty⟩
  · exact .inr ⟨p, stay _ _ h (.inl ⟨rfl, size_wordBytes _⟩), low, by omega,
      stay _ _ size (.inr ⟨low, by rw [size_wordBytes]; omega⟩), stay _ _ bytes (.inr ⟨by omega, high⟩)⟩

/-- The room that these bytes take in memory: each one comes with its length, and with zeros up to a whole number of words. -/
def room (l : List ByteArray) : Nat := (l.map fun x => x.size + 63).sum

theorem room_append (l : List ByteArray) (x : ByteArray) : room (l ++ [x]) = room l + (x.size + 63) := by
  unfold room
  rw [List.map_append, List.sum_append_nat]
  rfl

theorem room_eq : ∀ l : List ByteArray, room l = (l.map ByteArray.size).sum + 63 * l.length
  | [] => rfl
  | x :: l => by
    show x.size + 63 + room l = x.size + (l.map ByteArray.size).sum + 63 * (l.length + 1)
    rw [room_eq l]
    omega

theorem room_take : ∀ (l : List ByteArray) (k : Nat), room (l.take k) ≤ room l
  | [], _ => by rw [List.take_nil]
  | _ :: _, 0 => Nat.zero_le _
  | x :: l, k + 1 => Nat.add_le_add_left (room_take l k) _

theorem size_le : ∀ (l : List ByteArray) (k : Nat) (h : k < l.length), l[k].size ≤ (l.map ByteArray.size).sum
  | x :: _, 0, _ => Nat.le_add_right x.size _
  | x :: l, k + 1, h => Nat.le_trans (size_le l k (Nat.lt_of_succ_lt_succ h)) (Nat.le_add_left _ x.size)

theorem tails_le : ∀ l : List ByteArray, (tailsOf l).size ≤ room l
  | [] => Nat.le_refl _
  | x :: l => by
    show ((wordBytes (natWord x.size) ++ padded x) ++ tailsOf l).size ≤ x.size + 63 + room l
    rw [ByteArray.size_append, ByteArray.size_append, size_wordBytes, size_padded]
    have := tails_le l
    omega

/-- The batch and the replies so far are small. -/
structure Light (items : List ByteArray) (c : Cfg) : Prop where
  few : items.length ≤ 256
  bytes : (items.map ByteArray.size).sum ≤ 2 ^ 16
  replies : replies c.done ≤ 2 ^ 16

/-- With the gas counted: the code used at most `n` gas so far, and the results end at `free`. -/
structure Counted (M : Msg) (items results : List ByteArray) (free n g : Nat) (memory : ByteArray) (c : Cfg) : Prop where
  gas : SoFar M n g memory c
  space : free ≤ 192 + 32 * items.length + room (items.take results.length) + room results
  heard : (results.map ByteArray.size).sum ≤ replies c.done

variable {items : List ByteArray} {base : Nat} {b : Bool}

theorem room_items (light : Light items c) : room items ≤ 81664 := by
  have := light.few
  have := light.bytes
  rw [room_eq]
  omega

theorem Counted.results_le {results : List ByteArray} {free n g : Nat} (h : Counted M items results free n g memory c)
    (light : Light items c) (count : results.length ≤ items.length) : room results ≤ 81664 := by
  have := light.few
  have := light.replies
  have := h.heard
  rw [room_eq]
  omega

theorem Counted.free_le {results : List ByteArray} {free n g : Nat} (h : Counted M items results free n g memory c)
    (light : Light items c) (count : results.length ≤ items.length) : free ≤ 171712 := by
  have := light.few
  have := h.results_le light count
  have := room_items light
  have := room_take items results.length
  have := h.space
  omega

theorem Counted.result_le {results : List ByteArray} {free n g : Nat} (h : Counted M items results free n g memory c)
    (light : Light items c) {k : Nat} (hk : k < results.length) : results[k].size ≤ 65536 :=
  Nat.le_trans (size_le results k hk) (Nat.le_trans h.heard light.replies)

/-- One more result is there. -/
theorem Counted.next {results : List ByteArray} {reply : ByteArray} {free free' n g g' : Nat} {c' : Cfg}
    (h : Counted M items results free n g memory c) (more : results.length < items.length) (gas : SoFar M n' g' memory' c')
    (heard : replies c.done + reply.size ≤ replies c'.done)
    (top : free' ≤ free + 126 + items[results.length].size + reply.size) :
    Counted M items (results ++ [reply]) free' n' g' memory' c' := by
  have old := h.space
  refine ⟨gas, ?_, ?_⟩
  · rw [room_append, List.length_append, List.length_singleton, List.take_add_one, List.getElem?_eq_getElem more]
    show _ ≤ 192 + 32 * items.length + room (items.take results.length ++ [items[results.length]]) + _
    rw [room_append]
    omega
  · rw [List.map_append, List.sum_append_nat]
    show _ + (reply.size + 0) ≤ _
    have := h.heard
    omega

/-- After a turn, its price counts too. -/
theorem paid_next {pc n price g g' : Nat} {c' : Cfg} (after : (way b).After M pc g memory c g' memory' c')
    (is : counting.price pc = price) (counts : b = true) (paid : SoFar M n g memory c) : SoFar M (n + price) g' memory' c' := by
  subst counts is
  exact after.2 rfl _ paid

/-- What holds at the start of each turn of the three loops. The elements are `items`, and `base` is the place of the first
offset in the calldata. -/
inductive Inv (b : Bool) (M : Msg) (state : TransactionState) (substate : Substate) (whole : Script) (items : List ByteArray)
    (base : Nat) : Nat → List U256 → ByteArray → Nat → Cfg → Prop
  /-- `k` pointers are written, and `m + 1` are left. -/
  | fill {k m g : Nat} {memory : ByteArray} {c : Cfg} {name : U256} (count : k + m + 1 = items.length)
      (low : Low memory (0xc0 + 32 * items.length) items.length)
      (left : Left M state substate whole c.done (batching M.currentTarget items [] c.logs c.w))
      (paid : b = true → SoFar M (1000 + 100 * k) g memory c) :
      Inv b M state substate whole items base 0x2f33 [natWord (0xc0 + 32 * k), natWord (m + 1), natWord 0xa0, natWord 0x80,
        natWord 0x60, natWord items.length, natWord base, natWord 0x90f, name] memory g c
  /-- These results are there. -/
  | call {results : List ByteArray} {free g : Nat} {memory : ByteArray} {c : Cfg} {name : U256}
      (count : results.length ≤ items.length) (low : Low memory free items.length)
      (above : 0xc0 + 32 * items.length ≤ free) (near : free < 2 ^ 139)
      (kept : ∀ j (h : j < results.length), Leads memory (0xc0 + 32 * items.length) free (0xc0 + 32 * j) results[j])
      (left : Left M state substate whole c.done
        (batching M.currentTarget (items.drop results.length) results c.logs c.w))
      (paid : b = true →
        Counted M items results free (1000 + 100 * items.length + 28000 * results.length) g memory c) :
      Inv b M state substate whole items base 0x2f4d [natWord results.length, natWord 0x80, natWord 0xa0, natWord items.length,
        natWord base, natWord 0x90f, name] memory g c
  /-- The output starts at `out`, and `k` results are encoded. -/
  | encode {results : List ByteArray} {k out g : Nat} {memory : ByteArray} {c : Cfg} {name : U256}
      (count : k ≤ results.length) (short : results.length < 2 ^ 64)
      (free : Holding memory 0x40 (wordBytes (natWord out))) (zero : Holding memory 0x60 (wordBytes (natWord 0)))
      (above : 0xc0 + 32 * results.length ≤ out)
      (near : out + 0x40 + 32 * results.length + (tailsOf (results.take k)).size < 2 ^ 139)
      (kept : ∀ j (h : j < results.length), k ≤ j →
        Leads memory (0xc0 + 32 * results.length) out (0xc0 + 32 * j) results[j])
      (start : Holding memory out (wordBytes (natWord 0x20) ++ wordBytes (natWord results.length)))
      (heads : Holding memory (out + 0x40) (headsOf (32 * results.length) (results.take k)))
      (tails : Holding memory (out + 0x40 + 32 * results.length) (tailsOf (results.take k)))
      (left : Left M state substate whole c.done (.finish c.w c.logs (encodeArgs [.list (results.map .bytes)])))
      (paid : b = true → results.length = items.length ∧
        Counted M items results out (1000 + 100 * items.length + 28000 * (items.length + 1) + 6500 * k) g memory c) :
      Inv b M state substate whole items base 0x4921 [natWord k, natWord (0xc0 + 32 * k), natWord results.length,
        natWord (out + 0x40 + 32 * k), natWord (out + 0x40 + 32 * results.length + (tailsOf (results.take k)).size), natWord 0,
        natWord out, natWord 0xa0, natWord 0x420, name] memory g c

/-! ## The first loop -/

theorem fill_turn {k m g : Nat} {name : U256} (light : b = true → Light items c) (count : k + m + 1 = items.length)
    (short : items.length < 2 ^ 64) (low : Low memory (0xc0 + 32 * items.length) items.length)
    (size : memory.size < 2 ^ 138)
    (left : Left M state substate whole c.done (batching M.currentTarget items [] c.logs c.w))
    (paid : b = true → SoFar M (1000 + 100 * k) g memory c) :
    (way b).Goes M (doing True M state substate whole) substate.logs places STEPS
      (Inv b M state substate whole items base) 0x2f33 [natWord (0xc0 + 32 * k), natWord (m + 1), natWord 0xa0, natWord 0x80,
        natWord 0x60, natWord items.length, natWord base, natWord 0x90f, name] memory g c := by
  refine ⟨fillHead, (fun
      | 0 => natWord (32 * k) | 1 => natWord (m + 1) | 2 => natWord items.length | 3 => natWord base | 4 => name
      | 5 => natWord (0xc0 + 32 * items.length) | _ => 0),
    fun _ => .empty, ⟨rfl, by decide⟩, fun _ => Nat.zero_le _, fill_cheap b, fun e hold hw hb _ => ?_⟩
  have w0 : (W.var 0).eval M e = natWord (32 * k) := hw 0 (by decide)
  have w1 : (W.var 1).eval M e = natWord (m + 1) := hw 1 (by decide)
  have w2 : (W.var 2).eval M e = natWord items.length := hw 2 (by decide)
  have w3 : (W.var 3).eval M e = natWord base := hw 3 (by decide)
  have w4 : (W.var 4).eval M e = name := hw 4 (by decide)
  have w5 : (W.var 5).eval M e = natWord (0xc0 + 32 * items.length) := hw 5 (by decide)
  refine ⟨⟨?_, holds_notAbove w0 (by omega) (by decide) holds_nil, ?_⟩, way_more fun counts => ?_, ?_⟩
  · refine (vals_cons ?_ <| vals_cons w1 <| vals_cons eval_lit <| vals_cons eval_lit <| vals_cons eval_lit <| vals_cons w2 <|
      vals_cons w3 <| vals_cons eval_lit <| vals_cons w4 vals_nil).symm
    number
  · exact cells_cons low.number rfl (chunk_word w2) <| cells_cons low.context rfl (chunk_word rfl) <|
      cells_cons low.zero rfl (chunk_word rfl) <| cells_cons low.free rfl (chunk_word w5) cells_nil
  · have := (light counts).few
    exact holds_notAbove w0 (by omega) (by decide) holds_nil
  rw [fillTurn_is b]
  have after : ∀ memory', Mem.Is M e fillWrites memory' → memory'.size < 2 ^ 138 →
      Low memory' (0xc0 + 32 * items.length) items.length := by
    intro memory' is _
    have make := is.make (ws := [(0xc0 + 32 * k, wordBytes (natWord 0x60)), (0xa0, wordBytes (natWord items.length)),
      (0x80, wordBytes (natWord 0)), (0x60, wordBytes (natWord 0)), (0x40, wordBytes (natWord (0xc0 + 32 * items.length))),
      (0, memory)]) (.cons (by address) (chunk_word rfl) <| .cons rfl (chunk_word w2) <| .cons rfl (chunk_word rfl) <|
        .cons rfl (chunk_word rfl) <| .cons rfl (chunk_word w5) <| .cons rfl (before_bytes hb size) .nil)
    refine ⟨make.holding ?_, make.holding ?_, make.holding ?_, make.holding ?_⟩
    · exact .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .hit (make.fits (by inside))
    · exact .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .hit (make.fits (by inside))
    · exact .skip (by apart) <| .skip (by apart) <| .hit (make.fits (by inside))
    · exact .skip (by apart) <| .hit (make.fits (by inside))
  have next : (plus 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (.var 1)).eval M e = natWord m := by
    have := eval_add (x := .lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (M := M) (e := e) eval_lit w1
    refine this.trans (BitVec.eq_of_toNat_eq ?_)
    rw [word_toNat (by omega : m < 2 ^ 256)]
    show (BitVec.ofNat 256 _).toNat = m
    rw [BitVec.toNat_ofNat]
    omega
  refine (Does.branch (fun yes => ?_) fun no => ?_) left
  · intro left g' memory' after' is size'
    rw [next] at yes
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by
      have : m ≠ 0 := fun h => yes (by rw [h]; rfl)
      omega⟩
    have stack : List.map (W.eval M e) [plus 0xe0 (.var 0),
        plus 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (.var 1), .lit 0xa0, .lit 0x80, .lit 0x60,
        .var 2, .var 3, .lit 0x90f, .var 4] = [natWord (0xc0 + 32 * (k + 1)), natWord (m + 1), natWord 0xa0, natWord 0x80,
        natWord 0x60, natWord items.length, natWord base, natWord 0x90f, name] := by
      refine vals_cons ?_ <| vals_cons next <| vals_cons eval_lit <| vals_cons eval_lit <| vals_cons eval_lit <|
        vals_cons w2 <| vals_cons w3 <| vals_cons eval_lit <| vals_cons w4 vals_nil
      number
    show Inv b M state substate whole items base 0x2f33 (List.map _ _) memory' g' c
    rw [stack]
    exact .fill (by omega) (after _ is size') left
      fun counts => (paid_next (price := 100) after' rfl counts (paid counts)).le (by omega)
  · intro left g' memory' after' is size'
    show Inv b M state substate whole items base 0x2f4d (List.map _ _) memory' g' c
    rw [show List.map (W.eval M e) [.lit 0, .lit 0x80, .lit 0xa0, .var 2, .var 3, .lit 0x90f, .var 4] = [natWord 0,
      natWord 0x80, natWord 0xa0, natWord items.length, natWord base, natWord 0x90f, name] from
      vals_cons eval_lit <| vals_cons eval_lit <| vals_cons eval_lit <| vals_cons w2 <| vals_cons w3 <| vals_cons eval_lit <|
        vals_cons w4 vals_nil]
    have last : m = 0 := by
      have h : natWord m = 0 := next.symm.trans no
      have := congrArg BitVec.toNat h
      rwa [word_toNat (by omega)] at this
    exact .call (results := []) (Nat.zero_le _) (after _ is size') (Nat.le_refl _) (by omega) (fun _ h => nomatch h) left
      fun counts => ⟨(paid_next (price := 100) after' rfl counts (paid counts)).le (by show _ ≤ 1000 + 100 * items.length + 28000 * 0; omega),
        Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _), Nat.zero_le _⟩

/-! ## The second loop: the element -/

/-- What the code finds in the calldata for one element. -/
structure Found (M : Msg) (e : Env) (base o : Nat) (item : ByteArray) : Prop where
  near : o < 2 ^ 64
  short : item.size < 2 ^ 64
  fits : base + o + 32 + item.size ≤ M.calldata.size
  offset : offset.eval M e = natWord o
  length : length.eval M e = natWord item.size
  bytes : element.all M e = item

theorem found {i : Nat} {item : ByteArray} (w0 : (W.var 0).eval M e = natWord i) (w2 : (W.var 2).eval M e = natWord base)
    (B : BytesAt M.calldata base (loadWord M.calldata (base + 32 * i) 32) item) (in_ : base + 32 * i < 2 ^ 255) :
    ∃ o, Found M e base o item := by
  obtain ⟨near, short, fits, count, content⟩ := B
  generalize ho : loadWord M.calldata (base + 32 * i) 32 = word at *
  have h1 : offset.eval M e = word := by
    show loadWord M.calldata ((W.bin .add (.var 2) (.bin .mul (.lit 0x20) (.var 0))).eval M e).toNat 32 = _
    rw [show ((W.bin .add (.var 2) (.bin .mul (.lit 0x20) (.var 0))).eval M e).toNat = base + 32 * i by address]
    exact ho
  have o1 : offset.eval M e = natWord word.toNat := h1.trans (natWord_toNat word).symm
  have h2 : length.eval M e = natWord item.size := by
    show loadWord M.calldata (position.eval M e).toNat 32 = _
    rw [show (position.eval M e).toNat = base + word.toNat by address]
    exact BitVec.eq_of_toNat_eq (count.trans (toNat_natWord short).symm)
  refine ⟨word.toNat, near, short, fits, o1, h2, ?_⟩
  show bufferBytes M.calldata ((plus 0x20 position).eval M e).toNat (length.eval M e).toNat = item
  rw [show ((plus 0x20 position).eval M e).toNat = base + word.toNat + 32 by address, h2, toNat_natWord short]
  exact content

variable {o : Nat} {item : ByteArray}

theorem found_ahead (h : Found M e base o item) (w2 : (W.var 2).eval M e = natWord base) (small : M.calldata.size < 2 ^ 255) :
    (W.bin .slt offset (plus 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1
      (.bin .sub size (.var 2)))).eval M e ≠ 0 := by
  have near := h.near
  have fits := h.fits
  have rest : ((plus 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1
      (.bin .sub size (.var 2))).eval M e).toNat = M.calldata.size - base - 31 := by
    show (BitVec.ofNat 256 _ + (BitVec.ofNat 256 M.calldata.size - (W.var 2).eval M e)).toNat = _
    rw [w2, BitVec.toNat_add, BitVec.toNat_sub, ofNat_toNat (by decide), ofNat_toNat (by omega), word_toNat (by omega)]
    omega
  refine (W.true_iff _).mp ?_
  show EthLib.Base.U256.toSigned (offset.eval M e) < EthLib.Base.U256.toSigned _
  rw [toSigned_of_lt (by rw [h.offset, toNat_natWord near]; omega), toSigned_of_lt (by rw [rest]; omega), rest, h.offset,
    toNat_natWord near]
  omega

theorem found_small (h : Found M e base o item) : (W.bin .gt length (.lit 0xffffffffffffffff)).eval M e = 0 := by
  have short := h.short
  refine ite_eq_right ?_
  show ¬(BitVec.ofNat 256 0xffffffffffffffff).toNat < (length.eval M e).toNat
  rw [h.length, toNat_natWord short, ofNat_toNat (by decide)]
  omega

theorem found_inside (h : Found M e base o item) (w2 : (W.var 2).eval M e = natWord base)
    (small : M.calldata.size < 2 ^ 255) :
    (W.bin .sgt (plus 0x20 position) (.bin .sub size length)).eval M e = 0 := by
  have near := h.near
  have short := h.short
  have fits := h.fits
  have offset := h.offset
  have start : ((plus 0x20 position).eval M e).toNat = base + o + 32 := by address
  have rest : ((W.bin .sub size length).eval M e).toNat = M.calldata.size - item.size := by
    show (BitVec.ofNat 256 M.calldata.size - length.eval M e).toNat = _
    rw [h.length, BitVec.toNat_sub, ofNat_toNat (by omega), toNat_natWord short]
    omega
  refine ite_eq_right ?_
  show ¬EthLib.Base.U256.toSigned ((W.bin .sub size length).eval M e) < EthLib.Base.U256.toSigned _
  rw [toSigned_of_lt (by rw [rest]; omega), toSigned_of_lt (by rw [start]; omega), rest, start]
  omega

/-! ## The second loop: what a call leaves in memory -/

/-- The values of the variables in a turn. The free pointer is `0xe0 + 32 * i + r`. -/
structure Turn (M : Msg) (e : Env) (i n base r : Nat) (name : U256) (memory : ByteArray) : Prop where
  i : (W.var 0).eval M e = natWord i
  n : (W.var 1).eval M e = natWord n
  base : (W.var 2).eval M e = natWord base
  name : (W.var 3).eval M e = name
  r : (W.var 4).eval M e = natWord r
  before : (Chunk.data (.ret 0) (.lit 0) (.rsize 0)).all M e = memory

variable {results : List ByteArray} {r : Nat} {name : U256} {reply : ByteArray}

/-- One more result. -/
theorem kept_next {bottom top top' : Nat} (kept : ∀ j (h : j < results.length), Leads memory bottom top (0xc0 + 32 * j) results[j])
    (stay : ∀ q bs, Holding memory q bs → (0xc0 ≤ q ∧ q + bs.size ≤ 0xc0 + 32 * results.length ∨
      bottom ≤ q ∧ q + bs.size ≤ top) → Holding memory' q bs) (more : top ≤ top')
    (this : Leads memory' bottom top' (0xc0 + 32 * results.length) reply) :
    ∀ j (h : j < (results ++ [reply]).length), Leads memory' bottom top' (0xc0 + 32 * j) (results ++ [reply])[j] := by
  intro j hj
  by_cases h : j < results.length
  · rw [List.getElem_append_left h]
    exact (kept j h).stay (fun q bs holds at_ => stay q bs holds (at_.imp (by omega) id)) more
  · have : j = results.length := by rw [List.length_append, List.length_singleton] at hj; omega
    subst this
    rw [List.getElem_append_right (Nat.le_refl _)]
    simpa using this

theorem next_stack (t : Turn M e results.length items.length base r name memory) : List.map (W.eval M e)
    [plus 1 (.var 0), .lit 0x80, .lit 0xa0, .var 1, .var 2, .lit 0x90f, .var 3] = [natWord (results ++ [reply]).length,
      natWord 0x80, natWord 0xa0, natWord items.length, natWord base, natWord 0x90f, name] := by
  have i := t.i
  refine vals_cons ?_ <| vals_cons eval_lit <| vals_cons eval_lit <| vals_cons t.n <| vals_cons t.base <| vals_cons eval_lit <|
    vals_cons t.name vals_nil
  rw [List.length_append, List.length_singleton]
  number

theorem next_empty (t : Turn M e results.length items.length base r name memory) (found : Found M e base o item)
    (more : results.length < items.length) (short : items.length < 2 ^ 64)
    (low : Low memory (0xe0 + 32 * results.length + r) items.length)
    (above : 0xc0 + 32 * items.length ≤ 0xe0 + 32 * results.length + r) (near : 0xe0 + 32 * results.length + r < 2 ^ 139)
    (kept : ∀ j (h : j < results.length),
      Leads memory (0xc0 + 32 * items.length) (0xe0 + 32 * results.length + r) (0xc0 + 32 * j) results[j])
    (is : Mem.Is M e emptyWrites memory') (size' : memory'.size < 2 ^ 138) {g : Nat}
    (left : Left M state substate whole c.done
      (batching M.currentTarget (items.drop (results.length + 1)) (results ++ [.empty]) c.logs c.w))
    (paid : b = true → ∀ free, free ≤ 0xe0 + 32 * results.length + r + 126 + item.size →
      Counted M items (results ++ [.empty]) free (1000 + 100 * items.length + 28000 * (results.length + 1)) g memory' c) :
    Inv b M state substate whole items base 0x2f4d ((nextFrame emptyWrites).stack.map (W.eval M e)) memory' g c := by
  have i := t.i
  have n := t.n
  have r' := t.r
  have length := found.length
  have small := found.short
  have bytes := found.bytes
  have make := is.make (ws := [(0xc0 + 32 * results.length, wordBytes (natWord 0x60)),
    (0xe0 + 32 * results.length + r + 0x20 + item.size + item.size, wordBytes (natWord 0)),
    (0xe0 + 32 * results.length + r + 0x20 + item.size, item),
    (0x40, wordBytes (natWord (0xe0 + 32 * results.length + r + 0x20 + item.size))),
    (0xe0 + 32 * results.length + r, wordBytes (natWord item.size)),
    (0xe0 + 32 * results.length + r + 0x20 + item.size, wordBytes (natWord 0)),
    (0xe0 + 32 * results.length + r + 0x20, item), (0xa0, wordBytes (natWord items.length)), (0x80, wordBytes (natWord 0)),
    (0x60, wordBytes (natWord 0)), (0, memory)])
    (.cons (by address) (chunk_word rfl) <| .cons (by address) (chunk_word rfl) <| .cons (by address) bytes <|
      .cons rfl (chunk_word (by number)) <| .cons (by address) (chunk_word length) <| .cons (by address) (chunk_word rfl) <|
      .cons (by address) bytes <| .cons rfl (chunk_word n) <| .cons rfl (chunk_word rfl) <| .cons rfl (chunk_word rfl) <|
      .cons rfl t.before .nil)
  have top : (wordBytes (natWord 0)).size = 0 ∨
      0xe0 + 32 * results.length + r + 0x20 + item.size + item.size + (wordBytes (natWord 0)).size ≤ memory'.size :=
    make.fits (by inside)
  rw [size_wordBytes] at top
  rw [next_stack (reply := .empty) t]
  refine .call (free := 0xe0 + 32 * results.length + r + 0x20 + item.size) ?_ ⟨make.holding ?_, make.holding ?_,
    make.holding ?_, make.holding ?_⟩ (by omega) (by omega) (kept_next kept (fun q bs holds at_ => make.holding ?_) (by omega)
      (.inl ⟨make.holding (.hit (make.fits (by inside))), rfl⟩)) ?_ ?_
  · rw [List.length_append, List.length_singleton]; omega
  · exact .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .hit (make.fits (by inside))
  · exact .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <|
      .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .hit (make.fits (by inside))
  · exact .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <|
      .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .hit (make.fits (by inside))
  · exact .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <|
      .skip (by apart) <| .skip (by apart) <| .hit (make.fits (by inside))
  · exact .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <|
      .skip (by apart) <| .skip (by apart) <|
      .old (.cell low.number <| .cell low.context <| .cell low.zero .base) (Make_grown make (by inside)) holds
  · rw [List.length_append, List.length_singleton]
    exact left
  · rw [List.length_append, List.length_singleton]
    exact fun counts => paid counts _ (by omega)

theorem down_value {a : W} {x : Nat} (h : a.eval M e = natWord x) (small : x < 2 ^ 256) :
    (down a).eval M e = natWord (x - x % 32) := by
  refine BitVec.eq_of_toNat_eq ?_
  show (a.eval M e &&& BitVec.ofNat 256 _).toNat = _
  rw [h, BitVec.toNat_and, word_toNat small, word_toNat (by omega), ofNat_toNat (by decide),
    and_mask (j := 5) small (by decide) (by decide)]

theorem next_full (t : Turn M e results.length items.length base r name memory) (found : Found M e base o item)
    (answer : e.b 3 = reply) (reply_small : reply.size < 2 ^ 255)
    (more : results.length < items.length) (short : items.length < 2 ^ 64)
    (low : Low memory (0xe0 + 32 * results.length + r) items.length)
    (above : 0xc0 + 32 * items.length ≤ 0xe0 + 32 * results.length + r) (near : 0xe0 + 32 * results.length + r < 2 ^ 139)
    (kept : ∀ j (h : j < results.length),
      Leads memory (0xc0 + 32 * items.length) (0xe0 + 32 * results.length + r) (0xc0 + 32 * j) results[j])
    (is : Mem.Is M e fullWrites memory') (size' : memory'.size < 2 ^ 138) {g : Nat}
    (left : Left M state substate whole c.done
      (batching M.currentTarget (items.drop (results.length + 1)) (results ++ [reply]) c.logs c.w))
    (paid : b = true → ∀ free, free ≤ 0xe0 + 32 * results.length + r + 126 + item.size + reply.size →
      Counted M items (results ++ [reply]) free (1000 + 100 * items.length + 28000 * (results.length + 1)) g memory' c) :
    Inv b M state substate whole items base 0x2f4d ((nextFrame fullWrites).stack.map (W.eval M e)) memory' g c := by
  have i := t.i
  have n := t.n
  have r' := t.r
  have length := found.length
  have small := found.short
  have bytes := found.bytes
  have size : (W.rsize 3).eval M e = natWord reply.size := by rw [← answer]; exact eval_rsize
  obtain ⟨d, hd, up, low_, high⟩ : ∃ d, (down (plus 0x3f (.rsize 3))).eval M e = natWord d ∧ d % 32 = 0 ∧
      0x20 + reply.size ≤ d ∧ d ≤ 0x3f + reply.size :=
    ⟨_, down_value (eval_add eval_lit size) (by omega), by omega, by omega, by omega⟩
  have make := is.make (ws := [(0xc0 + 32 * results.length, wordBytes (natWord (0xe0 + 32 * results.length + r + 0x20 + item.size))),
    (0xe0 + 32 * results.length + r + 0x20 + item.size + 0x20, reply),
    (0xe0 + 32 * results.length + r + 0x20 + item.size, wordBytes (natWord reply.size)),
    (0x40, wordBytes (natWord (0xe0 + 32 * results.length + r + 0x20 + item.size + d))),
    (0xe0 + 32 * results.length + r + 0x20 + item.size + item.size, wordBytes (natWord 0)),
    (0xe0 + 32 * results.length + r + 0x20 + item.size, item),
    (0xe0 + 32 * results.length + r, wordBytes (natWord item.size)),
    (0xe0 + 32 * results.length + r + 0x20, item), (0xa0, wordBytes (natWord items.length)), (0x80, wordBytes (natWord 0)),
    (0x60, wordBytes (natWord 0)), (0, memory)])
    (.cons (by address) (chunk_word (by number)) <| .cons (by address) (chunk_reply (by rw [answer]; omega) answer) <|
      .cons (by address) (chunk_word size) <| .cons rfl (chunk_word (by number)) <| .cons (by address) (chunk_word rfl) <|
      .cons (by address) bytes <| .cons (by address) (chunk_word length) <|
      .cons (by address) bytes <| .cons rfl (chunk_word n) <| .cons rfl (chunk_word rfl) <| .cons rfl (chunk_word rfl) <|
      .cons rfl t.before .nil)
  have top : (wordBytes (natWord reply.size)).size = 0 ∨
      0xe0 + 32 * results.length + r + 0x20 + item.size + (wordBytes (natWord reply.size)).size ≤ memory'.size :=
    make.fits (by inside)
  have top' : reply.size = 0 ∨ 0xe0 + 32 * results.length + r + 0x20 + item.size + 0x20 + reply.size ≤ memory'.size :=
    make.fits (by inside)
  rw [size_wordBytes] at top
  rw [next_stack (reply := reply) t]
  refine .call (free := 0xe0 + 32 * results.length + r + 0x20 + item.size + d) ?_ ⟨make.holding ?_, make.holding ?_,
    make.holding ?_, make.holding ?_⟩ (by omega) (by omega) (kept_next kept (fun q bs holds at_ => make.holding ?_) (by omega)
      (.inr ⟨0xe0 + 32 * results.length + r + 0x20 + item.size, make.holding (.hit (make.fits (by inside))), by omega, by omega,
        make.holding ?_, make.holding ?_⟩)) ?_ ?_
  · rw [List.length_append, List.length_singleton]; omega
  · exact .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .hit (make.fits (by inside))
  · exact .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <|
      .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <|
      .hit (make.fits (by inside))
  · exact .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <|
      .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .hit (make.fits (by inside))
  · exact .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <|
      .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .hit (make.fits (by inside))
  · exact .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <|
      .skip (by apart) <| .skip (by apart) <| .skip (by apart) <|
      .old (.cell low.number <| .cell low.context <| .cell low.zero .base) (Make_grown make (by inside)) holds
  · exact .skip (by apart) <| .skip (by apart) <| .hit (make.fits (by inside))
  · exact .skip (by apart) <| .hit (make.fits (by inside))
  · rw [List.length_append, List.length_singleton]
    exact left
  · rw [List.length_append, List.length_singleton]
    exact fun counts => paid counts _ (by omega)

/-! ## The second loop: the turn -/

theorem way_small (call : CallOf CODE M) : ∀ {b}, (way b).p.L.Hold M e → Small M e
  | true, hold => small_of call hold (by decide) (by decide)
  | false, hold => small_of call hold (by decide) (by decide)

/-- What the script says after the reply `r` to the next element. -/
abbrev going (M : Msg) (items results : List ByteArray) (logs : Array Log) (r : Reply) : Script :=
  if r.ok then batching M.currentTarget (items.drop (results.length + 1)) (results ++ [r.output]) (logs ++ r.logs) r.world
  else .revert (some (if r.output.size = 0 then FAILED_CALL else r.output))

theorem this_is : toAddressMasked ((low B160 this).eval M e) = M.currentTarget := by
  show toAddressMasked (BitVec.ofNat 256 B160 &&& M.currentTarget.toU256) = _
  rw [BitVec.and_comm, mask_address]
  exact EthLib.Base.toAddressMasked_toU256 _

theorem this_is' : toAddressMasked ((low' this B160).eval M e) = M.currentTarget := by
  show toAddressMasked (M.currentTarget.toU256 &&& BitVec.ofNat 256 B160) = _
  rw [mask_address]
  exact EthLib.Base.toAddressMasked_toU256 _

theorem empty_iff (small : Small M e) {k : Nat} :
    (W.bin .eq (.rsize k) (.lit 0)).eval M e ≠ 0 ↔ (e.b k).size = 0 := by
  rw [← W.true_iff]
  show natWord (e.b k).size = natWord 0 ↔ _
  have := small.reply k
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [word_toNat (by omega), word_toNat (by decide)] at this
  · intro h; rw [h]

theorem answer_does {r : Reply} {done : List OutCall} {s : Script} {logs : Array Log} (small : Small M e)
    (flag : e.w 7 = if r.ok then 1 else 0) (reply : e.b 3 = r.output)
    (hs : s = going M items results logs r ∧ (r.ok = true → HasCode r.world.base M.currentTarget) ∨
      s = .either (going M items results logs r) (.revert none))
    (emptyNext : r.output = .empty → Left M state substate whole done
      (batching M.currentTarget (items.drop (results.length + 1)) (results ++ [.empty]) (logs ++ r.logs) r.world) →
      K (nextFrame emptyWrites) ⟨r.world, logs ++ r.logs, done⟩)
    (fullNext : Left M state substate whole done
      (batching M.currentTarget (items.drop (results.length + 1)) (results ++ [r.output]) (logs ++ r.logs) r.world) →
      K (nextFrame fullWrites) ⟨r.world, logs ++ r.logs, done⟩) :
    Does K True M state substate whole e answer ⟨r.world, logs ++ r.logs, done⟩ s := by
  have same : ∀ {t}, Does K True M state substate whole e t ⟨r.world, logs ++ r.logs, done⟩ (going M items results logs r) →
      Does K True M state substate whole e t ⟨r.world, logs ++ r.logs, done⟩ s := fun h => by
    rcases hs with ⟨rfl, _⟩ | rfl
    · exact h
    · exact .one h
  refine .branch (fun yes => ?_) fun no => ?_
  · have empty := (empty_iff small).mp yes
    rw [reply] at empty
    refine .branch (fun ok => ?_) fun failed => ?_
    · have ok := (flag_iff flag).mp ok
      refine .read fun h => .branch (fun has => ?_) fun none => ?_
      · refine same (.of_eq (show going M items results logs r = _ from ite_eq_left ok) ?_)
        have empty := ByteArray.size_eq_zero_iff.mp empty
        rw [empty]
        exact emptyNext empty
      · have h : e.w 8 = codeSizeWord r.world.base M.currentTarget :=
          h.trans (congrArg (codeSizeWord r.world.base) this_is')
        rcases hs with ⟨_, coded⟩ | rfl
        · exact absurd (h.symm.trans none) (codesize_iff.mpr (coded ok))
        · exact .other .refuses
    · refine same (.of_eq (show going M items results logs r = _ from
        ite_eq_right fun ok => (flag_iff flag).mpr ok failed) ?_)
      rw [ite_eq_left empty]
      exact .reverts (error_bytes (by decide))
  · have full : ¬r.output.size = 0 := fun h => (empty_iff small).mpr (by rw [reply]; exact h) no
    have some : (W.rsize 3).eval M e ≠ 0 := fun h => full (by
      have h : natWord (e.b 3).size = natWord 0 := h
      have := congrArg BitVec.toNat h
      have := small.reply 3
      rw [word_toNat (by omega), word_toNat (by decide), reply] at *
      assumption)
    refine .branch (fun ok => ?_) fun failed => ?_
    · have ok := (flag_iff flag).mp ok
      exact .yes some (same (.of_eq (show going M items results logs r = _ from ite_eq_left ok) fullNext))
    · refine .yes some (same (.of_eq (show going M items results logs r = _ from
        ite_eq_right fun ok => (flag_iff flag).mpr ok failed) ?_))
      rw [ite_eq_right full]
      exact .reverts ((bytesOf_passOn small 3).trans reply)

/-- After an empty reply of an account without code, the code gives up. -/
theorem answer_gives_up {c : Cfg} (small : Small M e) (empty : ¬HasCode c.w.base M.currentTarget) (flag : e.w 7 = 1)
    (reply : e.b 3 = .empty) : Does K True M state substate whole e answer c (.revert none) := by
  refine .yes ((empty_iff small).mpr (by rw [reply]; rfl)) (.yes (by show e.w 7 ≠ 0; rw [flag]; decide) ?_)
  refine .read fun h => .no ?_ .refuses
  have h : e.w 8 = codeSizeWord c.w.base M.currentTarget := h.trans (congrArg (codeSizeWord c.w.base) this_is')
  show e.w 8 = 0
  rw [h]
  exact Classical.not_not.mp fun h => empty (codesize_iff.mp h)

/-- With `sure`, the executor leaves out a test that it has decided. -/
theorem does_known {next : Tree} {cond : W} {s : Script} (h : cond.eval M e = 0)
    (go : Does K static M state substate whole e next c s) :
    ∀ sure, Does K static M state substate whole e (bif sure then next else refuse cond next) c s
  | true => go
  | false => .no h go

theorem call_turn {free g : Nat} (light : b = true → Light items c) (call : CallOf CODE M)
    (more : results.length < items.length) (short : items.length < 2 ^ 64)
    (inside : base + 32 * items.length ≤ M.calldata.size)
    (each : ∀ i (h : i < items.length), BytesAt M.calldata base (loadWord M.calldata (base + 32 * i) 32) items[i])
    (low : Low memory free items.length) (above : 0xc0 + 32 * items.length ≤ free) (near : free < 2 ^ 139)
    (kept : ∀ j (h : j < results.length), Leads memory (0xc0 + 32 * items.length) free (0xc0 + 32 * j) results[j])
    (size : memory.size < 2 ^ 138)
    (left : Left M state substate whole c.done
      (batching M.currentTarget (items.drop results.length) results c.logs c.w))
    (paid : b = true →
      Counted M items results free (1000 + 100 * items.length + 28000 * results.length) g memory c) :
    (way b).Goes M (doing True M state substate whole) substate.logs places STEPS
      (Inv b M state substate whole items base) 0x2f4d [natWord results.length, natWord 0x80, natWord 0xa0,
        natWord items.length, natWord base, natWord 0x90f, name] memory g c := by
  obtain ⟨r, rfl⟩ : ∃ r, free = 0xe0 + 32 * results.length + r := ⟨free - (0xe0 + 32 * results.length), by omega⟩
  refine ⟨callHead, (fun
      | 0 => natWord results.length | 1 => natWord items.length | 2 => natWord base | 3 => name | 4 => natWord r | _ => 0),
    fun _ => .empty, ⟨rfl, by decide⟩, fun _ => Nat.zero_le _, call_cheap b, fun e hold hw hb _ => ?_⟩
  have w0 : (W.var 0).eval M e = natWord results.length := hw 0 (by decide)
  have w1 : (W.var 1).eval M e = natWord items.length := hw 1 (by decide)
  have w2 : (W.var 2).eval M e = natWord base := hw 2 (by decide)
  have w3 : (W.var 3).eval M e = name := hw 3 (by decide)
  have w4 : (W.var 4).eval M e = natWord r := hw 4 (by decide)
  have t : Turn M e results.length items.length base r name memory := ⟨w0, w1, w2, w3, w4, before_bytes hb size⟩
  have big := call.calldata
  obtain ⟨o, found⟩ := found w0 w2 (each _ more) (by omega)
  refine ⟨⟨?_, ?_, ?_⟩, way_more fun counts => ?_, ?_⟩
  · exact (vals_cons w0 <| vals_cons eval_lit <| vals_cons eval_lit <| vals_cons w1 <| vals_cons w2 <| vals_cons eval_lit <|
      vals_cons w3 vals_nil).symm
  · exact holds_less w0 w1 more (by omega) <| holds_notAbove w0 (by omega) (by decide) <|
      holds_notAbove w1 (by omega) (by decide) <| holds_notAbove w4 (by omega) (by decide) holds_nil
  · exact cells_cons low.number rfl (chunk_word w1) <| cells_cons low.context rfl (chunk_word rfl) <|
      cells_cons low.zero rfl (chunk_word rfl) <| cells_cons low.free rfl (chunk_word (by number)) cells_nil
  · have := (light counts).few
    have := (paid counts).free_le (light counts) (Nat.le_of_lt more)
    have := Nat.le_trans (size_le items results.length more) (light counts).bytes
    exact holds_notAbove w0 (by omega) (by decide) <| holds_notAbove w4 (by omega) (by decide) <|
      holds_notAbove found.length (by omega) (by decide) holds_nil
  have small : Small M e := way_small call hold
  rw [callTurn_is b]
  rw [List.drop_eq_getElem_cons more] at left
  have counted : ∀ {reply : ByteArray} {c' : Cfg} {g' : Nat} {memory' : ByteArray},
      (way b).After M 0x2f4d g memory c g' memory' c' → replies c.done + reply.size ≤ replies c'.done → b = true →
      ∀ free, free ≤ 0xe0 + 32 * results.length + r + 126 + items[results.length].size + reply.size →
      Counted M items (results ++ [reply]) free (1000 + 100 * items.length + 28000 * (results.length + 1)) g' memory' c' :=
    fun after heard counts _ top => (paid counts).next more
      ((paid_next (price := 28000) after rfl counts (paid counts).gas).le (by omega)) heard top
  have emptyNext : ∀ {reply : ByteArray} {c' : Cfg}, replies c.done + reply.size ≤ replies c'.done → reply = .empty →
      Left M state substate whole c'.done
        (batching M.currentTarget (items.drop (results.length + 1)) (results ++ [.empty]) c'.logs c'.w) →
      Way.Back M e ((way b).After M 0x2f4d g memory c) (Inv b M state substate whole items base) (nextFrame emptyWrites) c' :=
    fun heard empty left _ _ after is size' => next_empty t found more short low above near kept is size' left
      fun counts free top => counted after (empty ▸ heard) counts free top
  have fullNext : ∀ {reply : ByteArray} {c' : Cfg}, e.b 3 = reply → replies c.done + reply.size ≤ replies c'.done →
      Left M state substate whole c'.done
        (batching M.currentTarget (items.drop (results.length + 1)) (results ++ [reply]) c'.logs c'.w) →
      Way.Back M e ((way b).After M 0x2f4d g memory c) (Inv b M state substate whole items base) (nextFrame fullWrites) c' :=
    fun answer heard left _ _ after is size' =>
      next_full t found answer (answer ▸ small.reply 3) more short low above near kept is size' left (counted after heard)
  refine (Does.yes (found_ahead found w2 big) <| does_known (found_small found) (.no (found_inside found w2 big) <|
    .callThen (dest := M.currentTarget) (bytes := items[results.length]) (rule := .required) (w := c.w)
      (rest := going M items results c.logs) (by decide) (by decide) rfl this_is ?_ call.precompiles call.account
      (fun r done flag reply coded heard => ?_) (fun r done flag reply heard => ?_) fun c' empty flag reply => ?_) b) left
  · show element.all M e ++ ByteArray.empty = _
    rw [ByteArray.append_empty]
    exact found.bytes
  · exact answer_does small flag reply (.inl ⟨rfl, coded⟩) (emptyNext (c' := ⟨_, _, _⟩) heard) (fullNext (c' := ⟨_, _, _⟩) reply heard)
  · exact answer_does small flag reply (.inr rfl) (emptyNext (c' := ⟨_, _, _⟩) heard) (fullNext (c' := ⟨_, _, _⟩) reply heard)
  · exact answer_gives_up small empty flag reply

/-! ## The third loop -/

theorem shl5_value {x : W} {n : Nat} (h : x.eval M e = natWord n) (small : n < 2 ^ 64) :
    (W.bin .shl (.lit 5) x).eval M e = natWord (32 * n) := by
  refine BitVec.eq_of_toNat_eq ?_
  show (x.eval M e <<< (BitVec.ofNat 256 5).toNat).toNat = _
  rw [h, BitVec.toNat_shiftLeft, word_toNat (by omega), word_toNat (by omega), ofNat_toNat (by decide), Nat.shiftLeft_eq]
  omega

/-- All calls are done. -/
theorem called_turn {free g : Nat} (light : b = true → Light items c) (all : results.length = items.length)
    (short : items.length < 2 ^ 64)
    (low : Low memory free items.length) (above : 0xc0 + 32 * items.length ≤ free) (near : free < 2 ^ 139)
    (kept : ∀ j (h : j < results.length), Leads memory (0xc0 + 32 * items.length) free (0xc0 + 32 * j) results[j])
    (size : memory.size < 2 ^ 138)
    (left : Left M state substate whole c.done
      (batching M.currentTarget (items.drop results.length) results c.logs c.w))
    (paid : b = true →
      Counted M items results free (1000 + 100 * items.length + 28000 * results.length) g memory c) :
    (way b).Goes M (doing True M state substate whole) substate.logs places STEPS
      (Inv b M state substate whole items base) 0x2f4d [natWord results.length, natWord 0x80, natWord 0xa0,
        natWord items.length, natWord base, natWord 0x90f, name] memory g c := by
  refine ⟨calledHead, (fun | 0 => natWord results.length | 1 => natWord base | 2 => name | 3 => natWord free | _ => 0),
    fun _ => .empty, ⟨rfl, by decide⟩, fun _ => Nat.zero_le _, called_cheap b, fun e hold hw hb _ => ?_⟩
  have w0 : (W.var 0).eval M e = natWord results.length := hw 0 (by decide)
  have w1 : (W.var 1).eval M e = natWord base := hw 1 (by decide)
  have w2 : (W.var 2).eval M e = name := hw 2 (by decide)
  have w3 : (W.var 3).eval M e = natWord free := hw 3 (by decide)
  have w0' : (W.var 0).eval M e = natWord items.length := all ▸ w0
  have count := Nat.le_of_eq all
  have bytes := shl5_value w0 (by omega)
  refine ⟨⟨?_, ?_, ?_⟩, way_more fun counts => ?_, ?_⟩
  · exact (vals_cons w0 <| vals_cons eval_lit <| vals_cons eval_lit <| vals_cons w0' <| vals_cons w1 <| vals_cons eval_lit <|
      vals_cons w2 vals_nil).symm
  · exact holds_notAbove w0 (by omega) (by decide) <| holds_notBelow w3 (by omega) (by omega) <|
      holds_notAbove w3 (by omega) (by decide) holds_nil
  · exact cells_cons low.number rfl (chunk_word w0') <| cells_cons low.context rfl (chunk_word rfl) <|
      cells_cons low.zero rfl (chunk_word rfl) <| cells_cons low.free rfl (chunk_word w3) cells_nil
  · have := (light counts).few
    have := (paid counts).free_le (light counts) count
    exact holds_notAbove w0 (by omega) (by decide) <| holds_notAbove w3 (by omega) (by decide) holds_nil
  rw [calledTurn_is b]
  intro g' memory' after is size'
  have make := is.make (ws := [(free + 0x20, wordBytes (natWord results.length)), (free, wordBytes (natWord 0x20)),
    (0xa0, wordBytes (natWord items.length)), (0x80, wordBytes (natWord 0)), (0x60, wordBytes (natWord 0)),
    (0x40, wordBytes (natWord free)), (0, memory)])
    (.cons (by address) (chunk_word w0) <| .cons (by address) (chunk_word rfl) <| .cons rfl (chunk_word w0') <|
      .cons rfl (chunk_word rfl) <| .cons rfl (chunk_word rfl) <| .cons rfl (chunk_word w3) <|
      .cons rfl (before_bytes hb size) .nil)
  have top : (wordBytes (natWord results.length)).size = 0 ∨
      free + 0x20 + (wordBytes (natWord results.length)).size ≤ memory'.size := make.fits (by inside)
  rw [size_wordBytes] at top
  have stay : ∀ q bs, Holding memory q bs → 0xc0 ≤ q ∧ q + bs.size ≤ free → Holding memory' q bs := fun q bs holds at_ =>
    make.holding (.skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <|
      .skip (by apart) <| .old .base (Make_grown make (by inside)) holds)
  have stack : List.map (W.eval M e) [.lit 0, .lit 0xc0, .var 0, plus 0x40 (.var 3),
      plus 0x40 (.bin .add (.var 3) (.bin .shl (.lit 5) (.var 0))), .lit 0, .var 3, .lit 0xa0, .lit 0x420, .var 2] =
      [natWord 0, natWord (0xc0 + 32 * 0), natWord results.length, natWord (free + 0x40 + 32 * 0),
        natWord (free + 0x40 + 32 * results.length + (tailsOf (results.take 0)).size), natWord 0, natWord free, natWord 0xa0,
        natWord 0x420, name] := by
    refine vals_cons eval_lit <| vals_cons eval_lit <| vals_cons w0 <| vals_cons ?_ <| vals_cons ?_ <| vals_cons eval_lit <|
      vals_cons w3 <| vals_cons eval_lit <| vals_cons eval_lit <| vals_cons w2 vals_nil
    · number
    · show _ = natWord (free + 0x40 + 32 * results.length + 0)
      number
  show Inv b M state substate whole items base 0x4921 (List.map _ _) memory' g' c
  rw [stack]
  rw [all, List.drop_length] at left
  refine .encode (Nat.zero_le _) (by omega) (make.holding ?_) (make.holding ?_) (by omega) ?_
    (fun j hj _ => (all ▸ kept j hj).stay (fun q bs holds at_ => stay q bs holds (by omega)) (Nat.le_refl _)) ?_ .empty .empty left
    fun counts => ⟨all, (paid_next (price := 28000) after rfl counts (paid counts).gas).le (by omega), (paid counts).space, (paid counts).heard⟩
  · exact .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <|
      .hit (make.fits (by inside))
  · exact .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .hit (make.fits (by inside))
  · show free + 0x40 + 32 * results.length + 0 < _
    omega
  · exact (make.holding (.skip (by apart) <| .hit (make.fits (by inside)))).append
      (make.holding (.hit (make.fits (by inside))))

/-- One more result is encoded: its head, and its tail with zeros up to a whole number of words. -/
theorem encoded_next {k out g : Nat} (more : k < results.length) (short : results.length < 2 ^ 64)
    (free : Holding memory 0x40 (wordBytes (natWord out))) (zero : Holding memory 0x60 (wordBytes (natWord 0)))
    (above : 0xc0 + 32 * results.length ≤ out)
    (kept : ∀ j (h : j < results.length), k ≤ j →
      Leads memory (0xc0 + 32 * results.length) out (0xc0 + 32 * j) results[j])
    (start : Holding memory out (wordBytes (natWord 0x20) ++ wordBytes (natWord results.length)))
    (heads : Holding memory (out + 0x40) (headsOf (32 * results.length) (results.take k)))
    (tails : Holding memory (out + 0x40 + 32 * results.length) (tailsOf (results.take k)))
    (left : Left M state substate whole c.done (.finish c.w c.logs (encodeArgs [.list (results.map .bytes)])))
    {tail size : Nat} (tail_is : tail = out + 0x40 + 32 * results.length + (tailsOf (results.take k)).size)
    (size_is : results[k].size = size) (near : tail + 0x20 + (size + 31) / 32 * 32 < 2 ^ 139)
    (stay : ∀ q bs, Holding memory q bs → (q + bs.size ≤ out + 0x40 + 32 * k ∨
      out + 0x40 + 32 * results.length ≤ q ∧ q + bs.size ≤ tail) → Holding memory' q bs)
    (head : Holding memory' (out + 0x40 + 32 * k)
      (wordBytes (natWord (32 * results.length + (tailsOf (results.take k)).size))))
    (length : Holding memory' tail (wordBytes (natWord size))) (bytes : Holding memory' (tail + 0x20) results[k])
    (behind : Holding memory' (tail + 0x20 + size) (wordBytes (natWord 0))) {stack : List U256}
    (stack_is : stack = [natWord (k + 1), natWord (0xc0 + 32 * (k + 1)), natWord results.length,
      natWord (out + 0x40 + 32 * (k + 1)), natWord (tail + 0x20 + (size + 31) / 32 * 32), natWord 0, natWord out, natWord 0xa0,
      natWord 0x420, name])
    (paid : b = true → results.length = items.length ∧
      Counted M items results out (1000 + 100 * items.length + 28000 * (items.length + 1) + 6500 * (k + 1)) g memory' c) :
    Inv b M state substate whole items base 0x4921 stack memory' g c := by
  subst stack_is
  have next : results.take (k + 1) = results.take k ++ [results[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem more]
    rfl
  obtain ⟨zeros, padded_is, zeros_size, zeros_bytes⟩ := padded_eq results[k]
  have tail_size : (tailsOf (results.take (k + 1))).size =
      (tailsOf (results.take k)).size + 0x20 + (size + 31) / 32 * 32 := by
    rw [next, tails_append, ByteArray.size_append, ByteArray.size_append, size_wordBytes, size_padded, size_is]
    omega
  have same : tail + 0x20 + (size + 31) / 32 * 32 =
      out + 0x40 + 32 * results.length + (tailsOf (results.take (k + 1))).size := by rw [tail_size]; omega
  rw [same]
  refine .encode more short (stay _ _ free (by apart)) (stay _ _ zero (by apart)) above (by omega)
    (fun j hj lt => (kept j hj (by omega)).stay (fun q bs holds at_ => stay q bs holds (by omega)) (Nat.le_refl _))
    (stay _ _ start (.inl (by rw [ByteArray.size_append, size_wordBytes, size_wordBytes]; omega))) ?_ ?_ left paid
  · rw [next, heads_append]
    have size_heads := size_heads (results.take k) (32 * results.length)
    rw [List.length_take_of_le (Nat.le_of_lt more)] at size_heads
    refine (stay _ _ heads (.inl (by omega))).append ?_
    rw [size_heads]
    exact head
  · rw [next, tails_append, size_is]
    refine (stay _ _ tails (.inr ⟨Nat.le_refl _, by omega⟩)).append ?_
    rw [← tail_is]
    refine length.append ?_
    rw [size_wordBytes, padded_is]
    refine bytes.append ?_
    rw [size_is]
    have fits := behind.fits
    rw [size_wordBytes] at fits
    refine ⟨.inr (by omega), fun j hj => ?_⟩
    rw [zeros_bytes, behind.bytes j (by rw [size_wordBytes]; omega)]
    have all : ∀ i < 32, byteAtOrZero (wordBytes (natWord 0)) i = 0 := by decide
    exact all j (by omega)

/-- A result that is not at `0x60`. -/
theorem result_turn {k out p g : Nat} (light : b = true → Light items c) (more : k < results.length) (short : results.length < 2 ^ 64)
    (free : Holding memory 0x40 (wordBytes (natWord out))) (zero : Holding memory 0x60 (wordBytes (natWord 0)))
    (above : 0xc0 + 32 * results.length ≤ out)
    (near : out + 0x40 + 32 * results.length + (tailsOf (results.take k)).size < 2 ^ 139)
    (kept : ∀ j (h : j < results.length), k ≤ j →
      Leads memory (0xc0 + 32 * results.length) out (0xc0 + 32 * j) results[j])
    (start : Holding memory out (wordBytes (natWord 0x20) ++ wordBytes (natWord results.length)))
    (heads : Holding memory (out + 0x40) (headsOf (32 * results.length) (results.take k)))
    (tails : Holding memory (out + 0x40 + 32 * results.length) (tailsOf (results.take k)))
    (size : memory.size < 2 ^ 138)
    (pointer : Holding memory (0xc0 + 32 * k) (wordBytes (natWord p))) (bottom : 0xc0 + 32 * results.length ≤ p)
    (high : p + 0x20 + results[k].size ≤ out) (length : Holding memory p (wordBytes (natWord results[k].size)))
    (bytes : Holding memory (p + 0x20) results[k])
    (left : Left M state substate whole c.done (.finish c.w c.logs (encodeArgs [.list (results.map .bytes)])))
    (paid : b = true → results.length = items.length ∧
      Counted M items results out (1000 + 100 * items.length + 28000 * (items.length + 1) + 6500 * k) g memory c) :
    (way b).Goes M (doing True M state substate whole) substate.logs places STEPS
      (Inv b M state substate whole items base) 0x4921 [natWord k, natWord (0xc0 + 32 * k), natWord results.length,
        natWord (out + 0x40 + 32 * k), natWord (out + 0x40 + 32 * results.length + (tailsOf (results.take k)).size), natWord 0,
        natWord out, natWord 0xa0, natWord 0x420, name] memory g c := by
  obtain ⟨T, hT⟩ : ∃ T, T = (tailsOf (results.take k)).size := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = results[k].size := ⟨_, rfl⟩
  rw [← hT] at near ⊢
  rw [← hs] at high length
  obtain ⟨q1, rfl⟩ : ∃ q1, p = 0xe0 + 32 * k + q1 := ⟨p - (0xe0 + 32 * k), by omega⟩
  obtain ⟨q2, out_is⟩ : ∃ q2, out = 0xe0 + 32 * k + q1 + 0x20 + s + q2 := ⟨out - (0xe0 + 32 * k + q1 + 0x20 + s), by omega⟩
  obtain ⟨q3, gap⟩ : ∃ q3, 32 * results.length + T = 32 * k + 0x20 + q3 := ⟨32 * results.length + T - (32 * k + 0x20), by omega⟩
  have fits := bytes.fits
  rw [← hs] at fits
  refine ⟨resultHead, (fun
      | 0 => natWord k | 1 => natWord results.length | 2 => natWord q1 | 3 => natWord q2 | 4 => natWord q3 | 5 => name | _ => 0),
    fun _ => results[k], ⟨rfl, by decide⟩, fun _ => by rw [← hs]; exact Nat.le_trans (by omega) (way_reply b), result_cheap b,
    fun e hold hw hb hr => ?_⟩
  have w0 : (W.var 0).eval M e = natWord k := hw 0 (by decide)
  have w1 : (W.var 1).eval M e = natWord results.length := hw 1 (by decide)
  have w2 : (W.var 2).eval M e = natWord q1 := hw 2 (by decide)
  have w3 : (W.var 3).eval M e = natWord q2 := hw 3 (by decide)
  have w4 : (W.var 4).eval M e = natWord q3 := hw 4 (by decide)
  have w5 : (W.var 5).eval M e = name := hw 5 (by decide)
  have reply : e.b 2 = results[k] := hr 2 (by decide) (by decide)
  have rs : (W.rsize 2).eval M e = natWord s := by rw [hs, ← reply]; exact eval_rsize
  have copied : (Chunk.data (.ret 2) (.lit 0) (.rsize 2)).all M e = results[k] :=
    chunk_reply (by rw [reply, ← hs]; omega) reply
  refine ⟨⟨?_, ?_, ?_⟩, way_more fun counts => ?_, ?_⟩
  · refine (vals_cons w0 <| vals_cons ?_ <| vals_cons w1 <| vals_cons ?_ <| vals_cons ?_ <| vals_cons eval_lit <| vals_cons ?_ <|
      vals_cons eval_lit <| vals_cons eval_lit <| vals_cons w5 vals_nil).symm
    · number
    · number
    · number
    · number
  · exact holds_less w0 w1 more (by omega) <| holds_notAbove w0 (by omega) (by decide) <|
      holds_notAbove w1 (by omega) (by decide) <| holds_notAbove w2 (by omega) (by decide) <|
      holds_notAbove w3 (by omega) (by decide) <| holds_notAbove w4 (by omega) (by decide) holds_nil
  · exact cells_cons pointer (by address) (chunk_word (by number)) <| cells_cons length (by address) (chunk_word rs) <|
      cells_cons bytes (by address) copied cells_nil
  · obtain ⟨all, paid⟩ := paid counts
    have light := light counts
    have := light.few
    have := paid.free_le light (Nat.le_of_eq all)
    have := paid.result_le light more
    have := Nat.le_trans (tails_le (results.take k)) (Nat.le_trans (room_take results k) (paid.results_le light (Nat.le_of_eq all)))
    exact holds_notAbove w0 (by omega) (by decide) <| holds_notAbove rs (by omega) (by decide) <|
      holds_notAbove w2 (by omega) (by decide) <|
      holds_notAbove (q := 32 * k + q1 + s + q2) (by number) (by omega) (by decide) <|
      holds_notAbove (q := 32 * k + q1 + s + q2 + 32 * k + q3) (by number) (by omega) (by decide) holds_nil
  rw [resultTurn_is b]
  intro g' memory' after is size'
  have make := is.make (ws := [(out + 0x40 + 32 * results.length + T + 0x20 + s, wordBytes (natWord 0)),
    (out + 0x40 + 32 * results.length + T + 0x20, results[k]), (out + 0x40 + 32 * results.length + T, wordBytes (natWord s)),
    (out + 0x40 + 32 * k, wordBytes (natWord (32 * results.length + T))),
    (0xc0 + 32 * k, wordBytes (natWord (0xe0 + 32 * k + q1))), (0xe0 + 32 * k + q1, wordBytes (natWord s)),
    (0xe0 + 32 * k + q1 + 0x20, results[k]), (0, memory)])
    (.cons (by address) (chunk_word rfl) <| .cons (by address) copied <| .cons (by address) (chunk_word rs) <|
      .cons (by address) (chunk_word (by number)) <| .cons (by address) (chunk_word (by number)) <|
      .cons (by address) (chunk_word rs) <| .cons (by address) copied <| .cons rfl (before_bytes hb size) .nil)
  have top : (wordBytes (natWord 0)).size = 0 ∨
      out + 0x40 + 32 * results.length + T + 0x20 + s + (wordBytes (natWord 0)).size ≤ memory'.size := make.fits (by inside)
  rw [size_wordBytes] at top
  have up := down_value (M := M) (e := e) (a := plus 0x1f (.rsize 2)) (eval_add eval_lit rs) (by omega)
  refine encoded_next (name := name) more short free zero above kept start heads tails left (congrArg _ hT) hs.symm (by omega)
    (fun q bs holds at_ => make.holding ?_) (make.holding ?_) (make.holding ?_) (make.holding ?_) (make.holding ?_) ?_
    fun counts => ⟨(paid counts).1, (paid_next (price := 6500) after rfl counts (paid counts).2.gas).le (by omega), (paid counts).2.space,
      (paid counts).2.heard⟩
  · exact .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .skip (by apart) <|
      .old (.cell pointer <| .cell length <| .cell bytes .base) (Make_grown make (by inside)) holds
  · rw [← hT]
    exact .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .hit (make.fits (by inside))
  · exact .skip (by apart) <| .skip (by apart) <| .hit (make.fits (by inside))
  · exact .skip (by apart) <| .hit (make.fits (by inside))
  · exact .hit (make.fits (by inside))
  · refine vals_cons ?_ <| vals_cons ?_ <| vals_cons w1 <| vals_cons ?_ <| vals_cons ?_ <| vals_cons eval_lit <| vals_cons ?_ <|
      vals_cons eval_lit <| vals_cons eval_lit <| vals_cons w5 vals_nil
    · number
    · number
    · number
    · number
    · number

/-- An empty result whose pointer is `0x60`. -/
theorem nothing_turn {k out g : Nat} (light : b = true → Light items c) (more : k < results.length) (short : results.length < 2 ^ 64)
    (free : Holding memory 0x40 (wordBytes (natWord out))) (zero : Holding memory 0x60 (wordBytes (natWord 0)))
    (above : 0xc0 + 32 * results.length ≤ out)
    (near : out + 0x40 + 32 * results.length + (tailsOf (results.take k)).size < 2 ^ 139)
    (kept : ∀ j (h : j < results.length), k ≤ j →
      Leads memory (0xc0 + 32 * results.length) out (0xc0 + 32 * j) results[j])
    (start : Holding memory out (wordBytes (natWord 0x20) ++ wordBytes (natWord results.length)))
    (heads : Holding memory (out + 0x40) (headsOf (32 * results.length) (results.take k)))
    (tails : Holding memory (out + 0x40 + 32 * results.length) (tailsOf (results.take k)))
    (size : memory.size < 2 ^ 138)
    (pointer : Holding memory (0xc0 + 32 * k) (wordBytes (natWord 0x60))) (empty : results[k] = .empty)
    (left : Left M state substate whole c.done (.finish c.w c.logs (encodeArgs [.list (results.map .bytes)])))
    (paid : b = true → results.length = items.length ∧
      Counted M items results out (1000 + 100 * items.length + 28000 * (items.length + 1) + 6500 * k) g memory c) :
    (way b).Goes M (doing True M state substate whole) substate.logs places STEPS
      (Inv b M state substate whole items base) 0x4921 [natWord k, natWord (0xc0 + 32 * k), natWord results.length,
        natWord (out + 0x40 + 32 * k), natWord (out + 0x40 + 32 * results.length + (tailsOf (results.take k)).size), natWord 0,
        natWord out, natWord 0xa0, natWord 0x420, name] memory g c := by
  obtain ⟨T, hT⟩ : ∃ T, T = (tailsOf (results.take k)).size := ⟨_, rfl⟩
  rw [← hT] at near ⊢
  obtain ⟨q2, out_is⟩ : ∃ q2, out = 0xe0 + 32 * k + q2 := ⟨out - (0xe0 + 32 * k), by omega⟩
  obtain ⟨q3, gap⟩ : ∃ q3, 32 * results.length + T = 32 * k + 0x20 + q3 := ⟨32 * results.length + T - (32 * k + 0x20), by omega⟩
  refine ⟨nothingHead, (fun
      | 0 => natWord k | 1 => natWord results.length | 2 => natWord q2 | 3 => natWord q3 | 4 => name | _ => 0),
    fun _ => .empty, ⟨rfl, by decide⟩, fun _ => Nat.zero_le _, nothing_cheap b, fun e hold hw hb _ => ?_⟩
  have w0 : (W.var 0).eval M e = natWord k := hw 0 (by decide)
  have w1 : (W.var 1).eval M e = natWord results.length := hw 1 (by decide)
  have w2 : (W.var 2).eval M e = natWord q2 := hw 2 (by decide)
  have w3 : (W.var 3).eval M e = natWord q3 := hw 3 (by decide)
  have w4 : (W.var 4).eval M e = name := hw 4 (by decide)
  refine ⟨⟨?_, ?_, ?_⟩, way_more fun counts => ?_, ?_⟩
  · refine (vals_cons w0 <| vals_cons ?_ <| vals_cons w1 <| vals_cons ?_ <| vals_cons ?_ <| vals_cons eval_lit <| vals_cons ?_ <|
      vals_cons eval_lit <| vals_cons eval_lit <| vals_cons w4 vals_nil).symm
    · number
    · number
    · number
    · number
  · exact holds_less w0 w1 more (by omega) <| holds_notAbove w0 (by omega) (by decide) <|
      holds_notAbove w1 (by omega) (by decide) <| holds_notAbove w2 (by omega) (by decide) <|
      holds_notAbove w3 (by omega) (by decide) holds_nil
  · exact cells_cons pointer (by address) (chunk_word rfl) <| cells_cons zero rfl (chunk_word rfl) cells_nil
  · obtain ⟨all, paid⟩ := paid counts
    have light := light counts
    have := light.few
    have := paid.free_le light (Nat.le_of_eq all)
    have := Nat.le_trans (tails_le (results.take k)) (Nat.le_trans (room_take results k) (paid.results_le light (Nat.le_of_eq all)))
    exact holds_notAbove w0 (by omega) (by decide) <|
      holds_notAbove (q := 32 * k + q2) (by number) (by omega) (by decide) <|
      holds_notAbove (q := 32 * k + q2 + 32 * k + q3) (by number) (by omega) (by decide) holds_nil
  rw [nothingTurn_is b]
  intro g' memory' after is size'
  have make := is.make (ws := [(out + 0x40 + 32 * results.length + T + 0x20, wordBytes (natWord 0)),
    (out + 0x40 + 32 * results.length + T, wordBytes (natWord 0)),
    (out + 0x40 + 32 * k, wordBytes (natWord (32 * results.length + T))),
    (0xc0 + 32 * k, wordBytes (natWord 0x60)), (0x60, wordBytes (natWord 0)), (0, memory)])
    (.cons (by address) (chunk_word rfl) <| .cons (by address) (chunk_word rfl) <|
      .cons (by address) (chunk_word (by number)) <| .cons (by address) (chunk_word rfl) <|
      .cons rfl (chunk_word rfl) <| .cons rfl (before_bytes hb size) .nil)
  have top : (wordBytes (natWord 0)).size = 0 ∨
      out + 0x40 + 32 * results.length + T + 0x20 + (wordBytes (natWord 0)).size ≤ memory'.size := make.fits (by inside)
  rw [size_wordBytes] at top
  refine encoded_next (name := name) (size := 0) more short free zero above kept start heads tails left (congrArg _ hT) (by rw [empty]; rfl)
    (by omega) (fun q bs holds at_ => make.holding ?_) (make.holding ?_) (make.holding ?_) (by rw [empty]; exact .empty)
    (make.holding ?_) ?_
    fun counts => ⟨(paid counts).1, (paid_next (price := 6500) after rfl counts (paid counts).2.gas).le (by omega), (paid counts).2.space,
      (paid counts).2.heard⟩
  · exact .skip (by apart) <| .skip (by apart) <| .skip (by apart) <|
      .old (.cell pointer <| .cell zero .base) (Make_grown make (by inside)) holds
  · rw [← hT]
    exact .skip (by apart) <| .skip (by apart) <| .hit (make.fits (by inside))
  · exact .skip (by apart) <| .hit (make.fits (by inside))
  · exact .hit (make.fits (by inside))
  · refine vals_cons ?_ <| vals_cons ?_ <| vals_cons w1 <| vals_cons ?_ <| vals_cons ?_ <| vals_cons eval_lit <| vals_cons ?_ <|
      vals_cons eval_lit <| vals_cons eval_lit <| vals_cons w4 vals_nil
    · number
    · number
    · number
    · number
    · number

/-- All results are encoded, and the code returns them. -/
theorem encoded_turn {n out g : Nat} (light : b = true → Light items c)
    (free : Holding memory 0x40 (wordBytes (natWord out)))
    (above : 0xc0 + 32 * results.length ≤ out)
    (near : out + 0x40 + 32 * results.length + (tailsOf results).size < 2 ^ 139)
    (start : Holding memory out (wordBytes (natWord 0x20) ++ wordBytes (natWord results.length)))
    (heads : Holding memory (out + 0x40) (headsOf (32 * results.length) results))
    (tails : Holding memory (out + 0x40 + 32 * results.length) (tailsOf results))
    (size : memory.size < 2 ^ 138)
    (left : Left M state substate whole c.done (.finish c.w c.logs (encodeArgs [.list (results.map .bytes)])))
    (paid : b = true → results.length = items.length ∧ Counted M items results out n g memory c) :
    (way b).Goes M (doing True M state substate whole) substate.logs places STEPS
      (Inv b M state substate whole items base) 0x4921 [natWord results.length, natWord (0xc0 + 32 * results.length),
        natWord results.length, natWord (out + 0x40 + 32 * results.length),
        natWord (out + 0x40 + 32 * results.length + (tailsOf results).size), natWord 0,
        natWord out, natWord 0xa0, natWord 0x420, name] memory g c := by
  obtain ⟨all, all_is⟩ : ∃ all, all = encodeArgs [.list (results.map .bytes)] := ⟨_, rfl⟩
  have all_size : all.size = 0x40 + 32 * results.length + (tailsOf results).size := by
    rw [all_is, output_eq, ByteArray.size_append, ByteArray.size_append, ByteArray.size_append, size_wordBytes, size_wordBytes,
      size_heads]
  have whole_ : Holding memory out all := by
    rw [all_is, output_eq]
    refine (start.append ?_).append ?_
    · rw [ByteArray.size_append, size_wordBytes, size_wordBytes]
      exact heads
    · rw [ByteArray.size_append, ByteArray.size_append, size_wordBytes, size_wordBytes, size_heads, ← Nat.add_assoc]
      exact tails
  have fits := whole_.fits
  obtain ⟨q, rfl⟩ : ∃ q, out = 0x60 + q := ⟨out - 0x60, by omega⟩
  refine ⟨encodedHead, (fun
      | 0 => natWord results.length | 1 => natWord (0xc0 + 32 * results.length)
      | 2 => natWord (0x60 + q + 0x40 + 32 * results.length) | 3 => natWord q | 4 => name | _ => 0),
    fun _ => all, ⟨rfl, by decide⟩, fun _ => Nat.le_trans (by show all.size ≤ 2 ^ 138; omega) (way_reply b), encoded_cheap b, fun e hold hw hb hr => ?_⟩
  have w0 : (W.var 0).eval M e = natWord results.length := hw 0 (by decide)
  have w1 : (W.var 1).eval M e = natWord (0xc0 + 32 * results.length) := hw 1 (by decide)
  have w2 : (W.var 2).eval M e = natWord (0x60 + q + 0x40 + 32 * results.length) := hw 2 (by decide)
  have w3 : (W.var 3).eval M e = natWord q := hw 3 (by decide)
  have w4 : (W.var 4).eval M e = name := hw 4 (by decide)
  have reply : e.b 2 = all := hr 2 (by decide) (by decide)
  have rs : (W.rsize 2).eval M e = natWord all.size := by rw [← reply]; exact eval_rsize
  have copied : (Chunk.data (.ret 2) (.lit 0) (.rsize 2)).all M e = all := chunk_reply (by rw [reply]; omega) reply
  refine ⟨⟨?_, holds_notAbove w3 (by omega) (by decide) holds_nil, ?_⟩, way_more fun counts => ?_, ?_⟩
  · refine (vals_cons w0 <| vals_cons w1 <| vals_cons w0 <| vals_cons w2 <| vals_cons ?_ <| vals_cons eval_lit <| vals_cons ?_ <|
      vals_cons eval_lit <| vals_cons eval_lit <| vals_cons w4 vals_nil).symm
    · number
    · number
  · exact cells_cons whole_ (by address) copied <| cells_cons free rfl (chunk_word (by number)) cells_nil
  · obtain ⟨count, paid⟩ := paid counts
    have light := light counts
    have := light.few
    have := paid.free_le light (Nat.le_of_eq count)
    have := Nat.le_trans (tails_le results) (paid.results_le light (Nat.le_of_eq count))
    exact holds_notAbove w3 (by omega) (by decide) <| holds_notAbove rs (by omega) (by decide) holds_nil
  rw [encodedTurn_is b]
  refine Does.finish rfl rfl ?_ left
  show (Chunk.data (.ret 2) (.lit 0) (.rsize 2)).all M e ++ ByteArray.empty = _
  rw [ByteArray.append_empty, copied, all_is]

/-! ## F-5 -/

/-- Each turn leads back to the invariant, or to the end that the script says. -/
theorem keep (light : b = true → Light items c) (call : CallOf CODE M) (short : items.length < 2 ^ 64)
    (inside : base + 32 * items.length ≤ M.calldata.size)
    (each : ∀ i (h : i < items.length), BytesAt M.calldata base (loadWord M.calldata (base + 32 * i) 32) items[i])
    {pc g : Nat} {stack : List U256} (size : memory.size < 2 ^ 138)
    (inv : Inv b M state substate whole items base pc stack memory g c) :
    (way b).Goes M (doing True M state substate whole) substate.logs places STEPS
      (Inv b M state substate whole items base) pc stack memory g c := by
  cases inv with
  | fill count low left paid => exact fill_turn light count short low size left paid
  | call count low above near kept left paid =>
    rcases Nat.lt_or_eq_of_le count with more | all
    · exact call_turn light call more short inside each low above near kept size left paid
    · exact called_turn light all short low above near kept size left paid
  | @encode results k out g memory c name count short free zero above near kept start heads tails left paid =>
    rcases Nat.lt_or_eq_of_le count with more | rfl
    · rcases kept k more (Nat.le_refl _) with ⟨pointer, empty⟩ | ⟨p, pointer, bottom, high, length, bytes⟩
      · exact nothing_turn light more short free zero above near kept start heads tails size pointer empty left paid
      · exact result_turn light more short free zero above near kept start heads tails size pointer bottom high length bytes
          left paid
    · rw [List.take_length] at near heads tails ⊢
      exact encoded_turn light free above near start heads tails size left paid

theorem starts {at_ : U256} (A : Args M.calldata 0xac9650d8 [at_]) (B : BytesListAt M.calldata 4 at_ items) (small : Small M e)
    (base_is : base = 4 + at_.toNat + 32) {now : Nat → ByteArray → Cfg → Prop}
    (paid : ∀ g memory c, now g memory c → b = true → SoFar M 1000 g memory c)
    (left : Left M state substate whole [] (batching M.currentTarget items [] #[] w)) :
    start.holds (Way.Back M e now (Inv b M state substate whole items base)) (doing True M state substate whole) M
      substate.logs e ⟨w, #[], []⟩ := by
  have a0 : (cd 4).eval M e = at_ := args_word A 0 rfl
  let C : ArrayAt M.calldata 4 at_ ((List.range items.length).map fun i => loadWord M.calldata (4 + at_.toNat + 32 + 32 * i) 32) :=
    ⟨B.near, by rw [List.length_map, List.length_range]; exact B.short,
      by rw [List.length_map, List.length_range]; exact B.fits, by rw [List.length_map, List.length_range]; exact B.count,
      fun i h => by rw [List.getElem_map, List.getElem_range]⟩
  have near := B.near
  have short := B.short
  have n : number.eval M e = natWord items.length := by
    have := array_length C a0
    rwa [List.length_map, List.length_range] at this
  have first : (plus 0x24 (cd 4)).eval M e = natWord base := by
    show BitVec.ofNat 256 0x24 + (cd 4).eval M e = _
    rw [a0, base_is]
    exact first_word near
  have after : ∀ memory', Mem.Is M e startWrites memory' → Low memory' (0xc0 + 32 * items.length) items.length := by
    intro memory' is
    have make := is.make (ws := [(0x40, wordBytes (natWord (0xc0 + 32 * items.length))),
      (0xa0, wordBytes (natWord items.length)), (0x80, wordBytes (natWord 0))])
      (.cons rfl (chunk_word (by number)) <| .cons rfl (chunk_word n) <| .cons rfl (chunk_word rfl) .nil)
    have top : (wordBytes (natWord items.length)).size = 0 ∨ 0xa0 + (wordBytes (natWord items.length)).size ≤ memory'.size :=
      make.fits (by inside)
    rw [size_wordBytes] at top
    refine ⟨make.holding (.hit (make.fits (by inside))), make.holding ?_, make.holding ?_, make.holding ?_⟩
    · exact .skip (by apart) <| .skip (by apart) <| .skip (by apart) <| .nothing (by omega)
    · exact .skip (by apart) <| .skip (by apart) <| .hit (make.fits (by inside))
    · exact .skip (by apart) <| .hit (make.fits (by inside))
  refine (Does.no (args_long A small rfl) <| .no (array_near C a0) <| .yes (array_start C a0 small.calldata) <|
    .no (array_short C a0) <| .no (array_inside C a0 small.calldata) <| .branch (fun some => ?_) fun none => ?_) left
  · intro left g memory' at_start is size'
    obtain ⟨m, count⟩ : ∃ m, 0 + m + 1 = items.length := ⟨items.length - 1, by
      have : items.length ≠ 0 := fun h => some (by rw [n, h]; rfl)
      omega⟩
    show Inv b M state substate whole items base 0x2f33 (List.map _ _) memory' g _
    rw [show List.map (W.eval M e) [.lit 0xc0, number, .lit 0xa0, .lit 0x80, .lit 0x60, number, plus 0x24 (cd 4), .lit 0x90f, sel] =
      [natWord (0xc0 + 32 * 0), natWord (m + 1), natWord 0xa0, natWord 0x80, natWord 0x60, natWord items.length, natWord base,
        natWord 0x90f, sel.eval M e] from
      vals_cons eval_lit <| vals_cons (n.trans (congrArg natWord (by omega))) <| vals_cons eval_lit <| vals_cons eval_lit <|
        vals_cons eval_lit <| vals_cons n <| vals_cons first <| vals_cons eval_lit <| vals_cons rfl vals_nil]
    exact .fill count (after _ is) left (paid _ _ _ at_start)
  · intro left g memory' at_start is size'
    have zero : items.length = 0 := by
      have h : natWord items.length = 0 := n.symm.trans none
      have := congrArg BitVec.toNat h
      rwa [word_toNat (by omega)] at this
    show Inv b M state substate whole items base 0x2f4d (List.map _ _) memory' g _
    rw [show List.map (W.eval M e) [.lit 0, .lit 0x80, .lit 0xa0, number, plus 0x24 (cd 4), .lit 0x90f, sel] =
      [natWord 0, natWord 0x80, natWord 0xa0, natWord items.length, natWord base, natWord 0x90f, sel.eval M e] from
      vals_cons eval_lit <| vals_cons eval_lit <| vals_cons eval_lit <| vals_cons n <| vals_cons first <| vals_cons eval_lit <|
        vals_cons rfl vals_nil]
    exact .call (results := []) (Nat.zero_le _) (after _ is) (Nat.le_refl _) (by omega) (fun _ h => nomatch h) left
      fun counts => ⟨(paid _ _ _ at_start counts).le (by omega), Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
        Nat.zero_le _⟩

end Batch

/-- The invariant at any gas. -/
theorem plain_back {now : Nat → ByteArray → Cfg → Prop} {bound : Nat → Prop} {I : Head.Inv} {s : SFrame}
    (h : Way.Back M e now I s c) (all : ∀ g memory, bound g → now g memory c) : Head.Back M e bound I s c :=
  fun g hg memory is size => h g memory (all g memory hg) is size

open Batch in
theorem multicall_follows {request : Request} {M : Msg} {state entry : TransactionState} {substate entrySubstate : Substate}
    {ended : Frame} (call : CallOf CODE M) (entered : Entered Spec.F M state substate entry entrySubstate)
    (hn : request.call.requirement = 5) (wf : WellFormed request M (.of entry M.currentTarget))
    (completed : Completed M state substate ended) :
    ∃ calls, Runs M state substate entry calls ended ∧
      Follows M state substate ended (poolScript request M (.of entry M.currentTarget)) calls := by
  obtain ⟨request, label⟩ := request
  cases request with
  | multicall items =>
    obtain ⟨at_, A, B⟩ := wf.decodes
    obtain ⟨rfl, rfl⟩ := entry_eq entered wf.value
    have has := has_of_args A
    have short := B.short
    have fits := B.fits
    obtain ⟨calls, stopped, runs, sent, ends, why⟩ := outcome_of_good call entered completed
      (Q := doing True M entry entrySubstate (poolScript ⟨.multicall items, label⟩ M (.of entry M.currentTarget)))
      fun calls last path => Head.good (n := STEPS) (k := STEPS) (stops := fun s => places.any fun pc => Nat.beq pc s.pc)
        (fits_of call) (holds_of call) (by decide) (by decide +kernel) (dests false)
        (I := Inv false M entry entrySubstate (poolScript ⟨.multicall items, label⟩ M (.of entry M.currentTarget)) items
          (4 + at_.toNat + 32))
        (fun pc _ stack memory g c _ size inv => (keep (b := false) (fun h => nomatch h) call short fits B.each size inv).plain)
        (fun e _ => known_hold (by decide) call wf.value has) doing_start (fun e hold => by
          refine ((start_is false).symm ▸ starts (b := false) (now := fun _ _ _ => True) A B
            (small_of call hold (by decide) (by decide)) rfl (fun _ _ _ _ h => nomatch h) .all).mono ?_
          exact fun _ _ back => plain_back back fun _ _ _ => trivial) path (by real_calls)
    exact ⟨calls, runs, follows_of_good sent ends why⟩
  | view v => cases v <;> cases hn
  | _ => cases hn

theorem f5_multicall : AavePoolEthImpl.f5_multicall := by
  rintro request M state entry substate entrySubstate ended call entered ⟨hn, wf⟩ completed
  obtain ⟨calls, runs, follows⟩ := multicall_follows call entered hn wf completed
  exact ⟨calls, runs, .inl follows⟩

/-- With 256 elements, the code uses less than 8,900,000 gas up to the head of the last turn. -/
theorem batch_paid {pc g : Nat} {stack : List U256} {items : List ByteArray} {base : Nat} (few : items.length ≤ 256)
    (inv : Batch.Inv true M state substate whole items base pc stack memory g c) : ∃ k ≤ 8900000, SoFar M k g memory c := by
  cases inv with
  | fill count low left paid => exact ⟨_, by omega, paid rfl⟩
  | call count low above near kept left paid => exact ⟨_, by omega, (paid rfl).gas⟩
  | encode count short free zero above near kept start heads tails left paid =>
    have := (paid rfl).1
    exact ⟨_, by omega, (paid rfl).2.gas⟩

open Batch in
/-- With 14,500,000 gas, a batch of at most 256 calls and 64 KiB in total ends as the script says. -/
theorem multicall_enough : EnoughFor ModestInAll 5 := by
  refine lively_of_lasts
    (fun _ _ _ _ _ _ _ call entered ⟨hn, wf, _⟩ completed => multicall_follows call entered hn wf completed) ?_
  rintro ⟨request, label⟩ M state entry substate entrySubstate call enough small entered ⟨hn, wf, affordable⟩ calls last path
    halted modest
  cases request with
  | multicall items =>
    obtain ⟨at_, A, B⟩ := wf.decodes
    obtain ⟨live, few, bytes⟩ := affordable
    have has := has_of_args A
    refine Way.ends (w := counting) (quiet := ModestInAll) (pcs := places) (n := STEPS) (m := STEPS) (static := True)
      (state := entry) (substate := entrySubstate) (whole := poolScript ⟨.multicall items, label⟩ M (.of entry M.currentTarget))
      (total := 8900000) (first := 1000) (stops := fun s => places.any fun pc => Nat.beq pc s.pc)
      (I := Inv true M entry entrySubstate (poolScript ⟨.multicall items, label⟩ M (.of entry M.currentTarget)) items
        (4 + at_.toNat + 32))
      (paced_fits call) (paced_holds small) (Nat.le_refl _) rfl rfl (by decide) live
      (Nat.le_trans (by decide) enough) (fun _ h => h.gas) (dests true) (fun _ _ _ _ _ inv => batch_paid few inv)
      (fun pc _ stack memory g c calm size inv => ?_) (fun e _ => known_hold (by decide) call wf.value has) start_cheap
      (fun e hold => ?_) path (paced_calls path (replies_inAll modest)) halted modest
    · obtain ⟨calls, modest⟩ := calm
      have heard : replies (c.done ++ calls) ≤ 2 ^ 16 := modest.replies
      rw [replies_append] at heard
      exact keep (b := true) (fun _ => ⟨few, bytes, by omega⟩) call B.short B.fits B.each (by
        have size : memory.size ≤ 380000 := size
        omega) inv
    · exact (start_is true).symm ▸ starts (b := true) A B (small_of call hold (by decide) (by decide)) rfl
        (fun _ _ _ paid _ => paid) .all
  | view v => cases v <;> cases hn
  | _ => cases hn

theorem f5_multicall_complete : AavePoolEthImpl.f5_multicall_complete := multicall_enough.finishes

end AaveV3EthereumVerify.Proofs.Pool
