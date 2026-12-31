import Weth9Verify.Proofs.Exec.Sound
import Weth9Verify.Proofs.Exec.Tree

/-!
# What WETH9 does with a call (`Weth9Verify.Proofs.Exec.Outcome`)

`act` says what the code does for each request, in the words of the specification. `run_TREE` proves
that the effect tree of the pinned bytes does exactly that, and `follows` that every real run does.
-/

set_option autoImplicit false

namespace Weth9Verify.Proofs.Exec

open EthLib.Base (Address U256 toAddressMasked)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open Weth9Verify.Evm
open Weth9Verify.Code.Weth9
open Weth9Verify.Spec.Weth9

/-- What the code does with a request. For any slot contents, `name` and `symbol` only read. -/
def act (msg : Msg) (store : Store) (wei : U256) : Action → Act
  | .deposit =>
    if msg.isStatic then .fault
    else .done true (credit msg.caller msg.value store) [depositEvent msg.caller msg.value] .empty
  | .withdraw wad =>
    if msg.value ≠ 0 then .revert
    else if store (balanceSlot msg.caller) < wad then .revert
    else if msg.isStatic then .fault
    else .pay true (debit msg.caller wad store) [] msg.caller.toU256 wad 1489 false
      fun flag store' _ =>
        if flag = 0 then .revert else .done false store' [withdrawalEvent msg.caller wad] .empty
  | .approve guy wad =>
    if msg.value ≠ 0 then .revert
    else if msg.isStatic then .fault
    else .done true (setAllowance msg.caller guy wad store) [approvalEvent msg.caller guy wad]
      (wordBytes 1#256)
  | .transferFrom src dst wad =>
    if msg.value ≠ 0 then .revert
    else if store (balanceSlot src) < wad then .revert
    else if src ≠ msg.caller ∧ store (allowanceSlot src msg.caller) ≠ UNLIMITED ∧
      store (allowanceSlot src msg.caller) < wad then .revert
    else if msg.isStatic then .fault
    else .done true (transferEffect msg.caller src dst wad store) [transferEvent src dst wad]
      (wordBytes 1#256)
  | .transfer dst wad =>
    if msg.value ≠ 0 then .revert
    else if store (balanceSlot msg.caller) < wad then .revert
    else if msg.isStatic then .fault
    else .done true (credit dst wad (debit msg.caller wad store))
      [transferEvent msg.caller dst wad] (wordBytes 1#256)
  | .totalSupply => if msg.value ≠ 0 then .revert else .done false store [] (wordBytes wei)
  | .balanceOf owner =>
    if msg.value ≠ 0 then .revert
    else .done false store [] (wordBytes (store (balanceSlot owner)))
  | .allowance owner spender =>
    if msg.value ≠ 0 then .revert
    else .done false store [] (wordBytes (store (allowanceSlot owner spender)))
  | .decimals =>
    if msg.value ≠ 0 then .revert
    else .done false store [] (wordBytes (store SLOT_DECIMALS &&& 0xff#256))
  | .name | .symbol => if msg.value ≠ 0 then .revert else .reads false store []

/-! ## The words that the tree computes -/

section

variable (ρ : Env) (σ : Store) (wei : U256)

theorem den_eSel : eSel.den ρ = calldataSelector ρ.msg.calldata := by
  show bitwiseAnd (BitVec.ofNat 256 0xffffffff)
    (EthLib.Execution.Evm.div (loadWord ρ.msg.calldata 0 32) (BitVec.ofNat 256 (2 ^ 224))) =
      bitwiseShr (BitVec.ofNat 256 224) (loadWord ρ.msg.calldata 0 32)
  generalize loadWord ρ.msg.calldata 0 32 = w
  apply BitVec.eq_of_toNat_eq
  have small : w.toNat / 2 ^ 224 < 2 ^ 32 := by
    have := w.isLt
    omega
  have hd : (EthLib.Execution.Evm.div w (BitVec.ofNat 256 (2 ^ 224))).toNat =
      w.toNat / 2 ^ 224 := by
    unfold EthLib.Execution.Evm.div
    rw [ite_eq_right (by decide), BitVec.toNat_ofNat]
    show w.toNat / 2 ^ 224 % 2 ^ 256 = _
    exact Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))
  have hs : (bitwiseShr (BitVec.ofNat 256 224) w).toNat = w.toNat / 2 ^ 224 := by
    unfold bitwiseShr
    simp [Nat.shiftRight_eq_div_pow]
  rw [hs]
  unfold bitwiseAnd
  rw [BitVec.toNat_and, hd]
  show 2 ^ 32 - 1 &&& w.toNat / 2 ^ 224 = _
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt small]

theorem den_eAddr (i : Nat) (hi : i < 3) :
    (eAddr i).den ρ = (addressArg ρ.msg.calldata i).toU256 := by
  show bitwiseAnd (BitVec.ofNat 256 MASK160) ((eWord i).den ρ) = _
  rw [and_mask160_eq]
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

theorem den_eWord (i : Nat) (hi : i < 3) : (eWord i).den ρ = wordArg ρ.msg.calldata i := by
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

theorem den_eBal {a : E} {who : Address} (h : a.den ρ = who.toU256) :
    (eBal a).den ρ = balanceSlot who := by
  show keccak (wordBytes (a.den ρ) ++ wordBytes (BitVec.ofNat 256 3)) = _
  rw [h]; rfl

theorem den_eAllow {o s : E} {owner spender : Address} (ho : o.den ρ = owner.toU256)
    (hs : s.den ρ = spender.toU256) : (eAllow o s).den ρ = allowanceSlot owner spender := by
  show keccak (wordBytes (s.den ρ) ++
    wordBytes (keccak (wordBytes (o.den ρ) ++ wordBytes (BitVec.ofNat 256 4)))) = _
  rw [ho, hs]; rfl

/-! ## Branches -/

theorem run_lt (c : Nat) (a b : E) (yes no : T) :
    (T.branch c (.bin .lt a b) yes no).run ρ σ wei =
      if a.den ρ < b.den ρ then yes.run ρ σ wei else no.run ρ σ wei := by
  show (if lessThan (a.den ρ) (b.den ρ) = 0 then _ else _) = _
  unfold lessThan
  by_cases h : (a.den ρ).toNat < (b.den ρ).toNat
  · rw [ite_eq_left h, ite_eq_right (by decide), ite_eq_left (BitVec.lt_def.mpr h)]
  · rw [ite_eq_right h, ite_eq_left rfl, ite_eq_right (fun g => h (BitVec.lt_def.mp g))]

theorem run_eq (c : Nat) (a b : E) (yes no : T) :
    (T.branch c (.bin .eq a b) yes no).run ρ σ wei =
      if a.den ρ = b.den ρ then yes.run ρ σ wei else no.run ρ σ wei := by
  show (if equal (a.den ρ) (b.den ρ) = 0 then _ else _) = _
  unfold equal
  by_cases h : a.den ρ = b.den ρ
  · rw [ite_eq_left h, ite_eq_right (by decide), ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_left rfl, ite_eq_right h]

theorem run_noValue (k : T) :
    (noValueT k).run ρ σ wei = if ρ.msg.value ≠ 0 then .revert else k.run ρ σ wei := by
  show (if ρ.msg.value = 0 then _ else _) = _
  by_cases h : ρ.msg.value = 0
  · rw [ite_eq_left h, ite_eq_right (fun g => g h)]
  · rw [ite_eq_right h, ite_eq_left h]; rfl

/-! ## Writes and logs -/

variable {ρ}

theorem run_static {t : T} (static : ρ.msg.isStatic = true) (c : Nat) (slot value : E) :
    (T.sstore c slot value t).run ρ σ wei = .fault := by
  show (if ρ.msg.isStatic = true then _ else _) = _
  exact ite_eq_left static

theorem run_sstore {t : T} (dynamic : ρ.msg.isStatic = false) (c : Nat) (slot value : E) :
    (T.sstore c slot value t).run ρ σ wei =
      (t.run ρ (σ.set (slot.den ρ) (value.den ρ)) wei).after true [] := by
  show (if ρ.msg.isStatic = true then _ else _) = _
  exact ite_eq_right (by rw [dynamic]; exact Bool.false_ne_true)

theorem run_log {t : T} (dynamic : ρ.msg.isStatic = false) (c : Nat) (topics data : List E) :
    (T.log c topics data t).run ρ σ wei =
      (t.run ρ σ wei).after false [logOf ρ topics data] := by
  show (if ρ.msg.isStatic = true then _ else _) = _
  exact ite_eq_right (by rw [dynamic]; exact Bool.false_ne_true)

/-- The symbolic log is an event of the specification. -/
theorem logOf_event (t : U256) {args : List E} {accounts : List Address} {wad : E} {w : U256}
    (h : args.map (E.den ρ) = accounts.map Address.toU256) (hw : wad.den ρ = w) :
    logOf ρ (.lit t.toNat :: args) [wad] = event t accounts w := by
  unfold logOf event
  have topic : (E.lit t.toNat).den ρ = t := by
    show BitVec.ofNat 256 t.toNat = t
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have rest : args.map (fun t => EthLib.Base.U256.toBeBytes (t.den ρ)) =
      accounts.map fun account => EthLib.Base.U256.toBeBytes account.toU256 := by
    have := congrArg (List.map EthLib.Base.U256.toBeBytes) h
    rwa [List.map_map, List.map_map] at this
  have data : bytesOf ([wad].map (E.den ρ)) = wordBytes w := by
    rw [List.map_cons, hw]
    exact ByteArray.append_empty
  rw [List.map_cons, topic, rest, data]

/-! ## The functions -/

theorem run_deposit : depositT.run ρ σ wei =
    if ρ.msg.isStatic then .fault
    else .done true (credit ρ.msg.caller ρ.msg.value σ)
      [depositEvent ρ.msg.caller ρ.msg.value] .empty := by
  show T.run _ (ρ.bind 0 (σ ((eBal .caller).den ρ))) σ wei = _
  rw [den_eBal ρ (who := ρ.msg.caller) rfl]
  generalize hρ : ρ.bind 0 (σ (balanceSlot ρ.msg.caller)) = ρ'
  have msg : ρ'.msg = ρ.msg := by rw [← hρ]; rfl
  have word : (E.var 0).den ρ' = σ (balanceSlot ρ.msg.caller) := by
    rw [← hρ]; exact E.den_bind_self ..
  by_cases static : ρ.msg.isStatic = true
  · rw [ite_eq_left static, run_static σ wei (by rw [msg]; exact static)]
  · rw [ite_eq_right static]
    have dynamic : ρ'.msg.isStatic = false := by rw [msg]; simpa using static
    rw [run_sstore σ wei dynamic, run_log _ wei dynamic,
      logOf_event TOPIC_DEPOSIT (accounts := [ρ.msg.caller]) (w := ρ.msg.value)
        (by show [ρ'.msg.caller.toU256] = _; rw [msg]; rfl) (by show ρ'.msg.value = _; rw [msg]),
      den_eBal ρ' (who := ρ.msg.caller) (by show ρ'.msg.caller.toU256 = _; rw [msg])]
    show Act.done true (σ.set _ ((E.var 0).den ρ' + ρ'.msg.value)) _ _ = _
    rw [word, msg]
    rfl

/-- An `SLOAD` binds the word of the slot, and leaves the message. -/
theorem run_sload (c n : Nat) {slot : E} {key : U256} (h : slot.den ρ = key) (k : T) :
    (T.sload c n slot k).run ρ σ wei = k.run (ρ.bind n (σ key)) σ wei := by
  rw [← h]; rfl

/-- The debit, the credit and the event of a transfer. -/
theorem run_move {src dst wad : E} {msg : Msg} {from' dst' : Address} {w : U256}
    (hs : ∀ ρ : Env, ρ.msg = msg → src.den ρ = from'.toU256)
    (hd : ∀ ρ : Env, ρ.msg = msg → dst.den ρ = dst'.toU256)
    (hw : ∀ ρ : Env, ρ.msg = msg → wad.den ρ = w) (h : ρ.msg = msg) (c n out : Nat) :
    (moveT c n src dst wad out).run ρ σ wei =
      if msg.isStatic then .fault
      else .done true (credit dst' w (debit from' w σ)) [transferEvent from' dst' w]
        (wordBytes 1#256) := by
  unfold moveT
  rw [run_sload σ wei c n (den_eBal ρ (hs ρ h))]
  generalize hρ₁ : ρ.bind n (σ (balanceSlot from')) = ρ₁
  have msg₁ : ρ₁.msg = msg := by rw [← hρ₁]; exact h
  have word₁ : (E.var n).den ρ₁ = σ (balanceSlot from') := by
    rw [← hρ₁]; exact E.den_bind_self ..
  by_cases static : msg.isStatic = true
  · rw [ite_eq_left static, run_static σ wei (by rw [msg₁]; exact static)]
  · rw [ite_eq_right static]
    have dynamic₁ : ρ₁.msg.isStatic = false := by rw [msg₁]; simpa using static
    have debited : (E.bin .sub (.var n) wad).den ρ₁ = σ (balanceSlot from') - w := by
      show (E.var n).den ρ₁ - wad.den ρ₁ = _
      rw [word₁, hw ρ₁ msg₁]
    rw [run_sstore σ wei dynamic₁, den_eBal ρ₁ (hs ρ₁ msg₁), debited]
    change ((T.sload 2207 (n + 1) (eBal dst) _).run ρ₁ (debit from' w σ) wei).after true [] = _
    rw [run_sload _ wei 2207 (n + 1) (den_eBal ρ₁ (hd ρ₁ msg₁))]
    generalize hρ₂ : ρ₁.bind (n + 1) (debit from' w σ (balanceSlot dst')) = ρ₂
    have msg₂ : ρ₂.msg = msg := by rw [← hρ₂]; exact msg₁
    have word₂ : (E.var (n + 1)).den ρ₂ = debit from' w σ (balanceSlot dst') := by
      rw [← hρ₂]; exact E.den_bind_self ..
    have dynamic₂ : ρ₂.msg.isStatic = false := by rw [msg₂]; simpa using static
    have credited : (E.bin .add (.var (n + 1)) wad).den ρ₂ =
        debit from' w σ (balanceSlot dst') + w := by
      show (E.var (n + 1)).den ρ₂ + wad.den ρ₂ = _
      rw [word₂, hw ρ₂ msg₂]
    rw [run_sstore _ wei dynamic₂, den_eBal ρ₂ (hd ρ₂ msg₂), credited, run_log _ wei dynamic₂,
      logOf_event TOPIC_TRANSFER (accounts := [from', dst']) (w := w)
        (by rw [List.map_cons, List.map_cons, hs ρ₂ msg₂, hd ρ₂ msg₂]; rfl) (hw ρ₂ msg₂)]
    show Act.done true _ _ (bytesOf [BitVec.ofNat 256 1]) = _
    rw [show bytesOf [BitVec.ofNat 256 1] = wordBytes 1#256 from ByteArray.append_empty]
    rfl

/-- The body of `transferFrom` and `transfer`. -/
theorem run_transferBody {src dst wad : E} {msg : Msg} {from' dst' : Address} {w : U256}
    (hs : ∀ ρ : Env, ρ.msg = msg → src.den ρ = from'.toU256)
    (hd : ∀ ρ : Env, ρ.msg = msg → dst.den ρ = dst'.toU256)
    (hw : ∀ ρ : Env, ρ.msg = msg → wad.den ρ = w) (h : ρ.msg = msg) (c out : Nat) :
    (transferT c src dst wad out).run ρ σ wei =
      if σ (balanceSlot from') < w then .revert
      else if from' ≠ msg.caller ∧ σ (allowanceSlot from' msg.caller) ≠ UNLIMITED ∧
        σ (allowanceSlot from' msg.caller) < w then .revert
      else if msg.isStatic then .fault
      else .done true (transferEffect msg.caller from' dst' w σ) [transferEvent from' dst' w]
        (wordBytes 1#256) := by
  unfold transferT
  rw [run_sload σ wei c 0 (den_eBal ρ (hs ρ h))]
  generalize hρ₁ : ρ.bind 0 (σ (balanceSlot from')) = ρ₁
  have msg₁ : ρ₁.msg = msg := by rw [← hρ₁]; exact h
  have word₁ : (E.var 0).den ρ₁ = σ (balanceSlot from') := by
    rw [← hρ₁]; exact E.den_bind_self ..
  have who : ∀ ρ : Env, ρ.msg = msg → E.caller.den ρ = msg.caller.toU256 := by
    intro ρ h; show ρ.msg.caller.toU256 = _; rw [h]
  rw [run_lt, word₁, hw ρ₁ msg₁]
  by_cases low : σ (balanceSlot from') < w
  · rw [ite_eq_left low, ite_eq_left low]; rfl
  rw [ite_eq_right low, ite_eq_right low, run_eq, hs ρ₁ msg₁, who ρ₁ msg₁]
  by_cases own : from' = msg.caller
  · rw [ite_eq_left (by rw [own]), ite_eq_right (fun g => g.1 own),
      run_move σ wei hs hd hw msg₁]
    have spend : spendAllowance msg.caller from' w σ = σ := ite_eq_right fun g => g.1 own
    unfold transferEffect
    rw [spend]
  have differ : from'.toU256 ≠ msg.caller.toU256 := by
    intro g
    have := congrArg toAddressMasked g
    rw [EthLib.Base.toAddressMasked_toU256, EthLib.Base.toAddressMasked_toU256] at this
    exact own this
  rw [ite_eq_right differ,
    run_sload σ wei 2287 1 (den_eAllow ρ₁ (hs ρ₁ msg₁) (who ρ₁ msg₁))]
  generalize hρ₂ : ρ₁.bind 1 (σ (allowanceSlot from' msg.caller)) = ρ₂
  have msg₂ : ρ₂.msg = msg := by rw [← hρ₂]; exact msg₁
  have word₂ : (E.var 1).den ρ₂ = σ (allowanceSlot from' msg.caller) := by
    rw [← hρ₂]; exact E.den_bind_self ..
  have limit : (E.lit (2 ^ 256 - 1)).den ρ₂ = UNLIMITED := by
    show BitVec.ofNat 256 (2 ^ 256 - 1) = UNLIMITED
    decide
  rw [run_eq, word₂, limit]
  by_cases free : σ (allowanceSlot from' msg.caller) = UNLIMITED
  · rw [ite_eq_left free, ite_eq_right (fun g => g.2.1 free), run_move σ wei hs hd hw msg₂]
    have spend : spendAllowance msg.caller from' w σ = σ := ite_eq_right fun g => g.2 free
    unfold transferEffect
    rw [spend]
  rw [ite_eq_right free,
    run_sload σ wei 2285 2 (den_eAllow ρ₂ (hs ρ₂ msg₂) (who ρ₂ msg₂))]
  generalize hρ₃ : ρ₂.bind 2 (σ (allowanceSlot from' msg.caller)) = ρ₃
  have msg₃ : ρ₃.msg = msg := by rw [← hρ₃]; exact msg₂
  have word₃ : (E.var 2).den ρ₃ = σ (allowanceSlot from' msg.caller) := by
    rw [← hρ₃]; exact E.den_bind_self ..
  rw [run_lt, word₃, hw ρ₃ msg₃]
  by_cases short : σ (allowanceSlot from' msg.caller) < w
  · rw [ite_eq_left short, ite_eq_left ⟨own, free, short⟩]; rfl
  rw [ite_eq_right short, ite_eq_right (fun g => short g.2.2),
    run_sload σ wei 2295 3 (den_eAllow ρ₃ (hs ρ₃ msg₃) (who ρ₃ msg₃))]
  generalize hρ₄ : ρ₃.bind 3 (σ (allowanceSlot from' msg.caller)) = ρ₄
  have msg₄ : ρ₄.msg = msg := by rw [← hρ₄]; exact msg₃
  have word₄ : (E.var 3).den ρ₄ = σ (allowanceSlot from' msg.caller) := by
    rw [← hρ₄]; exact E.den_bind_self ..
  by_cases static : msg.isStatic = true
  · rw [ite_eq_left static, run_static σ wei (by rw [msg₄]; exact static)]
  rw [ite_eq_right static]
  have dynamic₄ : ρ₄.msg.isStatic = false := by rw [msg₄]; simpa using static
  have less : (E.bin .sub (.var 3) wad).den ρ₄ = σ (allowanceSlot from' msg.caller) - w := by
    show (E.var 3).den ρ₄ - wad.den ρ₄ = _
    rw [word₄, hw ρ₄ msg₄]
  rw [run_sstore σ wei dynamic₄, den_eAllow ρ₄ (hs ρ₄ msg₄) (who ρ₄ msg₄), less,
    run_move _ wei hs hd hw msg₄, ite_eq_right static]
  have spend : spendAllowance msg.caller from' w σ =
      σ.set (allowanceSlot from' msg.caller) (σ (allowanceSlot from' msg.caller) - w) :=
    ite_eq_left ⟨own, free⟩
  unfold transferEffect
  rw [spend]
  rfl

theorem den_caller (ρ : Env) : E.caller.den ρ = ρ.msg.caller.toU256 := rfl

theorem run_approve : approveT.run ρ σ wei =
    if ρ.msg.isStatic then .fault
    else .done true
      (setAllowance ρ.msg.caller (addressArg ρ.msg.calldata 0) (wordArg ρ.msg.calldata 1) σ)
      [approvalEvent ρ.msg.caller (addressArg ρ.msg.calldata 0) (wordArg ρ.msg.calldata 1)]
      (wordBytes 1#256) := by
  unfold approveT
  by_cases static : ρ.msg.isStatic = true
  · rw [ite_eq_left static, run_static σ wei static]
  · rw [ite_eq_right static]
    have dynamic : ρ.msg.isStatic = false := by simpa using static
    rw [run_sstore σ wei dynamic, run_log _ wei dynamic,
      den_eAllow ρ (den_caller ρ) (den_eAddr ρ 0 (by decide)), den_eWord ρ 1 (by decide),
      logOf_event TOPIC_APPROVAL (accounts := [ρ.msg.caller, addressArg ρ.msg.calldata 0])
        (w := wordArg ρ.msg.calldata 1)
        (by rw [List.map_cons, List.map_cons, den_eAddr ρ 0 (by decide)]; rfl)
        (den_eWord ρ 1 (by decide))]
    show Act.done true _ _ (bytesOf [BitVec.ofNat 256 1]) = _
    rw [show bytesOf [BitVec.ofNat 256 1] = wordBytes 1#256 from ByteArray.append_empty]
    rfl

theorem run_withdraw : withdrawT.run ρ σ wei =
    if σ (balanceSlot ρ.msg.caller) < wordArg ρ.msg.calldata 0 then .revert
    else if ρ.msg.isStatic then .fault
    else .pay true (debit ρ.msg.caller (wordArg ρ.msg.calldata 0) σ) [] ρ.msg.caller.toU256
      (wordArg ρ.msg.calldata 0) 1489 false
      fun flag store' _ =>
        if flag = 0 then .revert
        else .done false store' [withdrawalEvent ρ.msg.caller (wordArg ρ.msg.calldata 0)]
          .empty := by
  unfold withdrawT
  rw [run_sload σ wei 2245 0 (den_eBal ρ (den_caller ρ))]
  generalize hρ₁ : ρ.bind 0 (σ (balanceSlot ρ.msg.caller)) = ρ₁
  have msg₁ : ρ₁.msg = ρ.msg := by rw [← hρ₁]; rfl
  have word₁ : (E.var 0).den ρ₁ = σ (balanceSlot ρ.msg.caller) := by
    rw [← hρ₁]; exact E.den_bind_self ..
  rw [run_lt, word₁, den_eWord ρ₁ 0 (by decide), msg₁]
  by_cases low : σ (balanceSlot ρ.msg.caller) < wordArg ρ.msg.calldata 0
  · rw [ite_eq_left low, ite_eq_left low]; rfl
  rw [ite_eq_right low, ite_eq_right low,
    run_sload σ wei 2205 1 (den_eBal ρ₁ (by rw [den_caller, msg₁]))]
  generalize hρ₂ : ρ₁.bind 1 (σ (balanceSlot ρ.msg.caller)) = ρ₂
  have msg₂ : ρ₂.msg = ρ.msg := by rw [← hρ₂]; exact msg₁
  have word₂ : (E.var 1).den ρ₂ = σ (balanceSlot ρ.msg.caller) := by
    rw [← hρ₂]; exact E.den_bind_self ..
  by_cases static : ρ.msg.isStatic = true
  · rw [ite_eq_left static, run_static σ wei (by rw [msg₂]; exact static)]
  rw [ite_eq_right static]
  have dynamic₂ : ρ₂.msg.isStatic = false := by rw [msg₂]; simpa using static
  have less : (E.bin .sub (.var 1) (eWord 0)).den ρ₂ =
      σ (balanceSlot ρ.msg.caller) - wordArg ρ.msg.calldata 0 := by
    show (E.var 1).den ρ₂ - (eWord 0).den ρ₂ = _
    rw [word₂, den_eWord ρ₂ 0 (by decide), msg₂]
  rw [run_sstore σ wei dynamic₂, den_eBal ρ₂ (who := ρ.msg.caller) (by rw [den_caller, msg₂]),
    less]
  change ((T.call 50069 2 .caller (eWord 0) _).run ρ₂
    (debit ρ.msg.caller (wordArg ρ.msg.calldata 0) σ) wei).after true [] = _
  show Act.after true [] (if ρ₂.msg.isStatic = true ∧ _ then _ else _) = _
  rw [ite_eq_right (by rw [dynamic₂]; exact fun g => Bool.false_ne_true g.1)]
  show Act.pay true _ [] (E.caller.den ρ₂) ((eWord 0).den ρ₂) _ _ _ = _
  rw [den_caller, den_eWord ρ₂ 0 (by decide), msg₂]
  refine congrArg _ ?_
  funext flag store' wei'
  show (if (E.var 2).den (ρ₂.bind 2 flag) = 0 then T.run _ _ _ _ else T.run _ _ _ _) = _
  rw [E.den_bind_self]
  by_cases failed : flag = 0
  · rw [ite_eq_left failed, ite_eq_left failed]; rfl
  · have dynamic₃ : (ρ₂.bind 2 flag).msg.isStatic = false := dynamic₂
    rw [ite_eq_right failed, ite_eq_right failed, run_log _ wei' dynamic₃,
      logOf_event TOPIC_WITHDRAWAL (accounts := [ρ.msg.caller]) (w := wordArg ρ.msg.calldata 0)
        (by show [ρ₂.msg.caller.toU256] = _; rw [msg₂]; rfl)
        (by rw [den_eWord _ 0 (by decide), Env.bind_msg, msg₂])]
    rfl

theorem run_totalSupply : totalSupplyT.run ρ σ wei = .done false σ [] (wordBytes wei) := by
  show Act.done false σ [] (bytesOf [(E.var 0).den (ρ.bind 0 wei)]) = _
  rw [E.den_bind_self]
  exact congrArg _ ByteArray.append_empty

theorem run_balanceOf : balanceOfT.run ρ σ wei =
    .done false σ [] (wordBytes (σ (balanceSlot (addressArg ρ.msg.calldata 0)))) := by
  unfold balanceOfT
  rw [run_sload σ wei 2235 0 (den_eBal ρ (den_eAddr ρ 0 (by decide)))]
  show Act.done false σ [] (bytesOf [(E.var 0).den (ρ.bind 0 _)]) = _
  rw [E.den_bind_self]
  exact congrArg _ ByteArray.append_empty

theorem run_allowance : allowanceT.run ρ σ wei =
    .done false σ []
      (wordBytes (σ (allowanceSlot (addressArg ρ.msg.calldata 0) (addressArg ρ.msg.calldata 1)))) :=
  by
  unfold allowanceT
  rw [run_sload σ wei 2330 0
    (den_eAllow ρ (den_eAddr ρ 0 (by decide)) (den_eAddr ρ 1 (by decide)))]
  show Act.done false σ [] (bytesOf [(E.var 0).den (ρ.bind 0 _)]) = _
  rw [E.den_bind_self]
  exact congrArg _ ByteArray.append_empty

theorem run_decimals : decimalsT.run ρ σ wei =
    .done false σ [] (wordBytes (σ SLOT_DECIMALS &&& 0xff#256)) := by
  unfold decimalsT
  rw [run_sload σ wei 2125 0 (key := SLOT_DECIMALS) rfl]
  show Act.done false σ [] (bytesOf [BitVec.ofNat 256 0xff &&& (E.var 0).den (ρ.bind 0 _)]) = _
  rw [E.den_bind_self, BitVec.and_comm]
  exact congrArg _ ByteArray.append_empty

theorem run_string (slot long copied ret : Nat)
    (mem : readsOnly (longPoint long slot ret) = true)
    (mem' : readsOnly (copiedPoint copied ret) = true) :
    (stringT slot long copied ret).run ρ σ wei = .reads false σ [] := by
  unfold stringT
  show (if _ then (if readsOnly (copiedPoint copied ret) = true then _ else _) else
    if _ then (if readsOnly (copiedPoint copied ret) = true then _ else _) else
      (if readsOnly (longPoint long slot ret) = true then _ else _)) = _
  rw [mem, mem']
  split
  · rfl
  · split <;> rfl

theorem run_name : (stringT 0 0x0554 0x00d9 0x00cc).run ρ σ wei = .reads false σ [] := by
  have all := stringPoints
  simp only [STRING_POINTS, List.all_cons, Bool.and_eq_true] at all
  exact run_string σ wei _ _ _ _ all.1 all.2.1

theorem run_symbol : (stringT 1 0x0ba7 0x0302 0x02f5).run ρ σ wei = .reads false σ [] := by
  have all := stringPoints
  simp only [STRING_POINTS, List.all_cons, Bool.and_eq_true] at all
  exact run_string σ wei _ _ _ _ all.2.2.1 all.2.2.2.1

end

/-! ## The dispatcher -/

/-- One test of the dispatcher. -/
theorem run_test {ρ : Env} (σ : Store) (wei : U256) (c n : Nat) (yes no : T) :
    (T.branch c (.bin .eq (.lit n) eSel) yes no).run ρ σ wei =
      if BitVec.ofNat 256 n = calldataSelector ρ.msg.calldata then yes.run ρ σ wei
      else no.run ρ σ wei := by
  rw [run_eq, den_eSel]; rfl

/-- **What the pinned bytes do.** The effect tree does for each request what `act` says. -/
theorem run_TREE (ρ : Env) (σ : Store) (wei : U256) (size : ρ.msg.calldata.size < 2 ^ 256) :
    TREE.run ρ σ wei = act ρ.msg σ wei (decode ρ.msg.calldata) := by
  unfold TREE
  have hs : (E.cdsize.den ρ < (E.lit 4).den ρ) ↔ ρ.msg.calldata.size < 4 := by
    show BitVec.ofNat 256 _ < BitVec.ofNat 256 4 ↔ _
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt size]
    rfl
  rw [run_lt]
  by_cases short : ρ.msg.calldata.size < 4
  · rw [ite_eq_left (hs.mpr short), run_deposit]
    unfold decode
    rw [ite_eq_left short]
    rfl
  rw [ite_eq_right (fun g => short (hs.mp g))]
  unfold decode
  rw [ite_eq_right short]
  simp only [functionsT, dispatchT, run_test, run_noValue, run_name, run_symbol, run_approve,
    run_totalSupply, run_withdraw, run_decimals, run_balanceOf, run_allowance, run_deposit]
  rw [run_transferBody σ wei (msg := ρ.msg) (fun ρ' h => by rw [den_eAddr ρ' 0 (by decide), h])
      (fun ρ' h => by rw [den_eAddr ρ' 1 (by decide), h])
      (fun ρ' h => by rw [den_eWord ρ' 2 (by decide), h]) rfl,
    run_transferBody σ wei (msg := ρ.msg) (fun ρ' h => by rw [den_caller, h])
      (fun ρ' h => by rw [den_eAddr ρ' 0 (by decide), h])
      (fun ρ' h => by rw [den_eWord ρ' 1 (by decide), h]) rfl]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  generalize calldataSelector ρ.msg.calldata = sel
  by_cases h₁ : sel = SEL_NAME
  · subst h₁; simp (decide := true) only [ite_true, ite_false, act, ite_self]
  by_cases h₂ : sel = SEL_APPROVE
  · subst h₂; simp (decide := true) only [ite_true, ite_false, act]
  by_cases h₃ : sel = SEL_TOTAL_SUPPLY
  · subst h₃; simp (decide := true) only [ite_true, ite_false, act]
  by_cases h₄ : sel = SEL_TRANSFER_FROM
  · subst h₄; simp (decide := true) only [ite_true, ite_false, act]
  by_cases h₅ : sel = SEL_WITHDRAW
  · subst h₅; simp (decide := true) only [ite_true, ite_false, act]
  by_cases h₆ : sel = SEL_DECIMALS
  · subst h₆; simp (decide := true) only [ite_true, ite_false, act]
  by_cases h₇ : sel = SEL_BALANCE_OF
  · subst h₇; simp (decide := true) only [ite_true, ite_false, act]
  by_cases h₈ : sel = SEL_SYMBOL
  · subst h₈; simp (decide := true) only [ite_true, ite_false, act, ite_self]
  by_cases h₉ : sel = SEL_TRANSFER
  · subst h₉
    have own (wad : U256) : spendAllowance ρ.msg.caller ρ.msg.caller wad σ = σ :=
      ite_eq_right fun g => g.1 rfl
    simp (decide := true) only [ite_true, ite_false, act, transferEffect, own, ne_eq,
      not_true_eq_false, false_and]
  by_cases h₁₀ : sel = SEL_DEPOSIT
  · subst h₁₀; simp (decide := true) only [ite_true, ite_false, act]
  by_cases h₁₁ : sel = SEL_ALLOWANCE
  · subst h₁₁; simp (decide := true) only [ite_true, ite_false, act]
  simp only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, ite_false, act, @eq_comm _ _ sel]

/-- The environment of a message, before anything is read. -/
def Env.start (msg : Msg) : Env := ⟨msg, fun _ => 0⟩

/-- The first frame of a call to WETH9 matches the first symbolic frame. -/
theorem rel_start {msg : Msg} (code : msg.code = CODE) (entry : TransactionState) (sub : Substate)
    (gas : Nat) : Rel (.start msg) .start (startFrame msg entry sub gas) where
  running := rfl
  error := rfl
  output := rfl
  code := code
  dests := by show validJumpDestinations msg.code = _; rw [code]
  message := rfl
  pc := rfl
  stack := rfl
  memory := rfl
  facts := fun _ h => by cases h

/-- A real call follows any tree that the executor gives from the start. -/
theorem follows_tree {fuel : Nat} {K : List (Nat × Nat)} {t : T} (computed : exec K fuel .start = t)
    {msg : Msg} (calls : CallsWeth msg) (entry : TransactionState) (sub : Substate) (gas : Nat)
    (known : Knows K (storeOf entry)) :
    Follows (t.run (.start msg) (storeOf entry) (weiOf entry)) t.writes t.gas
      (startFrame msg entry sub gas) := by
  subst computed
  exact exec_sound K fuel (rel_start calls.1 entry sub gas) calls.2.currentTarget known

/-- **Every real call follows `act`**: at any gas, in any state, and with any callee. -/
theorem follows {msg : Msg} (calls : CallsWeth msg) (entry : TransactionState) (sub : Substate)
    (gas : Nat) :
    Follows (act msg (storeOf entry) (weiOf entry) (decode msg.calldata)) true 82278
      (startFrame msg entry sub gas) := by
  have h := follows_tree exec_eq_tree calls entry sub gas (knows_nil _)
  rw [run_TREE (.start msg) (storeOf entry) (weiOf entry) calls.2.calldata, gas_TREE] at h
  exact h.mono (fun _ => rfl) (Nat.le_refl _)

end Weth9Verify.Proofs.Exec
