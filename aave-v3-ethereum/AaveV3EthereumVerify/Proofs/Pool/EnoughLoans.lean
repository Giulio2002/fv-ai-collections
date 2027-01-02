import AaveV3EthereumVerify.Proofs.Pool.Enough
import AaveV3EthereumVerify.Proofs.Pool.Loans

/-!
# `flashLoan` gets to its end (`AaveV3EthereumVerify.Proofs.Pool.EnoughLoans`)

The code asks two questions, and then copies three arrays, word by word. An `ACLManager` that burns nearly all the gas leaves
too little for the copies, and it may be the last callee. So `Modest` is not enough here. `f15_flash_loan_complete` asks for
`ModestInAll`, where all callees together use at most `2 ^ 22` gas. Then the gas is enough: each array has at most `2 ^ 11`
elements, each turn of a loop costs at most 200 gas, and memory stays below 700,000 bytes.
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Base (U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks (Log)
open AaveV3EthereumVerify.Evm
open AaveV3EthereumVerify.Spec
open AaveV3EthereumVerify.Spec.AavePoolEthImpl
open AaveV3EthereumVerify.Proofs.Sym
open AaveV3EthereumVerify.Code.AavePoolEthImpl

variable {M : Msg} {e : Env}

namespace Loan

/-- The lengths of the arrays and of the `bytes`, and how much memory the two replies take. -/
def small (i : Nat) : Facts :=
  [notAbove (2 ^ 16) (.var (20 + i)), notAbove 2048 (.var (23 + i)), notAbove 2048 (.var (25 + i)),
    notAbove 2048 (.var (27 + i)), notAbove (2 ^ 17 + 64) (.var (32 + i))]

/-- The three loops of the safety proof. Variable 1 is the address of the next element, and variable `33 + i` says how many
bytes the loops have written. -/
def loop1 : Paced where
  point := { point1 with facts := small 0, ranges := [] }
  counter := .var 0
  limit := .var 27
  most := 2048
  each := 200
  rest := 830000
  ramps := [(.var 1, 0x240, 0x20), (.var 33, 0, 0x20)]

def loop2 : Paced where
  point := { point2 with facts := small 1, ranges := [] }
  counter := .var 0
  limit := .var 26
  most := 2048
  each := 200
  rest := 415000
  ramps := [(.var 1, 0x10260, 0x20), (.var 34, 0x10020, 0x20)]

def loop3 : Paced where
  point := { point3 with facts := small 1, ranges := [] }
  counter := .var 0
  limit := .var 24
  most := 2048
  each := 200
  rest := 0
  ramps := [(.var 1, 0x20280, 0x20), (.var 34, 0x20040, 0x20)]

def loops : List Paced := [loop1, loop2, loop3]

/-- What the executor may use of the message. -/
def smallArgs : Facts :=
  [notAbove 2048 (count 0x24), notAbove 2048 (count 0x44), notAbove 2048 (count 0x64), notAbove (2 ^ 16) (count 0xa4)] ++
    known 0xab9c4b5d

theorem loops_made : Paced.made (paced (2 ^ 20) (2 ^ 21)) loops = true := by decide +kernel

theorem loops_first : Paced.startTest (paced (2 ^ 20) (2 ^ 21)) loops STEPS 1400000 700000 true true smallArgs = true := by
  decide +kernel

theorem loops_turn1 : Paced.turnTest (paced (2 ^ 20) (2 ^ 21)) loops STEPS 700000 true true 0 = true := by decide +kernel

theorem loops_turn2 : Paced.turnTest (paced (2 ^ 20) (2 ^ 21)) loops STEPS 700000 true true 1 = true := by decide +kernel

theorem loops_turn3 : Paced.turnTest (paced (2 ^ 20) (2 ^ 21)) loops STEPS 700000 true true 2 = true := by decide +kernel

end Loan

theorem gas_inAll {calls : List OutCall} (h : ModestInAll calls) : uses calls.dropLast ≤ 2 ^ 22 := by
  refine Nat.le_trans ?_ h.gas
  unfold uses
  cases calls with
  | nil => exact Nat.le_refl _
  | cons c rest =>
    have split := List.dropLast_append_getLast (List.cons_ne_nil c rest)
    have : ((c :: rest).map fun c => c.message.gas - c.ended.gas).sum =
        ((c :: rest).dropLast.map fun c => c.message.gas - c.ended.gas).sum +
          (((c :: rest).getLast (List.cons_ne_nil c rest)).message.gas -
            ((c :: rest).getLast (List.cons_ne_nil c rest)).ended.gas) := by
      conv => lhs; rw [← split]
      simp
    rw [this]
    exact Nat.le_add_right _ _

theorem replies_inAll {calls : List OutCall} (h : ModestInAll calls) : ∀ oc ∈ calls, oc.ended.output.size ≤ 2 ^ 16 :=
  fun _ hoc => Nat.le_trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map_of_mem (f := fun c : OutCall => c.ended.output.size) hoc)) h.replies

/-- With enough gas, every run of a well-formed `flashLoan` ends with RETURN, STOP or REVERT. -/
theorem flashLoan_ends {receiver onBehalfOf : Address} {raw amounts modes : List U256} {params : ByteArray}
    {referral : BitVec 16} {entry : TransactionState} {entrySubstate : Substate} (call : CallOf CODE M) (free : M.value = 0)
    (small : M.calldata.size ≤ 2 ^ 16) (enough : 14500000 ≤ M.gas) (live : M.isStatic = false)
    (decodes : FlashLoanArgs M.calldata receiver raw amounts modes onBehalfOf params referral) {calls : List OutCall}
    {last : Frame} (path : Path (processRunner F M.gas) (firstFrame M entry entrySubstate) calls last)
    (halted : last.running = false) (modest : ModestInAll calls) : last.error = none ∨ last.error = some .revert := by
  obtain ⟨at1, at2, at3, at4, A, B1, B2, B3, B4⟩ := decodes
  refine ends_well (late := true) (total := 1400000) (top := 700000) call small enough (fun _ => live)
    (fun _ h => gas_inAll h) (fun _ _ h => h.gas) (fun _ h => replies_inAll h) (by decide) (by decide) Loan.loops_made
    Loan.loops_first (fun i hi => ?_) (fun e _ => ?_) path halted modest
  · match i, hi with
    | 0, _ => exact Loan.loops_turn1
    | 1, _ => exact Loan.loops_turn2
    | 2, _ => exact Loan.loops_turn3
  · intro f hf
    have bytes : ((Loan.count 0xa4).eval M e).toNat ≤ 2 ^ 16 := by
      have near := B4.near
      have fits := B4.fits
      show (loadWord M.calldata ((plus 4 (cd 0xa4)).eval M e).toNat 32).toNat ≤ _
      rw [toNat_plus (congrArg BitVec.toNat (args_word A 5 rfl)) (by omega), B4.count]
      omega
    simp only [Loan.smallArgs, List.cons_append, List.nil_append, List.mem_cons] at hf
    rcases hf with rfl | rfl | rfl | rfl | hf
    · exact Sym.gt_false (by decide) (array_few B1 (args_word A 1 rfl) small)
    · exact Sym.gt_false (by decide) (array_few B2 (args_word A 2 rfl) small)
    · exact Sym.gt_false (by decide) (array_few B3 (args_word A 3 rfl) small)
    · exact Sym.gt_false (by decide) bytes
    · exact known_hold (by decide) call free (has_of_args A) f hf

/-- F-15: with enough gas, and callees that together leave enough of it, `flashLoan` does all that the script says. -/
theorem loans_enough : EnoughFor ModestInAll 15 := by
  have decoded : ∀ {request : Request} {M : Msg} {w : World}, request.call.requirement = 15 → WellFormed request M w →
      ∃ receiver assets amounts modes onBehalfOf params referral,
        request.call = .flashLoan receiver assets amounts modes onBehalfOf params referral := by
    rintro ⟨request, label⟩ M w hn wf
    cases request with
    | flashLoan a b c d e f g => exact ⟨a, b, c, d, e, f, g, rfl⟩
    | view v => cases v <;> cases hn
    | _ => cases hn
  refine lively_of_lasts ?_ ?_
  · rintro request M state entry substate entrySubstate ended call entered ⟨hn, wf, -⟩ completed
    exact loan_follows call entered hn wf completed
  · rintro ⟨request, label⟩ M state entry substate entrySubstate call enough small entered ⟨hn, wf, affordable⟩ calls last path
      halted modest
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := decoded hn wf
    obtain ⟨_, decodes, -⟩ := wf.decodes
    exact flashLoan_ends call wf.value small enough affordable decodes path halted modest

theorem flash_loan_completes : CompletesInAll 15 := loans_enough.finishes

end AaveV3EthereumVerify.Proofs.Pool
