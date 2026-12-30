import Eip2935BlockHashVerify.Proofs.Chain
import Eip2935BlockHashVerify.Proofs.Findings
import Eip2935BlockHashVerify.Proofs.SignedCall
import Eip2935BlockHashVerify.Proofs.SystemCaller
import Eip2935BlockHashVerify.Proofs.Transactions
import Eip2935BlockHashVerify.Proofs.UserCall

/-!
# Verification Summary for `eip2935-block-hash`

Every theorem here has its entry in `Test/Axioms.lean`.
-/

set_option autoImplicit false

namespace Eip2935BlockHashVerify.Summary

open EthLib.Base (U256 Hash32)
open EthLib.Execution.Evm (BlockEnvironment Message Substate SYSTEM_ADDRESS startFrame wordBytes)
open EthLib.Execution.State (BlockState State TransactionState)
open EthLib.Execution.Transactions (BlockGas Included Transaction TransactionAll TransactionOutput
  checkInclusion processTransaction)
open EthLib.Execution.Blocks (Block BlockChain BodyChecks HistoryOk RecentBlock blockEnvironment
  recentHashes stateTransition)
open EthLib.Execution.Blocks.HistoryStorage (HistoryBlock blockStart)
open Eip2935BlockHashVerify.Code.Eip2935BlockHash (CODE DEPLOYED_ADDRESS)
open Eip2935BlockHashVerify.Evm (TARGET_FORK ReadOnly ReturnsWord calldataHead storageOf)
open Eip2935BlockHashVerify.Spec.Eip2935BlockHash (N Accepted Accessed ContractFrame Ends READ_GAS
  Rejected answer contractStorage queried queryBytes slotOf)
open Eip2935BlockHashVerify.Spec.System (History ReadInBlock ShowsContractOf SystemDeployed UserTransaction
  hashBytes)

/-! ## The 17 locked obligations -/

theorem all_pinned_code_sizes : Eip2935BlockHashVerify.Code.Eip2935BlockHash.CODE.size = Eip2935BlockHashVerify.Code.Eip2935BlockHash.CODE_SIZE :=
  Eip2935BlockHashVerify.Proofs.System.all_pinned_code_sizes

theorem Eip2935BlockHash_f1_submit_effect : Eip2935BlockHashVerify.Spec.Eip2935BlockHash.f1_submit_effect :=
  Eip2935BlockHashVerify.Proofs.Eip2935BlockHash.f1_submit_effect

theorem Eip2935BlockHash_f1_submit_succeeds : Eip2935BlockHashVerify.Spec.Eip2935BlockHash.f1_submit_succeeds :=
  Eip2935BlockHashVerify.Proofs.Eip2935BlockHash.f1_submit_succeeds

theorem Eip2935BlockHash_f2_read_sound : Eip2935BlockHashVerify.Spec.Eip2935BlockHash.f2_read_sound :=
  Eip2935BlockHashVerify.Proofs.Eip2935BlockHash.f2_read_sound

theorem Eip2935BlockHash_f2_accepted_returns : Eip2935BlockHashVerify.Spec.Eip2935BlockHash.f2_accepted_returns :=
  Eip2935BlockHashVerify.Proofs.Eip2935BlockHash.f2_accepted_returns

theorem Eip2935BlockHash_f2_rejected_reverts : Eip2935BlockHashVerify.Spec.Eip2935BlockHash.f2_rejected_reverts :=
  Eip2935BlockHashVerify.Proofs.Eip2935BlockHash.f2_rejected_reverts

theorem Eip2935BlockHash_f2_read_only : Eip2935BlockHashVerify.Spec.Eip2935BlockHash.f2_read_only :=
  Eip2935BlockHashVerify.Proofs.Eip2935BlockHash.f2_read_only

theorem Eip2935BlockHash_i1_write_authority : Eip2935BlockHashVerify.Spec.Eip2935BlockHash.i1_write_authority :=
  Eip2935BlockHashVerify.Proofs.Eip2935BlockHash.i1_write_authority

theorem Eip2935BlockHash_i1_write_slot : Eip2935BlockHashVerify.Spec.Eip2935BlockHash.i1_write_slot :=
  Eip2935BlockHashVerify.Proofs.Eip2935BlockHash.i1_write_slot

theorem Eip2935BlockHash_i4_slot_range : Eip2935BlockHashVerify.Spec.Eip2935BlockHash.i4_slot_range :=
  Eip2935BlockHashVerify.Proofs.Eip2935BlockHash.i4_slot_range

theorem System_f1_protocol_call : Eip2935BlockHashVerify.Spec.System.f1_protocol_call :=
  Eip2935BlockHashVerify.Proofs.System.f1_protocol_call

theorem System_f2_external_read : Eip2935BlockHashVerify.Spec.System.f2_external_read :=
  Eip2935BlockHashVerify.Proofs.System.f2_external_read

theorem System_i1_transactions_cannot_write : Eip2935BlockHashVerify.Spec.System.i1_transactions_cannot_write :=
  Eip2935BlockHashVerify.Proofs.System.i1_transactions_cannot_write

theorem System_i2_ring_buffer : Eip2935BlockHashVerify.Spec.System.i2_ring_buffer :=
  Eip2935BlockHashVerify.Proofs.System.i2_ring_buffer

theorem System_i2_correct_answer : Eip2935BlockHashVerify.Spec.System.i2_correct_answer :=
  Eip2935BlockHashVerify.Proofs.System.i2_correct_answer

theorem System_i2_window_available : Eip2935BlockHashVerify.Spec.System.i2_window_available :=
  Eip2935BlockHashVerify.Proofs.System.i2_window_available

theorem System_i2_not_vacuous : Eip2935BlockHashVerify.Spec.System.i2_not_vacuous :=
  Eip2935BlockHashVerify.Proofs.System.i2_not_vacuous

theorem System_i3_no_stale_answer : Eip2935BlockHashVerify.Spec.System.i3_no_stale_answer :=
  Eip2935BlockHashVerify.Proofs.System.i3_no_stale_answer

/-! ## Findings

No locked obligation states these, so each states its claim in full, with definitions from `Spec/`. -/

/-- `[INACCURACY-1]`: I-3 read literally, without the `n ≥ m` that I-2 has in its conclusion. -/
theorem i3_as_written_is_false :
    ¬(∀ (hashOf : Nat → Hash32) (m : Nat) (start : U256 → U256) (b : Nat) (block : BlockState)
    (msg : Message TARGET_FORK) (state : TransactionState) (sub : Substate) (gas stale : Nat),
    History hashOf m start b block → ReadInBlock b block msg state →
    Accepted b msg.calldata →
    stale + N = queried msg.calldata ∨ stale = queried msg.calldata + N →
    hashOf stale ≠ hashOf (queried msg.calldata) →
    Ends msg state sub gas
      fun evm => evm.error = none → evm.output ≠ hashBytes (hashOf stale)) :=
  Eip2935BlockHashVerify.Proofs.Findings.i3_as_written_is_false

/-- `[INACCURACY-2]`: the first call, in block `m + 1`, submits the hash of block `m`. Reads can ask
for an older block, which was never submitted, exactly up to block `m + 8190`. That includes every
block before the first call. -/
theorem fill_length {m b : Nat} (hm : 1 ≤ m) (h1 : 1 ≤ b) (hb : b < 2 ^ 256) :
    (∃ n, n < m ∧ Accepted b (queryBytes n)) ↔ b ≤ m + 8190 :=
  Eip2935BlockHashVerify.Proofs.Findings.fill_length hm h1 hb

/-- `[WEIRD-1]`, `[INACCURACY-2]`, Q-1: a read of a block that was never submitted returns the old
word of its slot. With `m = b` and `start` zero, this covers the blocks between the deployment and the
first call: there, every accepted read returns zero. -/
theorem read_of_unsubmitted {hashOf : Nat → Hash32} {m b : Nat} {start : U256 → U256}
    {block : BlockState} {msg : Message TARGET_FORK} {state : TransactionState} {sub : Substate}
    {gas : Nat} (hist : History hashOf m start b block) (hread : ReadInBlock b block msg state)
    (hacc : Accepted b msg.calldata) (hlt : queried msg.calldata < m) (hg : READ_GAS ≤ gas)
    (hg' : gas < 2 ^ 256) :
    Ends msg state sub gas (ReturnsWord (start (slotOf (queried msg.calldata)))) :=
  Eip2935BlockHashVerify.Proofs.Findings.read_of_unsubmitted hist hread hacc hlt hg hg'

/-- `[WEIRD-1]`: blocks up to `q` made their calls, block `q + 1` did not, and blocks `q + 2` to `b`
did. As long as block `q` is in the window, a read of it returns the hash of block `q - 8191`. -/
theorem missed_call {hashOf : Nat → Hash32} {m q b : Nat} {start : U256 → U256}
    {before after : BlockState} {msg : Message TARGET_FORK} {state : TransactionState}
    {sub : Substate} {gas : Nat} (hold : m + 8191 ≤ q) (hist : History hashOf m start q before)
    (hist' : History hashOf (q + 1) (contractStorage (.ofBlock before)) b after)
    (hread : ReadInBlock b after msg state) (hacc : Accepted b msg.calldata)
    (hq : queried msg.calldata = q) (hg : READ_GAS ≤ gas) (hg' : gas < 2 ^ 256) :
    Ends msg state sub gas fun evm =>
      evm.error = none ∧ evm.output = hashBytes (hashOf (q - 8191)) :=
  Eip2935BlockHashVerify.Proofs.Findings.missed_call hold hist hist' hread hacc hq hg hg'

/-- `[INACCURACY-1]`: in a contract that started empty, with every submission since, each answer is
the hash of the block asked for, or zero for a block from before the first submission. -/
theorem fresh_contract_answers {hashOf : Nat → Hash32} {m b : Nat} {block : BlockState}
    {msg : Message TARGET_FORK} {state : TransactionState} {sub : Substate} {gas : Nat}
    (hist : History hashOf m (fun _ => 0) b block) (hread : ReadInBlock b block msg state) :
    Ends msg state sub gas fun evm => evm.error = none →
      evm.output = if m ≤ queried msg.calldata then hashBytes (hashOf (queried msg.calldata))
        else wordBytes 0 :=
  Eip2935BlockHashVerify.Proofs.Findings.fresh_contract_answers hist hread

/-- `[WEIRD-6]`: the slot of a submitted block `n` holds the hash of the newest submitted block that
shares it. That is block `n` itself only as long as `b ≤ n + 8191`. -/
theorem slot_holds_newest {hashOf : Nat → Hash32} {m b n : Nat} {start : U256 → U256}
    {block : BlockState} (hist : History hashOf m start b block) (hm : m ≤ n) (hn : n < b) :
    contractStorage (.ofBlock block) (slotOf n) =
      U256.fromBeBytes (hashOf (n + (b - 1 - n) / 8191 * 8191)) :=
  Eip2935BlockHashVerify.Proofs.Findings.slot_holds_newest hist hm hn

/-! ### Reads in the middle of a user transaction

`TransactionAll` ranges over every frame of the transaction, at any call depth, reverted or not. The
two bounds hold on any chain, and EthLib leaves them out of its types. -/

section
variable {env : BlockEnvironment TARGET_FORK} {block : BlockState} {included : Included}
  {tx : Transaction} {out : TransactionOutput}

/-- `[CHECK-4]`: while a user transaction runs, every frame at another account sees the contract
exactly as the block left it. -/
theorem contract_unchanged_during_transaction (hnum : env.number < 2 ^ 256)
    (hdata : tx.data.size < 2 ^ 256) (deployed : SystemDeployed (.ofBlock block))
    (user : UserTransaction env block included tx out) :
    TransactionAll Nat (fun frame => frame.message.currentTarget ≠ DEPLOYED_ADDRESS →
      ShowsContractOf block frame.state) env block included tx out :=
  Eip2935BlockHashVerify.Proofs.Transactions.contract_unchanged_during_transaction hnum hdata deployed
    user

/-- `[CHECK-4]`: every call to the contract in a user transaction meets `ReadInBlock`, which the
locked obligations about histories assume. -/
theorem calls_in_transaction_are_reads (h1 : 1 ≤ env.number) (hnum : env.number < 2 ^ 256)
    (hdata : tx.data.size < 2 ^ 256) (deployed : SystemDeployed (.ofBlock block))
    (user : UserTransaction env block included tx out) :
    TransactionAll Nat (fun frame => ∀ msg state sub gas, frame = startFrame msg state sub gas →
      msg.currentTarget = DEPLOYED_ADDRESS → ReadInBlock env.number block msg state)
      env block included tx out :=
  Eip2935BlockHashVerify.Proofs.Transactions.calls_in_transaction_are_reads h1 hnum hdata deployed user

/-- `[CHECK-4]`: I-2 for every call to the contract in a user transaction. If the call succeeds, it
returns the hash of the block that it asks for, when that block is `m` or later. -/
theorem correct_answers_in_transaction {hashOf : Nat → Hash32} {m b : Nat} {start : U256 → U256}
    (hist : History hashOf m start b block) (number : env.number = b) (h1 : 1 ≤ b)
    (hb : b < 2 ^ 256) (hdata : tx.data.size < 2 ^ 256)
    (user : UserTransaction env block included tx out) :
    TransactionAll Nat (fun frame => ∀ msg state sub gas, frame = startFrame msg state sub gas →
      msg.currentTarget = DEPLOYED_ADDRESS → m ≤ queried msg.calldata →
        Ends msg state sub gas fun evm =>
          evm.error = none → evm.output = hashBytes (hashOf (queried msg.calldata)))
      env block included tx out :=
  Eip2935BlockHashVerify.Proofs.Transactions.correct_answers_in_transaction hist number h1 hb hdata user

/-- `[INACCURACY-3]`, A-1: if `SYSTEM_ADDRESS` neither sends the transaction nor runs code in it, then
it is the caller of no frame. So a user can only call as `SYSTEM_ADDRESS` with its key, or with code
at that address. -/
theorem no_system_caller (sender : included.sender ≠ SYSTEM_ADDRESS)
    (idle : TransactionAll Nat (fun frame => frame.message.currentTarget = SYSTEM_ADDRESS →
      frame.message.code.size = 0) env block included tx out) :
    TransactionAll Nat (fun frame => frame.message.caller ≠ SYSTEM_ADDRESS)
      env block included tx out :=
  Eip2935BlockHashVerify.Proofs.SystemCaller.no_system_caller sender idle

/-- `[CHECK-5]`: F-2 for a whole transaction. Before a block runs a transaction, EthLib checks its
signature, nonce, fees, balance and gas with `checkInclusion`. A transaction that passes and calls the
contract directly runs to its end, and gets the answer of F-2, under these conditions:

* its sender is not `SYSTEM_ADDRESS`;
* it sends no ether and carries no EIP-7702 authorization;
* its gas limit leaves 21,000 gas (`READ_GAS`) after the intrinsic gas;
* all ether together is below `2^256` wei. -/
theorem direct_call_answers {chainId : UInt64} {used : BlockGas}
    (deployed : SystemDeployed (.ofBlock block)) (h1 : 1 ≤ env.number) (hnum : env.number < 2 ^ 256)
    (checked : checkInclusion chainId env used (.ofBlock block) tx = .ok included)
    (user : included.sender ≠ SYSTEM_ADDRESS) (direct : tx.to = some DEPLOYED_ADDRESS)
    (noValue : tx.value = 0) (noDelegation : tx.authorizations = [])
    (gas : included.intrinsicGas + READ_GAS ≤ tx.gas.toNat)
    (supply : (TransactionState.ofBlock block).supply < 2 ^ 256) :
    ∃ out, processTransaction env block included tx = .ok out ∧
      ((Accepted env.number tx.data ∧ out.error = none ∧
          out.messageOutput = wordBytes (answer (.ofBlock block) tx.data)) ∨
        (Rejected env.number tx.data ∧ out.error = some .revert ∧ out.messageOutput = .empty)) :=
  Eip2935BlockHashVerify.Proofs.UserCall.direct_call_answers deployed h1 hnum checked user direct
    noValue noDelegation gas supply

end

/-- `[CHECK-7]`: one example that meets the premises about histories, about the inclusion check and
about user transactions together. The contract starts empty in block 1. The protocol submits the hash
of block 1, here 32 bytes of `0x11`, at the start of block 2. In block 2, a signed transaction of a
user passes the inclusion check, reads block 1, and gets that hash. -/
theorem user_reads_submitted_hash :
    ∃ (env : BlockEnvironment TARGET_FORK) (block : BlockState) (chainId : UInt64) (used : BlockGas)
      (included : Included) (tx : Transaction) (out : TransactionOutput),
      History (fun _ => Vector.replicate 32 0x11) 1 (fun _ => 0) 2 block ∧ env.number = 2 ∧
      checkInclusion chainId env used (.ofBlock block) tx = .ok included ∧
      UserTransaction env block included tx out ∧ tx.to = some DEPLOYED_ADDRESS ∧
      tx.data = queryBytes 1 ∧ out.error = none ∧
      out.messageOutput = hashBytes (Vector.replicate 32 0x11) :=
  Eip2935BlockHashVerify.Proofs.SignedCall.user_reads_submitted_hash

/-! ### Reads on a real chain

`History` above is a model of the chain. This theorem uses EthLib's own state transition instead. -/

/-- `[CHECK-4]`: I-2 on a real chain. The contract is deployed when `start` ends in the block `parent`.
The chain then grows to `chain` by blocks that the state transition accepts, and `block` is the next
one. Take any call to the contract, at any depth, in any transaction of `block`. If it asks for block
`n`, from `parent` on, and succeeds, then it returns the hash of the header of block `n`: the last
block of the chain at some stage `c` between `start` and `chain`.

`HistoryOk` says that `start` keeps its recent blocks linked in order: at least 255 of them, or as many
as the number of `parent` if that is lower.

`HistoryBlock` is what is assumed of each block. Its fork has the start-of-block call and one gas
counter (Pectra up to, but not including, Glamsterdam). Its number is below `2 ^ 256`. No frame in it
outputs, and no authorization sets, other bytes with the hash of the pinned code. Only the
start-of-block call writes to the contract as `SYSTEM_ADDRESS` (A-1). -/
theorem correct_answers_on_chain {start chain : BlockChain} {parent : RecentBlock}
    {block : Block TARGET_FORK Transaction} {checkSeal : Bool} {post : State}
    (ok : HistoryOk start) (first : start.recent.getLast? = some parent)
    (deployed : SystemDeployed (.ofBlock (blockStart start.state)))
    (run : start.Reaches HistoryBlock chain) (adm : HistoryBlock chain TARGET_FORK block)
    (tr : stateTransition chain block checkSeal = .ok post) :
    ∀ hashes, recentHashes chain.recent = .ok hashes →
      let env := blockEnvironment chain.config hashes block.header
      BodyChecks chain.config env block (blockStart chain.state) (fun _ _ _ => True)
        (fun _ _ _ => True) (TransactionAll Nat (fun frame => ∀ msg state sub gas,
          frame = startFrame msg state sub gas → msg.currentTarget = DEPLOYED_ADDRESS →
          parent.header.number ≤ queried msg.calldata →
          Ends msg state sub gas fun evm => evm.error = none →
            ∃ c last hash, start.Reaches HistoryBlock c ∧ c.Reaches HistoryBlock chain ∧
              c.recent.getLast? = some last ∧ last.header.number = queried msg.calldata ∧
              last.header.hash = .ok hash ∧ evm.output = hashBytes hash) env) :=
  Eip2935BlockHashVerify.Proofs.Chain.correct_answers_on_chain ok first deployed run adm tr

section
variable {msg : Message TARGET_FORK} {state : TransactionState} {sub : Substate} {gas : Nat}

/-- `[WEIRD-3]`: in block 0, a 32-byte read succeeds for 0 and for the last 8191 words only. -/
theorem block0_accepts (hframe : ContractFrame msg state) (hc : msg.caller ≠ SYSTEM_ADDRESS)
    (h0 : msg.blockEnv.number = 0) (hsize : msg.calldata.size = 32) (hg : 2225 ≤ gas) :
    Ends msg state sub gas fun evm => evm.error = none ↔
      (queried msg.calldata = 0 ∨ 2 ^ 256 - 8191 ≤ queried msg.calldata) :=
  Eip2935BlockHashVerify.Proofs.Findings.block0_accepts hframe hc h0 hsize hg

/-- `[WEIRD-3]`: in block 0, a submission writes slot 511. -/
theorem block0_submits (hframe : ContractFrame msg state) (hc : msg.caller = SYSTEM_ADDRESS)
    (h0 : msg.blockEnv.number = 0) :
    Ends msg state sub gas fun evm => evm.error = none →
      ∀ slot, contractStorage evm.state slot =
        if slot = 511#256 then calldataHead msg.calldata else contractStorage state slot :=
  Eip2935BlockHashVerify.Proofs.Findings.block0_submits hframe hc h0

/-- `[WEIRD-4]`: an accepted read uses 225 gas on a warm slot and 2225 on a cold one, and needs it. -/
theorem gas_read_accepted {price : Nat} (hframe : ContractFrame msg state)
    (h1 : 1 ≤ msg.blockEnv.number) (hc : msg.caller ≠ SYSTEM_ADDRESS)
    (hacc : Accepted msg.blockEnv.number msg.calldata)
    (hprice :
      Accessed sub DEPLOYED_ADDRESS (U256.toBeBytes (slotOf (queried msg.calldata))) ∧ price = 225 ∨
      ¬Accessed sub DEPLOYED_ADDRESS (U256.toBeBytes (slotOf (queried msg.calldata))) ∧
        price = 2225) :
    Ends msg state sub gas fun evm =>
      (price ≤ gas → evm.error = none ∧ evm.gas = gas - price) ∧
      (gas < price → evm.error ≠ none ∧ evm.gas = 0) :=
  Eip2935BlockHashVerify.Proofs.Findings.gas_read_accepted hframe h1 hc hacc hprice

/-- `[WEIRD-4]`: a rejected read uses 47, 79 or 106 gas, by the first check that fails. -/
theorem gas_read_rejected {price : Nat} (hframe : ContractFrame msg state)
    (h1 : 1 ≤ msg.blockEnv.number) (hc : msg.caller ≠ SYSTEM_ADDRESS)
    (hprice : msg.calldata.size ≠ 32 ∧ price = 47 ∨
      msg.calldata.size = 32 ∧ msg.blockEnv.number ≤ queried msg.calldata ∧ price = 79 ∨
      msg.calldata.size = 32 ∧ queried msg.calldata + 8191 < msg.blockEnv.number ∧ price = 106) :
    Ends msg state sub gas fun evm =>
      (price ≤ gas → evm.error = some .revert ∧ evm.gas = gas - price) ∧
      (gas < price → evm.error ≠ none ∧ evm.gas = 0) :=
  Eip2935BlockHashVerify.Proofs.Findings.gas_read_rejected hframe h1 hc hprice

/-- `[WEIRD-4]`: the first submission to a cold slot uses 22143, 5043 or 2243 gas, by the old and new
word, and needs at least 2344. -/
theorem gas_submit {used : Nat} (hframe : ContractFrame msg state)
    (h1 : 1 ≤ msg.blockEnv.number) (hc : msg.caller = SYSTEM_ADDRESS)
    (hstatic : msg.isStatic = false)
    (hcold : ¬Accessed sub DEPLOYED_ADDRESS (U256.toBeBytes (slotOf (msg.blockEnv.number - 1))))
    (hfirst : state.getStorageOriginal DEPLOYED_ADDRESS
        (U256.toBeBytes (slotOf (msg.blockEnv.number - 1))) =
      contractStorage state (slotOf (msg.blockEnv.number - 1)))
    (hused :
      calldataHead msg.calldata = contractStorage state (slotOf (msg.blockEnv.number - 1)) ∧
        used = 2243 ∨
      calldataHead msg.calldata ≠ contractStorage state (slotOf (msg.blockEnv.number - 1)) ∧
        contractStorage state (slotOf (msg.blockEnv.number - 1)) = 0 ∧ used = 22143 ∨
      calldataHead msg.calldata ≠ contractStorage state (slotOf (msg.blockEnv.number - 1)) ∧
        contractStorage state (slotOf (msg.blockEnv.number - 1)) ≠ 0 ∧ used = 5043) :
    Ends msg state sub gas fun evm =>
      (used ≤ gas ∧ 2344 ≤ gas → evm.error = none ∧ evm.gas = gas - used) ∧
      (gas < used ∨ gas < 2344 → evm.error ≠ none ∧ evm.gas = 0) :=
  Eip2935BlockHashVerify.Proofs.Findings.gas_submit hframe h1 hc hstatic hcold hfirst hused

/-- `[WEIRD-5]`: run at any account, an accepted read returns the word in that account's own slot. -/
theorem delegated_read (hcode : msg.code = CODE) (h1 : 1 ≤ msg.blockEnv.number)
    (hnum : msg.blockEnv.number < 2 ^ 256) (hsize : msg.calldata.size < 2 ^ 256)
    (hc : msg.caller ≠ SYSTEM_ADDRESS) (hacc : Accepted msg.blockEnv.number msg.calldata)
    (hg : READ_GAS ≤ gas) :
    Ends msg state sub gas
      (ReturnsWord (storageOf state msg.currentTarget (slotOf (queried msg.calldata)))) :=
  Eip2935BlockHashVerify.Proofs.Findings.delegated_read hcode h1 hnum hsize hc hacc hg

/-- `[WEIRD-5]`: run at any account, the code changes nothing for a caller other than
`SYSTEM_ADDRESS`. So a delegation to it gives nobody a way to write. -/
theorem delegated_read_only (hcode : msg.code = CODE) (hnum : msg.blockEnv.number < 2 ^ 256)
    (hc : msg.caller ≠ SYSTEM_ADDRESS) : Ends msg state sub gas (ReadOnly state sub) :=
  Eip2935BlockHashVerify.Proofs.Findings.delegated_read_only hcode hnum hc

/-- Q-2: whoever calls, and however the run ends, no account and no code changes. So the code never
moves ether out. -/
theorem run_keeps_accounts (hcode : msg.code = CODE) (hnum : msg.blockEnv.number < 2 ^ 256)
    (hacc : state.accountExists msg.currentTarget = true) :
    Ends msg state sub gas fun evm =>
      (∀ address, evm.state.getAccountOptional address = state.getAccountOptional address) ∧
        ∀ codeHash, evm.state.getCode codeHash = state.getCode codeHash :=
  Eip2935BlockHashVerify.Proofs.Findings.run_keeps_accounts hcode hnum hacc

/-- A submission in a static frame fails, uses all its gas and changes no storage. -/
theorem static_submit_fails (hframe : ContractFrame msg state) (hc : msg.caller = SYSTEM_ADDRESS)
    (hstatic : msg.isStatic = true) :
    Ends msg state sub gas fun evm =>
      evm.error ≠ none ∧ evm.output = .empty ∧ evm.gas = 0 ∧
        ∀ slot, contractStorage evm.state slot = contractStorage state slot :=
  Eip2935BlockHashVerify.Proofs.Findings.static_submit_fails hframe hc hstatic

end

end Eip2935BlockHashVerify.Summary
