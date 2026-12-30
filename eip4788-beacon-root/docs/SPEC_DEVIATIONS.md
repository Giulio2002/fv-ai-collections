# Spec Deviations and Boundaries: `eip4788-beacon-root`

**The bytecode does not deviate from the locked specification.** All 18 predicates of `Spec/obligations.json` are proved as they stand, and no file under `Spec/` was changed.

This file records two other things:

1. where the documents say something that the bytecode does not do;
2. what every theorem assumes, and what goes wrong without it.

---

## 1. Documents against bytecode

None of these affects a locked obligation. The documents are hash-locked, so the corrections are only proposed here.

| ID | Document | It says | The bytecode |
|---|---|---|---|
| `[SPEC-DEVIATION-1]` | `docs/SPEC.md`, Appendix A | The contract is `BeaconRootsPredeploy` from solc, and unmatched calldata must revert | It has no selectors. `SYSTEM_ADDRESS` may send any calldata, and everyone else must send exactly 32 bytes. |
| `[SPEC-DEVIATION-2]` | `docs/THREAT_MODEL.md`, Q-3 | Retention is time-based | A root stays until a later block reuses its index, however long that takes. |
| `[SPEC-DEVIATION-3]` | `docs/SPEC.md`, F-2 | A read reverts or returns the root | It can also run out of gas, with the same flag and the same empty data as a revert. |
| `[SPEC-DEVIATION-4]` | `docs/SPEC.md`, I-2 and I-3 | "The latest F-1 call" | Only completed F-1 calls count. A failed one is rolled back and stores nothing. |

- **1, 2 and 4** are `[INACCURACY-1]`, `[INACCURACY-2]` and `[INACCURACY-3]` in `docs/FINDINGS.md`, with proofs and replacement wording.
- **3** is `[WEIRD-1]`. The locked `f2_get_sound` already allows the third outcome.
- For **4**, the locked `recordCall` already counts only completed calls. The protocol's own call always completes (`System_protocol_call_stores_root`), so the two readings agree on a real chain.

---

## 2. What the theorems assume

The first three tables are about the locked statements, and the proofs of the 18 obligations needed nothing else. The third one lists what the chain statements take for granted, and the theorems that cover it. The fourth is about the extra theorems only.

### About the caller and the world

| Hypothesis | Meaning | Without it |
|---|---|---|
| `msg.caller ≠ SYSTEM_ADDRESS` | The call is a read | The call takes the write path. |
| `notSystem` | A-1, for every frame of a transaction that runs at the contract | That frame could store a root. Nobody holds the key of `SYSTEM_ADDRESS`, and it has no code. |
| `noCollision` | No deployed code has the Keccak-256 hash of `CODE` but different bytes | EthLib's state finds code by its hash, so such code would replace the contract's. **`docs/SPEC.md` does not list this assumption.** |
| `SystemDeployed`, `HoldsCode` | The contract's account exists and holds the pinned code | There is nothing to run, and `SSTORE` needs an account that exists. |
| Empty storage at the start | The history of calls starts at deployment | Junk in the storage could pass as a stored pair. |
| `Unexpired`, `Recent` | No later F-1 call, or no later block, reused the index of the timestamp | The root was overwritten, and the lookup reverts (`[INACCURACY-2]`). |

### About the call

| Hypothesis | Meaning | Without it |
|---|---|---|
| `RunsContract`, or only `msg.currentTarget = DEPLOYED_ADDRESS` | The pinned code runs at its own address, with the usual precompile addresses | Borrowed code reads the borrower's storage (`[WEIRD-2]`). |
| `t ≠ 0`, `env.timestamp ≠ 0` | The lookup asks for a real timestamp | A lookup of 0 always reverts (I-4). |
| `msg.calldata.size < 2 ^ 256`, and `tx.data.size` in `direct_transaction_correct_answer` | The calldata has a size that the EVM can count | `CALLDATASIZE` counts modulo 2^256, so 2^256 + 32 bytes would pass the size check. No real call comes near this. |
| `ValuePaid` | The caller can pay the value it sends | The call never starts. |
| `msg.isStatic = false`, for a write | The call may write | The write fails at `0x56`, and nothing is stored. |
| Enough gas | From 4,320 for a read and 44,251 for a write. Both are the least possible. | The call runs out of gas, returns no data and stores nothing. |
| `processMessage … = .ok ended`, and the same for transactions, system calls and the steps of a block | EthLib runs it to its end, with success or with failure | There is no result to speak about. |

The soundness statements need no gas bound: `f1_set_atomic`, `f2_get_sound`, `i1_write_authority`, `i2_pairing`, `i3_correct_answer` and `i5_slot_range` hold at every gas.

### What the chain statements take for granted

Three assumptions of the locked chain statements are easy to miss. Theorems about EthLib now cover all three, except for two facts:

- **In the first row**, that a block has no other such step is read from EthLib's source, not proved. See "A whole block in one theorem" below.
- **In the third row**, it stays assumed that only F-1 calls had written the storage with which Fusaka started (`written`). See "The blocks before Fusaka" below.

| Assumption | Where it is | Proved by |
|---|---|---|
| The rest of a block, outside its system calls and transactions, keeps the contract's code and storage. | `ChainRun.other` accepts any change that does so. | `withdrawals_continue_chain`, `rewards_continue_chain` and `next_block_continues_chain`. EthLib's blocks have no other such step at Fusaka. |
| In the middle of a transaction, the contract still has its code and the storage from before the transaction. | `SystemDeployed now` and `SameStorage (.ofBlock state) now`, in `end_to_end_correct_answer`, `end_to_end_available` and `inaccuracy_2_expires_when_overwritten` | `mid_transaction`, for every call that a contract makes to it during a user transaction, at any depth, and `direct_transaction`, for the transaction's own call. `mid_transaction_correct_answer`, `mid_transaction_available` and `direct_transaction_correct_answer` say what such a lookup returns. |
| The chain starts at empty storage, and every block runs at Fusaka. The real contract is older than Fusaka. | `ChainRun.deployed`, and the type of `blocks` | `chain_from_history`. Any storage that F-1 calls wrote is the storage of a chain whose blocks made these calls. That F-1 calls wrote it is the assumption `written`. |

Two locked comments say more than the statements beside them. `Spec/System.lean:191` says that `ChainRun` covers every real chain, and `Spec/System.lean:308–310` gives `user_transaction_cannot_write` as the reason why a lookup may come at any point of a transaction. That theorem is only about the state after the transaction. The theorems in the table fill the second gap. They fill the first one up to the two facts above.

### In the extra theorems

These theorems go beyond the obligations. In `Summary.lean` they are `quirk_4_value_stays`, `witness_eip2935_call`, `witness_direct_call` and everything in sections 5 to 7. They use the hypotheses above, and the ones in this table. A theorem about a finding may also fix its input, such as a selector of 4 bytes. That is what the theorem is about, so it is not listed.

| Hypothesis | Meaning | Without it |
|---|---|---|
| `HistoryDeployed`, `QueueReady` | The contracts of EIP-2935, EIP-7002 and EIP-7251 hold the code of their EIPs. In the queues of the last two, the head is not past the tail, and the excess plus the count fits a word. | EthLib does not prove what these contracts do. |
| `HasCodes` | The state holds the code of every account | EthLib cannot load a missing code. |
| `1 ≤ env.number < 2 ^ 256` | The block is not the genesis block, and its number fits a word | EIP-2935 has no parent block to record, or EthLib's `NUMBER` fails. |
| `LookupTransaction` | An ordinary account sends the 32 bytes of a timestamp, with no value and no delegation. It can pay for the gas, the price covers the base fee, and 4,320 gas are left for the call. All ether together fits a word. | The block would not include the transaction, the lookup could run out of gas, or a balance in EthLib could overflow. |
| `apart`, in `witness_direct_call` | No stored word has the Keccak-256 hash of `CODE` | `noCollision` is about the output of every frame, even of one that deploys no code. The output of a lookup is a stored word. |
| `msg.shouldTransferValue = true`, in `quirk_4_value_stays` | The message moves its value, as every kind of call but `DELEGATECALL` does | `DELEGATECALL` reports a value but moves none. |
| `written`, in `chain_from_history` | The storage at the start is what a list of F-1 calls wrote | Junk in the storage could pass as a stored pair. |
| `sender.running = true`, in the `mid_transaction` theorems | The frame that makes the call has not halted | EthLib never steps a halted frame, so this leaves out no real call. |

### Can the hypotheses hold?

Yes. `witness_whole_block` builds a world in which the four system contracts of Fusaka were just deployed. It runs the two system calls at the start of a block, a user's lookup of that block's root, and the two system calls at the end. Each step meets its hypotheses, among them `notSystem` and `noCollision`.

They also hold when another contract makes the lookup. In `witness_nested_lookup`, a user calls a small contract that asks for the root of the block with `STATICCALL`. So the theorems about lookups in the middle of a transaction are not empty.

More generally, `notSystem` and `noCollision` are proved for the call to EIP-2935 in any block (`witness_eip2935_call`), and for any direct call by an ordinary sender that sets no delegation (`witness_direct_call`).

### Not needed

Two locked hypotheses turned out not to be needed. No proof of an obligation uses `gas < 2 ^ 256`, and none about the write path uses the bound on the calldata size.

### Outside the theorems

- **EthLib's model of the EVM at Fusaka.** The theorems are about its `runFrame`, `processMessage`, `systemCall` and `processTransaction`.
- **A-1's other half.** That the protocol makes the call in every block, with the correct root, is outside the bytecode. `startSystemCalls_eq` shows that EthLib's block processing makes this call first, and `block_start_stores_root` shows what the call leaves behind.
- **The blocks before Fusaka.** `chain_from_history` asks that F-1 calls wrote the storage with which Fusaka started (`written`). This package does not prove that for the blocks of Dencun and Pectra.
  - EthLib's `BeaconRoots.opening_of_chainRunTo` covers those forks. It is about the same code, and it also assumes that no other call takes the write path and that no code collides under Keccak-256.
  - It starts from a state that already holds the code, and gives the storage relative to that state. So one more thing stays assumed: the storage was empty when Dencun started. I-2 starts from empty storage too, and `docs/SPEC.md` puts the deployment transaction out of scope.
- **A whole block in one theorem.** The steps named above were read from EthLib's block body and from the start of the next one (`EthLib/Execution/Blocks/Transition.lean:349–392` and `:565–567`). The body has one more step, the DAO transfer, which does nothing from Paris on (`daoTransfer_of_paris_le`). EthLib's `applyBody_steps` lists the same steps. No theorem in this package puts them together for every block that EthLib accepts.

---

## 3. Questions for the spec owner

1. Will Appendix A, Q-3 and the wording of I-2 and I-3 be corrected?
2. Should `docs/SPEC.md` list the Keccak-256 assumption (`noCollision`)?
3. Should "a stored, unexpired root can be read" get a requirement number? The threat model rates its failure High, but no F or I requirement states it.
4. Should `docs/SPEC.md` say that lookups must use `CALL` or `STATICCALL`?
