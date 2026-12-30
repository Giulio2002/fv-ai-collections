# EIP-4788 beacon roots contract: review for maintainers

There is nothing to fix. The audit found no bug in this contract, and every guarantee in its specification is proved against the deployed bytecode. The source file assembles to exactly that bytecode, so the line numbers below also describe the deployed contract. The contract has no upgrade path, so the notes below are advice for the people who call it and for your documentation.

## Good to know, no change needed

**A failed lookup does not prove that a slot was missed** (`source/eip4788-beacon-root.eas:62-113`). A missed slot has no root, so looking up its timestamp fails with no data. A lookup that runs out of gas looks the same. A lookup needs up to 4,320 gas, not counting the cost of the call itself, and nearly all of that pays for the two `sload`s on lines 87 and 100. For example, if Bob's contract allows the lookup only 4,000 gas, it can fail even though the root is stored. A call that attaches more ETH than the caller has fails in the same way. Callers should pass on all their gas, send no ETH, and treat a failure as "no answer", not as "this slot was missed".

**A helper contract can pass on a wrong "not found"** (`source/eip4788-beacon-root.eas:81-100`). Suppose a helper contract does lookups for others and returns "not found" when a lookup fails. It can run short of gas during the lookup and still return that answer, and its caller can have enough gas left to act on it. Whoever sends the transaction chooses the gas limit, so this can be caused on purpose. In test runs with a caller that only emits an event, it happened when the helper had spent about 43,000 gas before the lookup, but not at about 34,000. A helper should pass on all its gas, and revert if a failed lookup leaves it with 68 gas or less. The 68 gas limit is proved. The full scenario was run on an EVM, not proved.

**An old root can stay readable for much longer than 27 hours** (`source/eip4788-beacon-root.eas:81-94`, overwritten at `source/eip4788-beacon-root.eas:115-136`). A lookup never checks how old a root is. A root disappears only when a later block writes to the same index. With 12-second slots that is normally 8,191 slots later, or about 27 hours. If that later slot is missed, the old root stays for at least another 27 hours. For example, if the slot 8,191 places after Alice's block is missed, the root stored in her block can still be read 54 hours after it. It is still the correct root for its timestamp. Callers that need a recent root should compare the timestamp with `block.timestamp` themselves.

**The stored root belongs to the parent beacon block** (`source/eip4788-beacon-root.eas:115-136`). The contract files each root under the current block's timestamp, but the root that the protocol sends is that of the parent beacon block. A lookup of the current block's own timestamp therefore works, and returns the parent's root. To get the root of a particular beacon block, callers should look up the timestamp of the block that comes right after it. The comments in the source do not mention this, so your documentation should.

**ETH sent with a successful lookup is lost** (`source/eip4788-beacon-root.eas:62-109`). A lookup does not check whether ETH was attached, and the contract has no code that can send ETH out. If Alice attaches 1 ETH to a lookup that succeeds, it is stuck for good. If the lookup fails, she keeps it. Callers should never attach ETH.

**The code must run at its own address** (`source/eip4788-beacon-root.eas:81-100`). The two `sload`s read the storage of whichever account runs the code. If a contract runs it with Solidity's `delegatecall`, the lookup reads that contract's storage and can return any word stored there as if it were a root. The same goes for an ordinary account that uses EIP-7702 to run this code as its own. The beacon roots contract itself is not affected. Callers should use `staticcall` or a normal `call`.

**There are no function selectors** (`source/eip4788-beacon-root.eas:62-74`). A lookup takes exactly 32 bytes: the timestamp and nothing else. A call through a Solidity interface puts a 4-byte function selector in front, which makes 36 bytes, so it always fails. Callers should make a low-level call with `abi.encode(timestamp)`.

**A lookup simulated from the system address returns nothing** (`source/eip4788-beacon-root.eas:52-57`). Every call from `SYSADDR` is treated as a write. If an off-chain tool simulates a lookup with that address as the sender, the call succeeds but returns no data. A tool that reads missing data as zero would then show a zero root. Tools should use any other sender, and treat an answer that is not exactly 32 bytes as an error.

## What was proved

These guarantees rely on the assumptions in the next section.

- Only the protocol's system address can change what is stored. No user transaction can change a stored timestamp or root, or remove the contract, whatever other contracts it calls.
- The protocol's call at the start of a block always succeeds. It stores that block's timestamp and the root it was given, and changes no other stored value. It needs at most 44,251 gas and gets 30,000,000.
- A timestamp and its root are always stored together. If a write fails, neither is kept.
- A successful lookup returns exactly the root that the protocol last stored for that timestamp. It never returns the root of another timestamp, even after the buffer has wrapped around.
- This is also true when another contract makes the lookup in the middle of a transaction.
- A stored root can be read until a later block writes to the same index. With 12-second slots, that covers at least the latest 8,191 slots.
- 4,320 gas is always enough to read a stored root, not counting the cost of the call itself.
- A lookup fails and returns no data if the input is not exactly 32 bytes, if the timestamp is zero, or if that timestamp is not stored.
- A lookup never changes storage and never emits an event.
- Timestamps and roots never share a storage slot. Timestamps go in slots 0 to 8190, and roots in slots 8191 to 16381.
- The contract never calls another contract, so it cannot be re-entered.

## What was not checked

Nothing in the specification was left unproved. These points are outside the proofs, or are assumed by them:

- **The protocol's side.** The proofs assume that every block starts with one call from the system address, before any user transaction, and that it carries the right root. The contract stores whatever root it is given.
- **The system address.** The proofs assume that no user transaction can ever act as this address.
- **Block timestamps.** They are assumed never to be zero.
- **Hash collisions.** The proofs assume that no other contract's code has the same Keccak-256 hash as this one.
- **Other protocol contracts.** The contracts that the protocol also calls in each block (EIP-2935, EIP-7002 and EIP-7251) are assumed to hold the code from their EIPs and to be in a normal state.
- **Blocks before the Fusaka upgrade.** The proofs use Fusaka's rules. For the time before it, they assume that the storage started empty and that only the protocol's calls had written to it.
- **Later network upgrades.** New gas prices would change the gas figures in this report.
- **The EVM itself.** The proofs use a mathematical model of the EVM, not a real client such as Geth. In 58,893 test calls, the model and a separately written EVM agreed on results, gas and storage.
- **The other steps of a block.** Withdrawals, rewards and the move to the next block are proved to leave this contract alone. That a block has no further steps was read from the model's source code, not proved.
- **Out of scope.** The audit did not cover whether the beacon roots themselves are valid, how other contracts use them, or the transaction that deployed this contract.
