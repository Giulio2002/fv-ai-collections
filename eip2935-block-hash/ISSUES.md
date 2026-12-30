# EIP-2935 block hash contract: problems that matter

There is one, and it is not a bug in the contract: calling the contract is safe. The risk is for bridges and proof systems that read its storage directly, because they can accept the wrong block's hash if they leave out a check that the contract normally does for them.

## [WEIRD-6] Reading a storage slot directly can give you the hash of a different block

**Who is affected:** Users of a bridge, light client or proof system that reads block hashes through a storage proof (or `eth_getStorageAt`) instead of calling the contract. If its verifier does not check the block range, it can accept a wrong block hash as genuine, and anything that relies on that hash is at risk, including funds.

**When:** The requested block `n` is outside the 8,191-block window of the block `B` whose state is being read. The contract keeps the hash of block `n` in slot `n % 8191`, reuses that slot every 8,191 blocks, and does not store the block number next to it. For example, in the state of block 24,000,000, the slot for block 23,990,000 holds the hash of block 23,998,191. The storage proof is valid, but the hash belongs to another block. A call to the contract for the same block would revert. If the person submitting the proof can choose `n` or `B`, they can cause this mismatch on purpose.

**Where:** `source/eip2935-block-hash.eas:47-72` (the range checks at lines 47-66 run only when the contract is called; lines 68-72 pick the slot)

**What to do:** The deployed contract cannot change, so the verifier has to do the check:
- Before using the slot, require `n < B && B - n <= 8191`, where `B` is the number of the block whose state root the proof uses. `B` must itself be verified, not just supplied by the user.
- Reject a zero value.
- If you also decode the block header behind the hash, check that its number equals `n`.
- If you can, call the contract instead. It does the range check for you.

**How sure we are:** Proved, for what the slot holds once `n` is too old. Whether any live bridge or proof system leaves out the check was not investigated.
