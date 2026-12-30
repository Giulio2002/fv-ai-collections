# EIP-4788 Beacon Roots: problems that matter

Two problems, both for contracts that look up roots here. The contract never returns a wrong root and holds no user funds, but a caller that reads too much into a successful or failed lookup can be misled. At worst, it accepts proofs that are days old.

## [INACCURACY-2] A successful lookup does not mean the root is recent

**Who is affected:** Staking protocols, restaking systems and bridges that rely on old lookups failing. They can accept an outdated proof, for example one that shows a validator's balance before it was slashed.
**When:** A root is commonly said to be available for about 27 hours (8,191 slots). In fact it stays until a later block overwrites its entry. If the slot that would do so is missed, the root stays readable for at least another 27 hours, with no upper limit. For example, a root can still be returned 54 hours after it was stored. If 1% of slots are missed at random, about 80 of the 8,191 entries are older than 27 hours at any time, and whoever submits a proof can choose one of them.
**Where:** `source/eip4788-beacon-root.eas:81-94` (the lookup compares timestamps but never checks the age)
**What to do:** The deployed contract cannot change. Callers that need fresh data must check the age themselves, for example `require(block.timestamp - t <= MAX_AGE)`.
**How sure we are:** Proved that old roots stay readable this way. We did not look for deployed contracts that rely on the 27 hours.

## [WEIRD-1] A lookup that runs out of gas looks like a missing root

**Who is affected:** Contracts that treat a failed lookup as proof that a slot was missed or a root has expired. Whoever sends the transaction can make them act on a false "not found".
**When:** A lookup needs up to 4,320 gas. With less, it fails with empty data, exactly as it does for a missing root. There are two risky designs:

- The caller caps the lookup's gas below 4,320.
- A helper contract does the lookup and returns "found" or "not found" to another contract. The sender can pick a gas limit that starves the lookup but leaves the outer contract enough gas to finish. In our test, the helper spent 43,250 gas before the lookup, and gas limits from 71,878 to 74,883 made the outer contract record an existing root as missing. If the outer contract has to do more afterwards, the helper must have spent more first: roughly 300,000 gas for one storage update.

A contract that does the lookup itself and forwards all its gas has at most 68 gas left after such a failure, too little to act on it.
**Where:** `source/eip4788-beacon-root.eas:87` and `:100` (the storage reads that can run out of gas), `:94` (the revert for a missing root)
**What to do:** The deployed contract cannot change. Do not cap the gas of a lookup. Before the lookup, a helper should require clearly more gas than it needs, for example `require(gasleft() >= 20_000)`, so that a failure cannot come from low gas. Send no ETH with the lookup.
**How sure we are:** Proved for the lookup itself, and reproduced in an EVM model for the helper case. The suggested 20,000 gas margin is our calculation at current gas prices, not tested. We do not know of a deployed contract with either design.
