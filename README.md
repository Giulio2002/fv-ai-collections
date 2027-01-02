# fv-ai-collections

Formal verifications written by AI agents and checked by Lean 4: proofs about the **deployed bytecode** of Ethereum contracts, built on [EthLib](https://github.com/ethereum/EthLib).

| Project | Guarantees proved | EVM rules | Verified |
|---|---|---|---|
| [`aave-v3-ethereum`](aave-v3-ethereum/) | 97 | fusaka | 2027-01-02 |
| [`eip2935-block-hash`](eip2935-block-hash/) | 17 | fusaka | 2026-12-30 |
| [`eip4788-beacon-root`](eip4788-beacon-root/) | 18 | fusaka | 2026-12-30 |
| [`weth9`](weth9/) | 39 | fusaka | 2026-12-31 |

## What "verified" means here

- Lean's kernel checked that every listed guarantee holds for the exact bytecode, using only Lean's three standard axioms.
- The guarantees were written without seeing the bytecode, then locked before the proofs started.

**What it does not mean**

- It covers only the guarantees in each project's `Spec/` folder, under the assumptions its report lists.
- The specs, proofs and reviews were written by AI agents. Lean checks the proofs, but no person has independently reviewed whether each spec asks for the right things. Please read it before you rely on it.
- The proofs trust EthLib's model of the EVM, for the fork in the table. Mainnet may have moved to a newer one.
- These are not audits by, or endorsements from, the teams behind the contracts.

Contract sources in `source/` keep their original licences. Everything else is under the [MIT licence](LICENSE).
