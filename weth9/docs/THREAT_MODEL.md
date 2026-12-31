# Threat Model: WETH9

## Assets

- All ETH held by the contract, which backs every WETH balance.
- User balances and allowances, including the unlimited approvals held by many DeFi contracts.
- Liveness of `withdraw`.

## Actors and capabilities

| Actor | Trusted? | Can do | Must never be able to do |
|---|---|---|---|
| Any account or contract | No | Call anything with any calldata, value and gas; reenter from `withdraw` | Obtain WETH without ETH, take ETH without burning WETH, or block another account's withdrawal |
| Approved spender | No | Move up to its allowance from the owner to any address | Exceed a finite allowance or touch another owner |
| ETH forcer (`SELFDESTRUCT`, block rewards) | No | Increase the ETH balance without a deposit | Decrease it, or change any WETH balance |

There is no privileged role.

## Trust assumptions

- The withdrawal recipient is untrusted (A-1). The only environmental assumption is the ETH supply bound (A-2).

## Threats

| ID | Threat | How it would work here | Must be excluded by | Severity |
|---|---|---|---|---|
| T-1 | Double withdrawal | The recipient reenters `withdraw` before its balance is reduced | F-3, I-1, I-5 | Critical |
| T-2 | Unbacked minting | Unchecked addition wraps, or a self-transfer with `src == dst` credits a stale balance | F-5, I-2, I-6 | Critical |
| T-3 | Unauthorised transfer | `transferFrom` skips the allowance check when `src != caller`, or checks the wrong pair | F-5, I-3, I-4 | Critical |
| T-4 | Ignored transfer failure | `withdraw` burns WETH although the ETH `CALL` failed | F-3, I-2 | High |
| T-5 | Unlimited allowance mishandled | `2^256-1` is decremented, or another value is treated as unlimited | F-5, I-4 | High |
| T-6 | Storage collision | An address with dirty upper bits, or a balance key, aliases an allowance entry or slots 0 to 2 | F-1, F-5, I-3 | High |
| T-7 | Withdrawal lockout | A third party makes a holder's `withdraw` fail | I-7 | High |
| T-8 | Accidental value loss | ETH sent to a non-payable function is accepted without credit | F-4, F-7, I-2 | Medium |

## Severity rubric

- **Critical**: unbacked WETH, theft of ETH or WETH, or `S > B`.
- **High**: allowance bypass, WETH burned without paying ETH, or permanent lockup of a user's funds.
- **Medium**: wrong or missing event, or ERC-20 behaviour that differs from F-1 to F-7 without loss.
- **Low**: documentation differences.

## Known quirks (not bugs)

- **Q-1** `totalSupply()` is the ETH balance, not the sum of balances, so forced ETH raises it.
- **Q-2** Unknown selectors deposit. A mistyped or unsupported call, such as `permit`, succeeds silently and mints zero WETH.
- **Q-3** Contracts that need more than 2,300 gas to receive ETH cannot withdraw directly.
- **Q-4** `approve` has the usual ERC-20 race when changing a non-zero allowance.
- **Q-5** Transfers to the zero address or to WETH9 itself succeed and lock those tokens.
- **Q-6** Truncated calldata is zero-padded rather than rejected.

## Out of scope

- Phishing for approvals, and integrators that assume `permit` exists.
- Changes in EVM gas pricing that affect Q-3.
