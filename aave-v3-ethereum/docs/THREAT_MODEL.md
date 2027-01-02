# Threat Model: Aave v3 Pool (Ethereum Mainnet)

## Assets

- Control of the Pool's code, through the proxy's immutable admin.
- Authority over aTokens and debt tokens, which obey calls from the Pool address.
- User configuration, eMode and position-manager approvals.
- Reserve and eMode configuration, which sets every risk limit.
- Correct arguments to the logic libraries, which run with full access to Pool storage.

## Actors and capabilities

| Actor | Trusted? | Can do | Must never be able to do |
|---|---|---|---|
| Any account or contract | No | Call every public operation, batch with `multicall`, receive flash loans, reenter from callbacks and tokens | Act as another `msg.sender` towards the libraries; change configuration; upgrade |
| Position manager of `u` | By `u`, for collateral flags and eMode only | Call the two `OnBehalfOf` functions for `u` | Withdraw or borrow for `u`, or grant roles |
| aToken of a reserve | Yes (A-3) | Call `finalizeTransfer` for its own asset | Do so for another asset |
| Pool configurator | Yes | Set configuration, eModes, premium, new reserves, grace periods | Change user positions directly, the implementation or the initialiser |
| Pool admin (ACL) | Yes | Rescue tokens held by the Pool address | Configure reserves through the Pool |
| Umbrella | For deficits | Burn its own aTokens against a deficit | Act for another account |
| Flash borrower (ACL) | For fees only | Take `flashLoan` without premium | Skip repayment or the premium in `flashLoanSimple` |
| Proxy admin (addresses provider) | Yes | Upgrade | Use the Pool through the proxy |

A compromised provider owner controls the implementation and every role. A compromised configurator can set unsafe risk parameters, but cannot move funds with one Pool call.

## Trust assumptions

- The five libraries, provider, ACL manager, oracle and tokens are not enrolled (A-1, A-2, A-3).
- Lending safety, including the health factor, rests on A-1 and is not proved here.
- `permit` on an arbitrary asset is an untrusted call (A-4).

## Threats

| ID | Threat | How it would work here | Must be excluded by | Severity |
|---|---|---|---|---|
| T-1 | Unauthorised upgrade | A non-admin reaches `upgradeTo`, or proxy `initialize` runs again on the live proxy | F-1, F-3, I-1, I-2 | Critical |
| T-2 | Re-initialisation | `initialize(provider)` succeeds at revision 12, or on the bare implementation | F-4, I-3 | High |
| T-3 | Wrong account debited | `withdraw` or `repayWithATokens` passes a caller-chosen account as `user`, or the configuration slot of someone else | F-8, F-11, I-5 | Critical |
| T-4 | Wrong eMode or configuration slot | `borrow` on behalf of `u` passes the caller's eMode or configuration, so the library checks the wrong position | F-10, F-12, I-5 | Critical |
| T-5 | Sender spoofing in batches | `multicall` changes `msg.sender`, so inner calls act as the Pool, which aTokens trust | F-5, I-5 | Critical |
| T-6 | Configuration by a stranger | `setConfiguration`, `initReserve` or an eMode setter runs before or without the role check | F-20, F-22, I-4, I-8 | Critical |
| T-7 | Forged transfer hook | A contract other than the aToken calls `finalizeTransfer` to clear a user's collateral flag | F-9, I-5 | High |
| T-8 | Reentrancy during a state change | A token or `permit` target calls `borrow` or `flashLoan` while `withdraw` has half-updated reserve data | I-7, F-15 | Critical |
| T-9 | Position-manager escalation | A manager sets approvals for itself, keeps the role after revocation, or acts for a user that never approved it | F-6, F-13, F-14, I-6 | High |
| T-10 | Fee waiver abuse | `flashLoan` reports `waived` for the receiver or `onBehalfOf` and not for the caller, or uses a wrong premium | F-15, F-16 | Medium |
| T-11 | Permit failure misuse | A front-run `permit` blocks the call, or a permit for another owner is used | F-7, F-11, I-10 | Medium |
| T-12 | Library argument corruption | Storage references are passed in the wrong order, or a struct field is misplaced, so the library writes unrelated slots | F-7, F-12, F-21, I-8 | Critical |
| T-13 | Direct token call by the entry layer | The Pool's own code issues a token call with user-chosen data | F-19, I-9 | High |

## Severity rubric

- **Critical**: unauthorised upgrade or configuration; an operation run for an account that did not make or permit it; a guarded function entered twice; corrupted library arguments.
- **High**: restricted functions open to others; re-initialisation; position-manager escalation.
- **Medium**: wrong premium or waiver; a wrong view result that affects integrators.
- **Low**: differences in error or event data with no effect on state.

## Known quirks (not bugs)

- **Q-1** Risk checks are not in the enrolled bytecode. A missing health-factor check there is expected.
- **Q-2** `flashLoan` and `flashLoanSimple` do not set the reentrancy flag. The receiver may call the Pool, including nested flash loans, during the callback.
- **Q-3** `multicall`, `approvePositionManager` and `renouncePositionManagerRole` are not guarded.
- **Q-4** `supplyWithPermit` and `repayWithPermit` ignore a failed `permit`. The call can still succeed on an existing allowance. An `asset` without code reverts.
- **Q-5** A user must approve itself as position manager to use the `OnBehalfOf` functions for itself.
- **Q-6** The Pool stores reserve configuration and the flash-loan premium without range checks. The configurator is expected to validate them.
- **Q-7** `borrow` accepts modes 0 and 1 at this layer. The library rejects them.
- **Q-8** `FLASHLOAN_PREMIUM_TO_PROTOCOL` is a constant 100%. All premium goes to the treasury.
- **Q-9** `getReserveData` returns zeros for removed features and a mock stable debt token.
- **Q-10** The proxy admin is immutable and is not in the EIP-1967 admin slot. `admin()` called by anyone else is delegated and reverts.
- **Q-11** `eModeCategory.isolated` is unrelated to the removed isolation mode with debt ceilings.
- **Q-12** Calling `approvePositionManager` with the current value succeeds without an event.

## Out of scope

- Health-factor bypass, index manipulation, bad debt, rounding and liquidation economics. They are in libraries that are not enrolled.
- Oracle failures, unsafe risk parameters and governance attacks.
- Replay of token permits. The `permit` domain belongs to each token.
