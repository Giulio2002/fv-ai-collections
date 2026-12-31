# WETH9 — Formal Verification Specification

## Overview

WETH9 is canonical Wrapped Ether on Ethereum mainnet. It takes ETH deposits, credits an ERC-20 balance 1:1, and pays ETH back on withdrawal. It is immutable, with no owner, pause, fee or upgrade path. The verified source was compiled with Solidity 0.4.19, so arithmetic is unchecked and calldata length is not validated.

## Enrolled contracts

| Contract ID | Chain | Address | Size | Runtime Keccak-256 | Role |
|---|---|---|---:|---|---|
| `weth9` | Ethereum Mainnet (`1`) | `0xC02aaA39b223FE8D0A0e5C4F27eAD9083C756Cc2` | 3,124 B | `0xd0a06b12ac47863b5c7be4185c2deaad1c61557033f56c7d4ea74429cbb25e23` | Sole contract in scope |

The reference source is a guide for people. Proofs target the pinned runtime bytecode.

## Architecture and call boundaries

The contract makes one kind of external call: `withdraw` sends ETH to `msg.sender` with `CALL`, empty calldata and only the 2,300-gas stipend. The recipient is arbitrary code. Everything else is internal, and `transfer` runs the `transferFrom` body with `src = msg.sender`.

## State model

Solidity 0.4.19 publishes no layout metadata; this layout is derived from the verified source.

| Slot | Contents |
|---:|---|
| 0 | `name` = "Wrapped Ether" |
| 1 | `symbol` = "WETH" |
| 2 | `decimals` = 18 (`uint8`) |
| 3 | `balanceOf`: `address => uint256`, in wei |
| 4 | `allowance`: `owner => spender => uint256`, in wei |

`B` is the contract's ETH balance. `S` is the mathematical sum of `balanceOf` over all addresses, not reduced modulo 2^256.

## Functional requirements

Common rules: a failed call leaves storage and logs unchanged. Every function except `deposit` and the fallback reverts if `CALLVALUE != 0`. Missing calldata bytes read as zero, and the upper 12 bytes of address arguments are ignored.

- **F-1 `deposit()`** — *Caller*: anyone, payable. *Effects*: `balanceOf[caller] += CALLVALUE`. *Emits*: `Deposit(caller, CALLVALUE)`, including when the value is zero. *Returns*: empty data.
- **F-2 Fallback** — Any calldata shorter than 4 bytes, or whose selector matches no function, behaves as F-1. It never reverts for an unknown selector.
- **F-3 `withdraw(wad)`** — *Reverts if*: `balanceOf[caller] < wad`, or the ETH transfer fails. *Effects, in order*: `balanceOf[caller] -= wad`; then `CALL` to `caller` with value `wad`, empty calldata and 2,300 gas available to the callee. *Emits*: `Withdrawal(caller, wad)` after the call. *Returns*: empty data. `wad == 0` succeeds if the call does.
- **F-4 `approve(guy, wad)`** — Sets `allowance[caller][guy] = wad`, overwriting any earlier value. *Emits*: `Approval(caller, guy, wad)`. *Returns*: `true`.
- **F-5 `transferFrom(src, dst, wad)`** — *Reverts if*: `balanceOf[src] < wad`; or `src != caller`, `allowance[src][caller] != 2^256-1` and `allowance[src][caller] < wad`. *Effects*: in the finite-allowance case with `src != caller`, `allowance[src][caller] -= wad`; then `balanceOf[src] -= wad`; then `balanceOf[dst] += wad`. *Emits*: `Transfer(src, dst, wad)`. *Returns*: `true`. When `src == dst` the balance is unchanged.
- **F-6 `transfer(dst, wad)`** — Same as F-5 with `src = caller`, so no allowance is read or written.
- **F-7 Getters** — `totalSupply()` returns `B`. `balanceOf`, `allowance`, `name`, `symbol` and `decimals` return their storage values. None writes storage or logs.

## Security invariants

- **I-1 Solvency (state invariant and at the external call).** `S <= B` in every reachable state, and also while the `CALL` in `withdraw` is executing. It is an inequality because ETH can be forced in without a deposit. The base case is deployment, where `S == 0`.
- **I-2 Exact flow (transition).** Ignoring forced ETH, each top-level call changes `S` and `B` by the same amount: `+CALLVALUE` in F-1 and F-2, `-wad` in F-3, zero elsewhere. This must hold with nested calls during `withdraw`.
- **I-3 No unauthorised debit (transition).** `balanceOf[a]` decreases only if `a == caller` in F-3 or F-6, or `a == src` in F-5 with `caller == src` or sufficient allowance.
- **I-4 Allowance integrity (transition).** `allowance[a][s]` changes only when `caller == a` in F-4, or by `-wad` when `caller == s` in F-5. A value of `2^256-1` is never decremented.
- **I-5 Reentrancy.** The caller's balance is already reduced when `withdraw` makes its external call, so no nested sequence can withdraw the same balance twice. Prove this for an arbitrary callee. Do not rely on the 2,300-gas limit.
- **I-6 No overflow.** `balanceOf[a] + x` never wraps in F-1 or F-5. For F-1 this follows from I-1, since `S + CALLVALUE <= B < 2^256` once the value has arrived. For F-5 it follows from `balanceOf[src] + balanceOf[dst] <= S` when `src != dst`.
- **I-7 Redeemability.** If `balanceOf[a] >= wad` and `a` accepts a plain 2,300-gas transfer, `a` can withdraw `wad` given enough outer gas. No other account can prevent this.

## Arithmetic and rounding

All amounts are in wei with no scaling or rounding. Solidity 0.4.19 does not check overflow; I-6 states why it cannot occur, and it must be proved rather than taken as a hypothesis on each function.

## Assumptions

- **A-1** The `withdraw` recipient is arbitrary: it may succeed, revert, or reenter. Theorems are parameterised by it, with one accepting and one reverting witness.
- **A-2** The total ETH in the world state is below 2^256 wei, so crediting `CALLVALUE` to the contract's balance does not wrap.

## Out of scope

Constructor code. Forced ETH is in scope for I-1 only as an increase in `B`.

## Appendix A — ABI, selectors and events

Generated from the verified contract ABI. "In code" means the 4-byte selector occurs as a `PUSH` immediate in the pinned runtime bytecode; it is an interface check, not a proof of dispatch. A "no" means the compiler tests that selector in another form (for example an all-zero selector), not that the function is missing.

### `weth9` — `WETH9` (solc 0.4.19)

| Selector | Signature | Mutability | Returns | In code |
|---|---|---|---|---|
| `0xdd62ed3e` | `allowance(address,address)` | view | `(uint256)` | yes |
| `0x095ea7b3` | `approve(address,uint256)` | nonpayable | `(bool)` | yes |
| `0x70a08231` | `balanceOf(address)` | view | `(uint256)` | yes |
| `0x313ce567` | `decimals()` | view | `(uint8)` | yes |
| `0xd0e30db0` | `deposit()` | payable | — | yes |
| `0x06fdde03` | `name()` | view | `(string)` | yes |
| `0x95d89b41` | `symbol()` | view | `(string)` | yes |
| `0x18160ddd` | `totalSupply()` | view | `(uint256)` | yes |
| `0xa9059cbb` | `transfer(address,uint256)` | nonpayable | `(bool)` | yes |
| `0x23b872dd` | `transferFrom(address,address,uint256)` | nonpayable | `(bool)` | yes |
| `0x2e1a7d4d` | `withdraw(uint256)` | nonpayable | — | yes |

Fallback / receive: fallback (payable).

| Event (`*` = indexed) | topic0 |
|---|---|
| `Approval(address*,address*,uint256)` | `0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925` |
| `Deposit(address*,uint256)` | `0xe1fffcc4923d04b559f4d29a8bfc6cda04eb5b0d3c460751c2402c5c5cc9109c` |
| `Transfer(address*,address*,uint256)` | `0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef` |
| `Withdrawal(address*,uint256)` | `0x7fcf532c15f0a6db0bd6d0e038bea71d30d808c7d98cb3bf7268a95bf5081b65` |
