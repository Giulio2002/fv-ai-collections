# EIP-2935 Historical Block Hash Contract — Formal Verification Specification

## Overview

This system contract keeps the last 8,191 block hashes in a ring buffer. At the start of each block the protocol calls it as `SYSTEM_ADDRESS` with the parent block hash. Anyone else can read a hash by block number. It is hand-written assembly with no ABI selectors, no owner and no upgrade path.

## Enrolled contracts

| Contract ID | Chain | Address | Size | Runtime Keccak-256 | Role |
|---|---|---|---:|---|---|
| `eip2935-block-hash` | Ethereum Mainnet (`1`) | `0x0000F90827F1C53a10cb7A02335B175320002935` | 83 B | `0x6e49e66782037c0555897870e29fa5e552daf4719552131a0abce779daec0a5d` | EIP-2935 ring-buffer storing last 8191 block hashes indexed by `blockNumber % 8191` |

The reference source is a guide for people. Proofs target the pinned runtime bytecode.

## Architecture and call boundaries

The contract makes no external calls. `CALLER` alone selects the path: `SYSTEM_ADDRESS = 0xfffffffffffffffffffffffffffffffffffffffe` writes, any other caller reads. Reads are normally made with `STATICCALL`.

## State model

`N = 8191`. Slot `k`, for `0 <= k < N`, holds the hash of the most recent block `b` with `b mod N == k` that has been submitted, or zero. No other slot is used. Block numbers are not stored, so freshness depends entirely on the window check in F-2.

## Functional requirements

- **F-1 Submit** — *Caller*: `SYSTEM_ADDRESS`. *Effects*: `storage[(NUMBER - 1) mod N] = calldata[0..32)`, with missing bytes read as zero. *Returns*: empty data. No calldata-size or value check, and no log.
- **F-2 Read** — *Caller*: anyone else. Let `n` be the 32-byte big-endian input. *Reverts with empty data if*: `CALLDATASIZE != 32`; `n > NUMBER - 1`; or `NUMBER - n > N`. *Otherwise returns*: the 32-byte word `storage[n mod N]`. The accepted range is `max(0, NUMBER - 8191) <= n <= NUMBER - 1`. No storage write and no log.

## Security invariants

- **I-1 Write authority (transition).** Storage changes only when `CALLER == SYSTEM_ADDRESS`, and then only in slot `(NUMBER - 1) mod 8191`.
- **I-2 Correct answer.** Suppose F-1 ran once in every block from `m + 1` to `NUMBER`, each time with that block's parent hash. Then for every accepted `n >= m`, F-2 returns the hash of block `n`. In particular, no later submission has overwritten slot `n mod N`.
- **I-3 No stale answers.** With `n` in range, F-2 never returns the hash of block `n - 8191` or `n + 8191`, under the same premise as I-2.
- **I-4 Slot range.** Both paths access only slots 0 to 8190.

## Arithmetic and rounding

`NUMBER - 1` wraps only at block 0, which cannot occur after activation (A-2). `NUMBER - n` is evaluated only after `n <= NUMBER - 1`, so it cannot underflow.

## Assumptions

- **A-1** The protocol calls F-1 as `SYSTEM_ADDRESS` once per block, before user transactions, with the parent block hash. No user transaction can have this caller, because no key for the address is known.
- **A-2** `NUMBER >= 1` on every call.

## Out of scope

Correct behaviour of consensus clients, the deployment transaction, and blocks before activation (see Q-1 in the threat model).

## Appendix A — ABI, selectors and events

Generated from the verified contract ABI. "In code" means the 4-byte selector occurs as a `PUSH` immediate in the pinned runtime bytecode; it is an interface check, not a proof of dispatch. A "no" means the compiler tests that selector in another form (for example an all-zero selector), not that the function is missing.

### `eip2935-block-hash`

No verified ABI is published for this address; the interface is specified in the body above.
