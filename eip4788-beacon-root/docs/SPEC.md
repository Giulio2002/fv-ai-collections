# EIP-4788 Beacon Roots Contract — Formal Verification Specification

## Overview

This system contract exposes recent parent beacon block roots to the EVM. At the start of each block the protocol calls it as `SYSTEM_ADDRESS` with the parent beacon block root. Anyone else can look up a root by the timestamp of the execution block in which it was stored. It is hand-written assembly with no selectors, owner or upgrade path.

## Enrolled contracts

| Contract ID | Chain | Address | Size | Runtime Keccak-256 | Role |
|---|---|---|---:|---|---|
| `eip4788-beacon-root` | Ethereum Mainnet (`1`) | `0x000F3df6D732807Ef1319fB7B8bB8522d0Beac02` | 97 B | `0xf57acd40259872606d76197ef052f3d35588dadf919ee1f0e3cb9b62d3f4b02c` | EIP-4788 ring-buffer storing parent beacon block roots indexed by `timestamp % 8191` |

The reference source is a guide for people. Proofs target the pinned runtime bytecode.

## Architecture and call boundaries

The contract makes no external calls. `CALLER == SYSTEM_ADDRESS = 0xfffffffffffffffffffffffffffffffffffffffe` selects the write path. Every other caller reads.

## State model

`N = 8191`. There are two parallel ring buffers:

- `ts[k]` at slot `k`, for `0 <= k < N`: the timestamp stored for index `k`, or zero.
- `root[k]` at slot `N + k`: the root stored together with `ts[k]`.

The root stored in the block with timestamp `t` is the root of that block's *parent* beacon block.

## Functional requirements

- **F-1 Set** — *Caller*: `SYSTEM_ADDRESS`. *Effects*: with `k = TIMESTAMP mod N`, `ts[k] = TIMESTAMP` and `root[k] = calldata[0..32)`, with missing bytes read as zero. *Returns*: empty data. No calldata-size or value check, and no log.
- **F-2 Get** — *Caller*: anyone else. Let `t` be the 32-byte big-endian input. *Reverts with empty data if*: `CALLDATASIZE != 32`; `t == 0`; or `ts[t mod N] != t`. *Otherwise returns*: the 32-byte word `root[t mod N]`. No storage write and no log.

## Security invariants

- **I-1 Write authority (transition).** Storage changes only when `CALLER == SYSTEM_ADDRESS`, and then only in slots `TIMESTAMP mod 8191` and `8191 + (TIMESTAMP mod 8191)`.
- **I-2 Pairing (state invariant).** From empty storage, if `ts[k] != 0` then `ts[k] mod N == k`, and `root[k]` is the calldata of the latest F-1 call made at timestamp `ts[k]`.
- **I-3 Correct answer.** If F-2 succeeds for `t`, the returned word is exactly the one supplied by the latest F-1 call at timestamp `t`. F-2 never returns a root stored at another timestamp.
- **I-4 Zero is never valid.** `t == 0` reverts even though unwritten `ts[0]` equals zero.
- **I-5 Slot range.** Only slots 0 to 16381 are ever accessed, and the two buffers do not overlap.

## Arithmetic and rounding

Only `mod N` and `+ N` are used, and neither can overflow. The comparison `ts[k] == t` uses all 256 bits.

## Assumptions

- **A-1** The protocol calls F-1 as `SYSTEM_ADDRESS` once per block, before user transactions, with the correct root. No user transaction can have this caller.
- **A-2** Block timestamps are non-zero and strictly increasing.

## Out of scope

Validity of the root itself, Merkle proofs built on it, and the deployment transaction.

## Appendix A — ABI, selectors and events

Generated from the verified contract ABI. "In code" means the 4-byte selector occurs as a `PUSH` immediate in the pinned runtime bytecode; it is an interface check, not a proof of dispatch. A "no" means the compiler tests that selector in another form (for example an all-zero selector), not that the function is missing.

### `eip4788-beacon-root` — `BeaconRootsPredeploy` (solc 0.8.35)


Fallback / receive: none declared (unmatched calldata must revert).
