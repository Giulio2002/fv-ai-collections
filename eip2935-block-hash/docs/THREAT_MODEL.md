# Threat Model: EIP-2935 Historical Block Hash Contract

## Assets

- Integrity of historical block hashes, which bridges, light clients and proof systems treat as consensus data.
- Availability of reads across the whole 8,191-block window.

## Actors and capabilities

| Actor | Trusted? | Can do | Must never be able to do |
|---|---|---|---|
| Any account or contract | No | Call with any calldata, value and gas | Write storage, or obtain a hash for the wrong block |
| `SYSTEM_ADDRESS` (protocol) | Yes | Write one slot per block | Not constrained beyond I-1 |

## Trust assumptions

- The protocol makes the per-block call correctly (A-1).

## Threats

| ID | Threat | How it would work here | Must be excluded by | Severity |
|---|---|---|---|---|
| T-1 | Forged hash | A non-system caller reaches the write path through a truncated or mis-ordered address comparison | F-1, I-1 | Critical |
| T-2 | Stale hash accepted | An off-by-one in the window lets `n = NUMBER - 8192` through; its slot now holds a hash 8,191 blocks newer | F-2, I-3 | Critical |
| T-3 | Future or current block accepted | `n = NUMBER` passes the check and returns the hash of block `NUMBER - 8191` | F-2, I-2, I-3 | Critical |
| T-4 | Huge input wraps into the window | `n` near 2^256 makes `NUMBER - n` small after wrapping | F-2 | Critical |
| T-5 | Modulus mismatch | Write and read paths use different index formulas | I-2, I-4 | High |
| T-6 | Malformed calldata accepted | Input of a length other than 32 is read as a padded number | F-2 | Medium |

## Severity rubric

- **Critical**: any caller can store a hash, or a read returns the wrong block's hash.
- **High**: valid reads in the window fail.
- **Medium**: malformed input is accepted without returning a wrong hash.
- **Low**: documentation differences.

## Known quirks (not bugs)

- **Q-1** A slot never yet written reads as zero, and F-2 returns that zero rather than reverting. This affected only the first 8,191 blocks after activation.
- **Q-2** Neither path checks `CALLVALUE`. ETH sent with a successful read stays in the contract forever.
- **Q-3** The submit path accepts any calldata length.
- **Q-4** The window is 8,191 blocks, much longer than the 256 blocks of the `BLOCKHASH` opcode.

## Out of scope

- Consensus faults, and reorganisations that change recent hashes.
- Callers that do not check `CALL` success.
