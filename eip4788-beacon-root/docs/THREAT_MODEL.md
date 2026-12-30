# Threat Model: EIP-4788 Beacon Roots Contract

## Assets

- Integrity of beacon roots used by staking protocols, restaking systems and bridges to prove validator state.
- Availability of recent roots.

## Actors and capabilities

| Actor | Trusted? | Can do | Must never be able to do |
|---|---|---|---|
| Any account or contract | No | Call with any calldata, value and gas | Write storage, or get a root for a timestamp that was not stored |
| `SYSTEM_ADDRESS` (protocol) | Yes | Write one pair of slots per block | Not constrained beyond I-1 |

## Trust assumptions

- The protocol makes the per-block call correctly (A-1) and timestamps increase (A-2).

## Threats

| ID | Threat | How it would work here | Must be excluded by | Severity |
|---|---|---|---|---|
| T-1 | Forged root | A non-system caller reaches the write path | F-1, I-1 | Critical |
| T-2 | Zero-timestamp lookup | `t = 0` matches an unwritten slot and returns an attacker-useful zero root | F-2, I-4 | Critical |
| T-3 | Stale root after wraparound | `t` and `t + 8191` share an index and the timestamp comparison is missing or truncated | F-2, I-2, I-3 | Critical |
| T-4 | Buffer overlap | A root is written where a timestamp is expected, so a chosen root passes as a timestamp | I-2, I-5 | Critical |
| T-5 | Malformed calldata accepted | Short or long input is treated as a timestamp | F-2 | Medium |

## Severity rubric

- **Critical**: any caller can store a root, or a read returns a root for the wrong timestamp.
- **High**: a stored, unexpired root cannot be read.
- **Medium**: malformed input is accepted without returning a wrong root.
- **Low**: documentation differences.

## Known quirks (not bugs)

- **Q-1** The lookup key is the execution block's timestamp, but the value is the *parent* beacon block's root. Integrators often get this off by one.
- **Q-2** Missed slots have no entry, so a lookup for such a timestamp reverts.
- **Q-3** Retention is time-based. With 12-second slots, a timestamp's index is reused after 8,191 slots (about 27 hours), because 12 and 8191 are coprime.
- **Q-4** Neither path checks `CALLVALUE`. ETH sent with a successful read is locked forever.
- **Q-5** The set path accepts any calldata length.

## Out of scope

- Consensus faults and incorrect proof verification in consuming contracts.
