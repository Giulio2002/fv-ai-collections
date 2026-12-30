# Verified Bytecode Layout: `eip2935-block-hash`

| Fact | Value |
|---|---|
| Address | `0x0000F90827F1C53a10cb7A02335B175320002935` |
| Runtime | 83 bytes, 49 instructions, all reachable |
| Keccak-256 | `0x6e49e66782037c0555897870e29fa5e552daf4719552131a0abce779daec0a5d` |
| Jump destinations | `0x42`, `0x46` |
| Metadata or dead code | None |
| Deepest stack / largest memory | 4 words / 32 bytes |

Notation: `n` is the first 32 bytes of calldata as a number. Stacks are written top first. `8191` is `0x1fff`.

```
0x00  CALLER == SYSTEM_ADDRESS ?  --yes-->  0x46  slot (NUMBER-1) mod 8191 = calldata word  -->  STOP 0x52
  | no
0x1a  CALLDATASIZE != 32 ?        --yes--+
0x21  n > NUMBER - 1 ?            --yes--+-->  0x42  REVERT 0x45, no data
0x2c  NUMBER - n > 8191 ?         --yes--+
  | no
0x36  load slot n mod 8191        ------->  RETURN 0x41, 32 bytes
```

## 1. Dispatch

**Selector table: empty.** There are no function selectors. `CALLER` alone chooses the path, with a full-word comparison.

| Caller | Path | Entry | Jump taken at |
|---|---|---|---|
| `0xfffffffffffffffffffffffffffffffffffffffe` (`SYSTEM_ADDRESS`) | Submit | `0x46` | `0x19` |
| Anyone else | Read | `0x1a` | not taken |

**Fallback path: none.** Every call by another caller is treated as a read. A plain ETH transfer has empty calldata, so it reverts.

## 2. Block map

Lean uses decimal program counters, so both forms are given. Gas is the running total at the end of the block.

| Block | PCs (hex) | PCs (dec) | What it does | Next | Stack out | Gas |
|---|---|---|---|---|---|---:|
| A Caller check | `0x00–0x19` | 0–25 | Is the caller `SYSTEM_ADDRESS`? | G if yes, else B | `[]` | 21 |
| B Size check | `0x1a–0x20` | 26–32 | Is the calldata 32 bytes? | F if not, else C | `[]` | 42 |
| C Upper bound | `0x21–0x2b` | 33–43 | Is `n > NUMBER - 1`? | F if yes, else D | `[n]` | 74 |
| D Lower bound | `0x2c–0x35` | 44–53 | Is `NUMBER - n > 8191`? | F if yes, else E | `[n]` | 101 |
| E Answer | `0x36–0x41` | 54–65 | Return the word in slot `n mod 8191` | `RETURN` | none | 2,225 cold, 225 warm |
| F Reject | `0x42–0x45` | 66–69 | Revert with no data | `REVERT` | none | +5 |
| G Submit | `0x46–0x52` | 70–82 | Store the calldata word | `STOP` | none | 43 + `SSTORE` |

## 3. Annotated listing

```
A  0x00 CALLER             [caller]
   0x01 PUSH20 ff..fe      [SYSTEM_ADDRESS, caller]
   0x16 EQ                 [caller is SYSTEM_ADDRESS]
   0x17 PUSH1 0x46         [0x46, caller is SYSTEM_ADDRESS]
   0x19 JUMPI              []                                   true: go to 0x46

B  0x1a PUSH1 0x20         [32]
   0x1c CALLDATASIZE       [size, 32]
   0x1d SUB                [size - 32]
   0x1e PUSH1 0x42         [0x42, size - 32]
   0x20 JUMPI              []                                   nonzero: go to 0x42

C  0x21 PUSH0              [0]
   0x22 CALLDATALOAD       [n]
   0x23 PUSH1 0x01         [1, n]
   0x25 NUMBER             [NUMBER, 1, n]
   0x26 SUB                [NUMBER - 1, n]                      wraps only in block 0
   0x27 DUP2               [n, NUMBER - 1, n]
   0x28 GT                 [n > NUMBER - 1, n]
   0x29 PUSH1 0x42         [0x42, n > NUMBER - 1, n]
   0x2b JUMPI              [n]                                  true: go to 0x42

D  0x2c PUSH2 0x1fff       [8191, n]
   0x2f DUP2               [n, 8191, n]
   0x30 NUMBER             [NUMBER, n, 8191, n]
   0x31 SUB                [NUMBER - n, 8191, n]                cannot wrap: n <= NUMBER - 1
   0x32 GT                 [NUMBER - n > 8191, n]
   0x33 PUSH1 0x42         [0x42, NUMBER - n > 8191, n]
   0x35 JUMPI              [n]                                  true: go to 0x42

E  0x36 PUSH2 0x1fff       [8191, n]
   0x39 SWAP1              [n, 8191]
   0x3a MOD                [n mod 8191]
   0x3b SLOAD              [word]
   0x3c PUSH0              [0, word]
   0x3d MSTORE             []                                   memory[0..32) = word
   0x3e PUSH1 0x20         [32]
   0x40 PUSH0              [0, 32]
   0x41 RETURN             returns memory[0..32)

F  0x42 JUMPDEST           [] from B, [n] from C and D
   0x43 PUSH0              [0, ...]
   0x44 PUSH0              [0, 0, ...]
   0x45 REVERT             no data

G  0x46 JUMPDEST           []
   0x47 PUSH0              [0]
   0x48 CALLDATALOAD       [word]                               missing bytes read as zero
   0x49 PUSH2 0x1fff       [8191, word]
   0x4c PUSH1 0x01         [1, 8191, word]
   0x4e NUMBER             [NUMBER, 1, 8191, word]
   0x4f SUB                [NUMBER - 1, 8191, word]             wraps only in block 0
   0x50 MOD                [(NUMBER - 1) mod 8191, word]
   0x51 SSTORE             []
   0x52 STOP
```

## 4. Every way a run can end

| End | PC | When | Output | Storage |
|---|---|---|---|---|
| `STOP` | `0x52` | Submission succeeds | Empty | One slot written |
| `RETURN` | `0x41` | Read accepted | 32 bytes | Unchanged |
| `REVERT` | `0x45` | Wrong size, not yet past, or too old | Empty | Unchanged |
| Out of gas | Any priced opcode | Too little gas, or 2,300 or less left at `SSTORE` | Empty, all gas used | Unchanged |
| Static violation | `0x51` | `SYSTEM_ADDRESS` submits in a static frame | Empty, all gas used | Unchanged |

No run can hit an invalid opcode, an invalid jump, or a stack underflow or overflow.

## 5. Storage and transient storage

| Location | Content | Read at | Written at |
|---|---|---|---|
| Slot `k`, for `0 <= k <= 8190` | Hash of the newest submitted block `b` with `b mod 8191 = k`, or zero | `0x3b` | `0x51` |
| Slot 8191 and above | Never used | none | none |
| Transient storage | Never used | none | none |

- The block number is not stored next to the hash. Freshness depends on blocks C and D, and on the start-of-block call running in every block (A-1).
- The write slot depends only on `NUMBER`, never on calldata.
- The contract can receive ETH, through a successful call with value or a forced transfer. It has no way to send any (Q-2).

## 6. External calls

**None.** The code has no `CALL`, `STATICCALL`, `DELEGATECALL`, `CALLCODE`, `CREATE`, `CREATE2` or `SELFDESTRUCT`, and emits no logs. Its only embedded address is `SYSTEM_ADDRESS`.

Two parties call in:

| Caller | How | Gas |
|---|---|---|
| The protocol, as `SYSTEM_ADDRESS` | Once at the start of each block from Pectra on, with the parent hash as calldata | 30,000,000 |
| Any contract or account | Normally `STATICCALL`, with a 32-byte block number | Chosen by the caller |

## 7. Shared regions

| Region | Used by | Why it matters |
|---|---|---|
| `0x42–0x45` (revert) | The jumps at `0x20`, `0x2b` and `0x35` | The stack is `[]` or `[n]` on entry, so a lemma must allow both |

There are no internal functions and no return jumps. All three jumps to `0x42`, and the one to `0x46`, use constant targets.

## 8. How this map was checked

- Re-assembling the listing in section 3 gives exactly the pinned 83 bytes, and replaying it reproduces every stack note. It also matches the harness disassembly line by line.
- A small EVM written for this review reached all 49 instructions in 77,790 runs and never left them. The gas figures match EthLib's interpreter.
- In the Lean proofs (`docs/PLAN.md`), `read_ends` and `submit_ends` step the pinned `CODE` along every path, at any gas. Runs end only in the ways listed in section 4.
