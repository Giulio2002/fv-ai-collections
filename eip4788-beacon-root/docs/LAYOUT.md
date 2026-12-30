# Bytecode Layout: `eip4788-beacon-root`

> **Address**: `0x000F3df6D732807Ef1319fB7B8bB8522d0Beac02` | **Size**: 97 bytes | **Fork**: `fusaka` | **Keccak-256**: `0xf57acd40259872606d76197ef052f3d35588dadf919ee1f0e3cb9b62d3f4b02c`

- **59 instructions, all executable and all reachable.** There is no metadata tail, no dead code and no loop.
- **No selectors.** The path depends on the caller, the calldata size and one storage word.
- **No calls, no logs, no transient storage, no hashing.** The code never reads `CALLVALUE`.

`N` is 8191 throughout.

---

## 1. Control flow

```
0x00  caller == SYSTEM_ADDRESS ?  -- yes -->  0x4d  store the pair, STOP
        | no
0x1a  calldata size == 32 ?       -- no --->  0x21  revert, no data
        | yes
0x24  t == 0 ?                    -- yes -->  0x49  revert, no data
        | no
0x2c  ts[t mod N] == t ?          -- no --->  0x39  revert, no data
        | yes
0x3c  return root[t mod N], 32 bytes
```

All four jumps are `JUMPI`s to constant targets, and all go forward:

| Jump at | Target | Taken when |
|---|---|---|
| `0x19` | `0x4d` | the caller is `SYSTEM_ADDRESS` |
| `0x20` | `0x24` | the calldata size is 32 |
| `0x2b` | `0x49` | `t` is 0 |
| `0x38` | `0x3c` | the stored timestamp equals `t` |

These four targets are the only valid `JUMPDEST`s.

---

## 2. Entry table (in place of a selector table)

There is no selector table and no separate fallback or receive path. Every call starts at `0x00`:

| Caller | Calldata | Ends at | Result |
|---|---|---|---|
| `SYSTEM_ADDRESS` | anything, even empty | `0x60` `STOP` | writes the pair, returns nothing |
| anyone else | not 32 bytes: empty, short, or an ABI call of 36 bytes | `0x23` `REVERT` | no data |
| anyone else | 32 zero bytes | `0x4c` `REVERT` | no data |
| anyone else | 32 bytes, timestamp not stored | `0x3b` `REVERT` | no data |
| anyone else | 32 bytes, timestamp stored | `0x48` `RETURN` | the 32-byte root |

- **Value.** No path checks it. A plain ETH transfer has empty calldata, so it reverts, unless it comes from `SYSTEM_ADDRESS`. ETH sent with a successful read stays in the contract.
- **Static calls.** Reads work. The write path fails at `0x56`.

---

## 3. Annotated disassembly

Stacks show the state after the instruction, top first. `t` is calldata word 0, `k` is the index and `now` is `TIMESTAMP`.

**`0x00–0x19` Who is calling?**

```
0x00  CALLER                 [caller]
0x01  PUSH20 0xff..fe        [SYSTEM_ADDRESS, caller]
0x16  EQ                     [is_system]
0x17  PUSH1 0x4d             [0x4d, is_system]
0x19  JUMPI                  []               to 0x4d if is_system
```

**`0x1a–0x23` Is the calldata 32 bytes?**

```
0x1a  PUSH1 0x20             [32]
0x1c  CALLDATASIZE           [size, 32]
0x1d  EQ                     [is_32]
0x1e  PUSH1 0x24             [0x24, is_32]
0x20  JUMPI                  []               to 0x24 if is_32
0x21  PUSH0                  [0]
0x22  PUSH0                  [0, 0]
0x23  REVERT                                  wrong size
```

**`0x24–0x2b` Is the timestamp zero?**

```
0x24  JUMPDEST               []
0x25  PUSH0                  [0]
0x26  CALLDATALOAD           [t]
0x27  DUP1                   [t, t]
0x28  ISZERO                 [t == 0, t]
0x29  PUSH1 0x49             [0x49, t == 0, t]
0x2b  JUMPI                  [t]              to 0x49 if t is 0
```

**`0x2c–0x3b` Is this timestamp stored?**

```
0x2c  PUSH3 0x001fff         [N, t]
0x30  DUP2                   [t, N, t]
0x31  MOD                    [k, t]           k = t mod N
0x32  SWAP1                  [t, k]
0x33  DUP2                   [k, t, k]
0x34  SLOAD                  [ts[k], t, k]
0x35  EQ                     [ts[k] == t, k]  all 256 bits
0x36  PUSH1 0x3c             [0x3c, ts[k] == t, k]
0x38  JUMPI                  [k]              to 0x3c if equal
0x39  PUSH0                  [0, k]
0x3a  PUSH0                  [0, 0, k]
0x3b  REVERT                                  not stored; k stays on the stack
```

**`0x3c–0x48` Return the root**

```
0x3c  JUMPDEST               [k]
0x3d  PUSH3 0x001fff         [N, k]
0x41  ADD                    [k + N]
0x42  SLOAD                  [root[k]]
0x43  PUSH0                  [0, root[k]]
0x44  MSTORE                 []               memory[0..32) = root[k]
0x45  PUSH1 0x20             [32]
0x47  PUSH0                  [0, 32]
0x48  RETURN                                  32 bytes
```

**`0x49–0x4c` Zero timestamp**

```
0x49  JUMPDEST               [t]
0x4a  PUSH0                  [0, t]
0x4b  PUSH0                  [0, 0, t]
0x4c  REVERT                                  t is 0, and stays on the stack
```

**`0x4d–0x60` Store the pair**

```
0x4d  JUMPDEST               []
0x4e  PUSH3 0x001fff         [N]
0x52  TIMESTAMP              [now, N]
0x53  MOD                    [k]              k = now mod N
0x54  TIMESTAMP              [now, k]
0x55  DUP2                   [k, now, k]
0x56  SSTORE                 [k]              ts[k] = now
0x57  PUSH0                  [0, k]
0x58  CALLDATALOAD           [root, k]        zero-padded if the calldata is short
0x59  SWAP1                  [k, root]
0x5a  PUSH3 0x001fff         [N, k, root]
0x5e  ADD                    [k + N, root]
0x5f  SSTORE                 []               root[k] = root
0x60  STOP                                    no data
```

---

## 4. Storage, transient storage and memory

| Slots | Holds | Slot computed at | Read at | Written at |
|---|---|---|---|---|
| `0–8190` | `ts[k]`, the timestamp stored for index `k` | `0x31` (read), `0x53` (write) | `0x34` | `0x56` |
| `8191–16381` | `root[k]`, the root stored with `ts[k]` | `0x41` (read), `0x5e` (write) | `0x42` | `0x5f` |

- **No overlap.** `k` is at most 8190, so timestamp slots end where root slots begin.
- **Order of writes.** The timestamp goes first. If gas runs out before the second `SSTORE`, the frame holds a new timestamp beside the old root until the failed call is rolled back.
- **Packing and hashing.** None. Every slot is one full word at a plain number.
- **Transient storage.** None. There is no `TLOAD` or `TSTORE`.
- **Memory.** One word at offset 0, written only by a successful read (`0x44`).

---

## 5. External calls

**None.** The code uses 23 different opcodes:

`STOP` `ADD` `MOD` `EQ` `ISZERO` `CALLER` `CALLDATALOAD` `CALLDATASIZE` `TIMESTAMP` `MSTORE` `SLOAD` `SSTORE` `JUMPI` `JUMPDEST` `PUSH0` `PUSH1` `PUSH3` `PUSH20` `DUP1` `DUP2` `SWAP1` `RETURN` `REVERT`

So there is no `CALL`, `CALLCODE`, `DELEGATECALL`, `STATICCALL`, `CREATE`, `CREATE2` or `SELFDESTRUCT`. The contract cannot be re-entered and cannot send ETH.

---

## 6. Shared helper regions

**None.** Each instruction belongs to one block of section 3. The revert stub `PUSH0 PUSH0 REVERT` appears three times (`0x21`, `0x39`, `0x4a`) and is not shared.

---

## 7. Gas

Frame gas at Fusaka prices, without the cost of the call itself. A slot is warm if the transaction already used it or named it in its access list.

| Outcome | Gas used |
|---|---:|
| Read succeeds, both slots cold | 4,320 |
| Read succeeds, timestamp slot warm | 2,320 |
| Read succeeds, both slots warm | 320 |
| Read reverts, wrong size | 46 |
| Read reverts, `t` is 0 | 72 |
| Read reverts, not stored, slot cold | 2,204 |
| Read reverts, not stored, slot warm | 204 |
| Write to two empty slots | 44,251 |
| Write over an older pair, both slots cold | 10,051 |

- **Minimum gas.** For each row, the gas used is also the least that works.
- **Protocol call.** It gets 30,000,000 gas, far above the 44,251 of the most expensive write.

---

## 8. How this map was checked

- The disassembly was redone from the hex and matches `docs/disasm/eip4788-beacon-root.disasm.txt`.
- The size and the Keccak-256 hash match `harness_manifest.json`.
- Five test calls together reach all 59 instructions.
- The gas figures are the same on EthLib's interpreter and on a small EVM written for this audit.
