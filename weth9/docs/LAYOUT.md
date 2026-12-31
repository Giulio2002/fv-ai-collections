# Verified Bytecode Layout: `weth9`

Contract `weth9` at `0xC02aaA39b223FE8D0A0e5C4F27eAD9083C756Cc2`, fork `fusaka`. Every PC below comes from the pinned runtime, not from source. All PCs are hexadecimal.

## 1. Image

| Item | Value | How checked |
|---|---|---|
| Runtime | 3,124 bytes, Keccak-256 `0xd0a06b12…b25e23` | recomputed |
| Executable code | `0000`–`0c08`, 1,555 instructions | own disassembly equals `docs/disasm/weth9.disasm.txt` |
| Metadata | `0c09`–`0c33`, 43 bytes, `bzzr0` hash only | contains no `0x5b`, so it has no jump target |
| `JUMPDEST`s | 64, all in the executable code, each the constant target of some `PUSH2` | linear sweep |
| Feasible paths | 30 (with the documented name and symbol) | exhaustive symbolic enumeration |
| Deepest stack | 18 words | same enumeration |

No unknown opcode, no `GAS`, no `RETURNDATASIZE`, no `EXTCODESIZE`, no delegate or static calls, no creation, no `SELFDESTRUCT`.

## 2. Dispatcher and selector table

`0000` sets the free memory pointer: `mem[40] = 60`. `0005`–`000c` jumps to the fallback if `CALLDATASIZE < 4`. The selector is `(CALLDATALOAD(0) / 2^224) & 0xffffffff`, compared with `EQ` in the order below. The selector stays at the bottom of the stack until the end.

| Selector | Function | `PUSH4` | Entry | Value guard `REVERT` | Arguments decoded | Body | Return block |
|---|---|---|---|---|---|---|---|
| `06fdde03` | `name()` | `0037` | `00b9` | `00c3` | – | `04dd`–`057a` | `00cc`–`0146` |
| `095ea7b3` | `approve(address,uint256)` | `0042` | `0147` | `0151` | `0152`–`0186` | `057b`–`066c` | `0187`–`01a0` |
| `18160ddd` | `totalSupply()` | `004d` | `01a1` | `01ab` | – | `066d`–`068b` | `01b4`–`01c9` |
| `23b872dd` | `transferFrom(address,address,uint256)` | `0058` | `01ca` | `01d4` | `01d5`–`0228` | `068c`–`09d8` | `0229`–`0242` |
| `2e1a7d4d` | `withdraw(uint256)` | `0063` | `0243` | `024d` | `024e`–`0263` | `09d9`–`0b04` | `0264`–`0265` (`STOP`) |
| `313ce567` | `decimals()` | `006e` | `0266` | `0270` | – | `0b05`–`0b17` | `0279`–`0294` |
| `70a08231` | `balanceOf(address)` | `0079` | `0295` | `029f` | `02a0`–`02cb` | `0b18`–`0b2f` | `02cc`–`02e1` |
| `95d89b41` | `symbol()` | `0084` | `02e2` | `02ec` | – | `0b30`–`0bcd` | `02f5`–`036f` |
| `a9059cbb` | `transfer(address,uint256)` | `008f` | `0370` | `037a` | `037b`–`03af` | `0bce`–`0be2`, which calls `068c` | `03b0`–`03c9` |
| `d0e30db0` | `deposit()` | `009a` | `03ca` | none, payable | – | `0440`–`04dc` | `03d2`–`03d3` (`STOP`) |
| `dd62ed3e` | `allowance(address,address)` | `00a5` | `03d4` | `03de` | `03df`–`0429` | `0be3`–`0c07` | `042a`–`043f` |

- All 11 selectors are the hashes of the documented signatures. There is no hidden selector.
- Address arguments are masked with `2^160-1` at decoding. The body of `approve` and that of `transferFrom`, which `transfer` shares, mask them again; those of `balanceOf` and `allowance` do not. The calldata length is never checked after the 4-byte test.

### Fallback path

`00af` pushes the return address `00b7`, jumps to the deposit body `0440`, and stops at `00b8`. Two kinds of calls reach it:

1. calldata shorter than 4 bytes, by the jump at `000c`, with an empty stack;
2. an unknown selector, by falling through the last comparison at `00ae`, with the selector on the stack.

The fallback has no value guard.

## 3. Function bodies

`S[x]` is storage. Stacks are written top first.

| Body | Stack at entry | Steps in order |
|---|---|---|
| deposit `0440` | `[ret, sel?]` | `S[bal(caller)] += CALLVALUE` (`SLOAD 0485`, `ADD 0486`, `SSTORE 048c`) → `LOG2 04db` |
| approve `057b` | `[wad, guy, 0187, sel]` | `S[allow(caller,guy)] = wad` (`SSTORE 05fd`) → `LOG3 0663` → 1 |
| totalSupply `066d` | `[01b4, sel]` | `ADDRESS 0670`, `BALANCE 0687` |
| transferFrom `068c` | `[wad, dst, src, ret, …]` | see below |
| withdraw `09d9` | `[wad, 0264, sel]` | see below |
| decimals `0b05` | `[0279, sel]` | `SLOAD 0b0b` of slot 2, `/ 256^0`, `& 0xff` (`0b13`–`0b15`) |
| balanceOf `0b18` | `[owner, 02cc, sel]` | `SLOAD 0b2d` |
| transfer `0bce` | `[wad, dst, 03b0, sel]` | pushes `0, 0bdb, CALLER, dst, wad`, jumps to `068c` |
| allowance `0be3` | `[spender, owner, 042a, sel]` | `SLOAD 0c05` |
| name `04dd`, symbol `0b30` | `[ret, sel]` | copies a short string to memory: length at `60`, bytes at `80`, free pointer to `a0` |

### `transferFrom` body (`068c`–`09d8`)

| PCs | Step |
|---|---|
| `068c`–`06db` | `S[bal(src)] < wad` → `REVERT 06db` (`SLOAD 06cf`, `LT 06d0`) |
| `06dc`–`0712` | if `src == CALLER` (`EQ 070b`), skip to `08cf` |
| `0713`–`07b9` | if `S[allow(src,CALLER)] == 2^256-1` (`SLOAD 07b1`, `EQ 07b2`), skip to `08cf` |
| `07ba`–`0843` | `S[allow(src,CALLER)] < wad` → `REVERT 0843` (`SLOAD 0837`, `LT 0838`) |
| `0844`–`08ce` | `S[allow(src,CALLER)] -= wad` (`SLOAD 08c6`, `SSTORE 08cd`) |
| `08cf`–`091c` | `S[bal(src)] -= wad` (`SLOAD 0914`, `SSTORE 091b`) |
| `091d`–`0969` | `S[bal(dst)] += wad` (`SLOAD 0961`, `ADD 0962`, `SSTORE 0968`) |
| `096a`–`09d8` | `LOG3 09ce`, push 1, jump to `ret` |

### `withdraw` body (`09d9`–`0b04`)

| PCs | Step |
|---|---|
| `09d9`–`0a26` | `S[bal(caller)] < wad` → `REVERT 0a26` (`SLOAD 0a1a`, `LT 0a1b`) |
| `0a27`–`0a74` | `S[bal(caller)] -= wad` (`SLOAD 0a6c`, `SUB 0a6d`, `SSTORE 0a73`) |
| `0a75`–`0aa4` | `CALL` to `CALLER` with value `wad` |
| `0aa5`–`0ab3` | result 0 → `REVERT 0ab3` |
| `0ab4`–`0b04` | `LOG2 0b02`, jump to `STOP 0265` |

## 4. Storage and transient storage

| Slot | Contents | Read at | Written at |
|---|---|---|---|
| 0 | `name`, short string | `04e1 0515 053a` (`0558` dead) | never |
| 1 | `symbol`, short string | `0b34 0b68 0b8d` (`0bab` dead) | never |
| 2 | `decimals`, low byte | `0b0b` | never |
| `keccak(a ‖ 3)` | `balanceOf[a]` | `0485 06cf 0914 0961 0a1a 0a6c 0b2d` | `048c 091b 0968 0a73` |
| `keccak(s ‖ keccak(o ‖ 4))` | `allowance[o][s]` | `07b1 0837 08c6 0c05` | `05fd 08cd` |

- These are all 20 `SLOAD`s and all 6 `SSTORE`s. Keys are 32-byte words, with addresses padded to the left.
- Transient storage is not used.

## 5. External calls

There is one site, `CALL 0aa4`:

| Operand | Value |
|---|---|
| gas argument | `0x08fc * (wad == 0)` |
| gas the callee gets | `wad > 0`: exactly 2,300, the stipend. `wad = 0`: 1,466 to 2,300 if the whole call succeeds, depending on the gas left (EIP-150); at least 2,001 if the caller has no EIP-7702 delegation |
| to, value | `CALLER`, `wad` |
| input, output | empty (`offset 60`, size 0) |
| Result | tested at `0aaa`–`0aaf`; 0 reverts at `0ab3` |
| Return data | ignored; no `RETURNDATASIZE`, no `EXTCODESIZE` check |
| Storage already written | only `balanceOf[caller]` |
| Storage read or written afterwards | none |

The callee never starts, and the result is 0, if WETH9 holds less than `wad` or the call depth would exceed 1,024.

## 6. Events

| Site | Event | Topics after `topic0` | Data |
|---|---|---|---|
| `LOG2 04db` | `Deposit` (`0xe1fffcc4…`, `04a5`) | `CALLER` | `CALLVALUE` |
| `LOG3 0663` | `Approval` (`0x8c5be1e5…`, `062d`) | `CALLER`, `guy` | `wad` |
| `LOG3 09ce` | `Transfer` (`0xddf252ad…`, `0998`) | `src`, `dst` | `wad` |
| `LOG2 0b02` | `Withdrawal` (`0x7fcf532c…`, `0acc`) | `CALLER` | `wad` |

Each successful state-changing call logs exactly one event of WETH9. `Withdrawal` comes after the logs of the recipient.

## 7. Halts

| Kind | Sites |
|---|---|
| `REVERT(0,0)`, value guards | `00c3 0151 01ab 01d4 024d 0270 029f 02ec 037a 03de` |
| `REVERT(0,0)`, failed checks | `06db` balance, `0843` allowance, `0a26` balance, `0ab3` payment |
| `RETURN` | `0146 01a0 01c9 0242 0294 02e1 036f 03c9 043f` |
| `STOP` | `00b8` fallback, `0265` withdraw, `03d3` deposit; `0c08` is unreachable |

The only other ways to fail are out of gas and a write in a static context. That always fails at an `SSTORE`: every path to `CALL 0aa4` passes `SSTORE 0a73` first.

## 8. Memory

| Range | Use |
|---|---|
| `00`–`3f` | hashing scratch: key, then base slot |
| `40`–`5f` | free memory pointer, `60`; `a0` after `name`/`symbol` built the string |
| `60`–`7f` | log data and one-word results |
| `60`–`9f` | `name`/`symbol`: length, then bytes; the ABI encoding is returned from `a0`, size `60` |

All memory offsets are constants on every feasible path. The largest size is `0x100` bytes.

## 9. Shared regions

| Region | Shared by |
|---|---|
| `0440`–`04dc` | `deposit()` (`ret = 03d2`) and the fallback (`ret = 00b7`) |
| `068c`–`09d8` | `transferFrom` (`ret = 0229`) and `transfer` (`ret = 0bdb`, `src = CALLER`) |
| slot hashing, `KECCAK256` over `mem[00..40)` | inlined at 17 sites: 7 for a balance slot, 5 + 5 for the two levels of an allowance slot (2 more sites, `0554` and `0ba7`, are dead) |
| `00cc`–`0146`, `02f5`–`036f` | two copies of the same string encoder |

`decimals`, `balanceOf`, `allowance`, `name` and `symbol` leave their return PC on the stack below the result. The other functions remove it.

## 10. Loops and dead code

| PCs | Status |
|---|---|
| `00f1`–`010b`, `031a`–`0334` | copy loops, exactly one pass for a string of 1 to 32 bytes |
| `0548`–`0572`, `0b9b`–`0bc5` | long-string copies, dead unless slot 0 or 1 holds a string over 31 bytes |
| `0c08` | `STOP` before the metadata, never reached |

## 11. Paths and gas

Gas of the call, without the base cost and the calldata of the transaction. Caller and WETH9 are warm, storage slots are cold. The prices are those of Fusaka; BPO1 and BPO2 keep them, and Glamsterdam raises many (INACCURACY-10 in `docs/FINDINGS.md`).

| Entry | Feasible paths | Gas on success |
|---|---:|---|
| fallback | 2 | 6,631 (empty calldata), 6,896 (unknown selector) |
| `deposit` | 1 | 6,874; 23,974 for a first deposit |
| `withdraw` | 4 | 13,940 to an account without code |
| `transferFrom` | 6 | 18,548 with a finite allowance |
| `transfer` | 3 | 12,862; 29,962 to a zero balance |
| `approve` | 2 | 7,320; 24,420 from zero |
| `allowance`, `balanceOf` | 2 each | 2,717; 2,534 |
| `name`, `symbol` | 2 each | 3,110; 3,264 |
| `decimals`, `totalSupply` | 2 each | 2,444; 343 |

Each function other than `deposit` counts its value-guard revert as one path.

The least gas that works equals the gas used, except for `withdraw` (`withdraw(1)` needs 14,751) and for calls whose last `SSTORE` costs only 100 gas, such as a deposit of 0 or a transfer to oneself. The receipt of a transaction can show less than either, because of refunds. See WEIRD-10 in `docs/FINDINGS.md`.
