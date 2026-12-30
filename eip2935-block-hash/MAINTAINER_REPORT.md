# EIP-2935 block hash contract: review for maintainers

There is nothing to fix: the audit found no bug in this contract. Every guarantee in the audit's specification was proved mathematically, against the deployed bytecode. The guarantees cover who can store a hash, which reads are answered, and whether the answer is the hash of the right block. The proofs use the rules of the Fusaka fork, which mainnet has since left, so please also read the last section.

## Good to know, no change needed

The contract cannot be upgraded, and each of these points follows from its design. The advice is therefore for callers, tools and documentation. Line numbers are those of `source/eip2935-block-hash.eas`, which is your code from `ethereum/sys-asm` at commit `6eedcea` with the includes merged into one file.

**A missed start-of-block call gives a wrong hash, not an error** (`source/eip2935-block-hash.eas:68-79` and `source/eip2935-block-hash.eas:87-95`). At the start of each block, the protocol calls the contract from the system address (`SYSADDR`) to store the parent block's hash. The block number is not stored with it, so the contract cannot tell when a hash is missing. Suppose the call in block 10,001 never runs. Reads for block 10,000 then succeed in blocks 10,001 to 18,191, but they return the hash of block 1,809, which used the same slot before. Nothing in the answer shows the mistake. Mainnet is safe as long as clients make the call in every block, as the protocol requires. Simulators, test setups and other chains that use this code must also make the call for every block.

**A block whose hash was never stored can read as zero** (`source/eip2935-block-hash.eas:68-79`). This happens when the contract exists before the start-of-block calls begin, as on mainnet before the Pectra fork. Until the first call, every valid read returns zero. Older blocks stay affected for a while after it. Suppose the first call comes in block 1,000 and stores the hash of block 999. A read for block 998 then returns zero up to block 9,189, and reverts after that because block 998 is too old. Mainnet is long past this period, so only queries against old state can still see it. Callers should treat a zero answer as "no hash available".

**Reading a slot directly skips the checks** (`source/eip2935-block-hash.eas:47-66`). The contract checks the block number only when it is called. Anyone who reads its storage another way, with `eth_getStorageAt` or a storage proof (a proof of a slot's value that needs no call), must do this check themselves. For example, in block 20,000, slot 5,000 holds the hash of block 13,191, not of block 5,000. When you read the slot of block `n` (slot `n % 8191`) from the state of block `B`, first check that `B - 8191 <= n <= B - 1`, and reject a zero value.

**The input is a bare 32-byte number, and every failure looks the same** (`source/eip2935-block-hash.eas:39-66` and `source/eip2935-block-hash.eas:81-85`). A normal Solidity interface call puts a 4-byte function selector before the number. That makes 36 bytes, so it always reverts. A wrong length, a block that is too new and a block that is too old all revert with no data. Callers should make a low-level call with `abi.encode(blockNumber)` as the input, then check that it succeeded and returned exactly 32 bytes. Checking the returned length matters on chains without this contract, where a call to the empty address succeeds and returns nothing.

**A small gas limit can break reads** (`source/eip2935-block-hash.eas:72`). The first read of a slot in a transaction costs 2,225 gas inside the contract, and it fails with less. Another read of the same slot in that transaction costs 225. Almost all of the 2,225 is the price of `sload`, which a future fork can change. Callers should not hard-code a tight limit: 2,300 gas, for example, leaves only 75 to spare.

**ETH sent with a read is lost** (`source/eip2935-block-hash.eas:39-79`). The code never checks for ETH and has no way to send any out. If Alice asks for a recent block and attaches 1 ETH, she gets the hash, and the 1 ETH stays in the contract forever. A plain ETH transfer with no data reverts, so nothing is lost there. Callers should not attach ETH.

**A delegate call does not return block hashes** (`source/eip2935-block-hash.eas:72`). The code does not check which account it runs in. If another contract runs it through a delegate call, `sload` reads that contract's own storage, so the answer is not a block hash. The real contract is not affected. Callers should use a normal or static call.

**The store path does not check the length of its input** (`source/eip2935-block-hash.eas:87-95`). It stores the first 32 bytes, fills missing bytes with zeros and ignores extra ones. Only the system address can reach this code, so users cannot abuse it. Clients should always pass exactly the 32 bytes of the parent hash, because a wrong length causes no error.

**The block number checks do not work in block 0** (`source/eip2935-block-hash.eas:49-66` and `source/eip2935-block-hash.eas:88-95`). There, `number - 1` wraps around to the largest 256-bit number. Reads succeed for 0 and for the 8,191 largest numbers, although no earlier block exists, and a store goes to slot 511. Your comment on lines 58-60, which rules out an overflow, is right from block 1 on. This only matters to a test network that calls the contract in its genesis block. Such a network should wait until block 1.

## What was proved

These statements hold in every block from block 1 on, under the Fusaka rules and the assumptions in the next section.

- Only the system address can change the stored hashes, whatever input, ETH or gas a caller sends.
- No user transaction can change the stored hashes or remove the contract, not even through other contracts.
- The start-of-block call always succeeds. It writes the one slot that belongs to the parent block and changes nothing else.
- A read succeeds only if its input is exactly 32 bytes and asks for one of the last 8,191 blocks. The current block, future blocks, older blocks and huge numbers are all rejected.
- A valid read always succeeds if it gets at least 2,225 gas. A rejected read returns no data.
- As long as no start-of-block call is missed, a successful read for any block whose hash was stored returns the hash of exactly that block. It never returns the hash of the block 8,191 earlier or later. This also holds for reads that other contracts make in the middle of a transaction.
- The read path never changes storage, moves ETH or emits a log.
- The code uses only slots 0 to 8190, never calls another contract and never sends ETH out.
- The contract behaves as described under "Good to know", including in block 0, and the gas figures there are exact.

## What was not checked

No planned check is still open. These limits and assumptions remain:

- **The fork that mainnet runs today.** The proofs use the rules of Fusaka. According to the fork schedule in the audit's EVM model, mainnet has been on a later fork, BPO2, since 7 January 2026. BPO ("blob parameter only") forks change only blob settings, which this contract does not use. The auditors also ran the proofs with the settings of Pectra and of BPO1 to BPO5, and they passed. Those runs were made in separate copies and are not part of the official result.
- **The next fork.** The same schedule puts Glamsterdam on 26 January 2027. It changes the price of `sstore`, and the proofs about storing a hash do not work for it yet. The start-of-block call gets 30,000,000 gas and uses at most 22,143 at today's prices, so there is plenty of room, but nothing has been proved for that fork.
- **Ethereum clients.** The proofs assume that clients make the start-of-block call once in every block, before any user transaction, with the right parent hash. They also assume that the protocol's other steps leave this contract alone.
- **The system address.** The proofs assume that nobody can act as the system address: nobody has its private key, and no code runs there.
- **The EVM model.** The proofs are about a mathematical model of the EVM, called EthLib. The audit did not compare it with a real client. The proofs also assume that nobody finds other code with the same Keccak-256 hash as this contract.
- **The copy of the bytecode.** The proofs are about a saved copy of the contract: 83 bytes with the Keccak-256 hash `0x6e49e66782037c0555897870e29fa5e552daf4719552131a0abce779daec0a5d`. Your source assembles to exactly these bytes. The audit's reviewer did not compare the copy with the code on mainnet. You can do so by comparing that hash with the code hash of `0x0000F90827F1C53a10cb7A02335B175320002935`.
- **Out of scope.** The deployment transaction, chain reorganisations, consensus faults, and callers that ignore a failed call.
