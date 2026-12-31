# WETH9: review for maintainers

There is nothing to fix: the audit found no bug in WETH9, and the deployed contract could not be changed anyway. Every guarantee in the audit's specification was proved against the deployed bytecode; the most important one is that, from a fresh deployment on, the contract always holds enough ETH to cover every WETH balance. The proofs use the Ethereum rules of early December 2025, not today's, and nobody has checked on chain that the live contract's ETH covers its balances; the last section explains these and other limits. The notes below are for integrators and for your documentation, and the first two are the most likely to hurt a user.

## Good to know, no change needed

Everything here was reproduced by running the deployed bytecode in an EVM, under the rules that mainnet uses today (31 December 2026). The remarks about the next upgrade come from test runs under its rules, which may still change.

**Calls to functions that WETH9 does not have report success** (`source/weth9.sol:40-42`). The fallback function treats every unknown call as a deposit. So `decreaseAllowance`, `burn` or `permit` succeed but do nothing, except wrap any ETH sent along. If Alice has approved a spender for 500 and calls `decreaseAllowance(spender, 500)`, the transaction succeeds and the allowance is still 500. Users should revoke with `approve(spender, 0)` and then read `allowance` back. If you ever write a new version, `require(msg.data.length == 0);` as the first line of the fallback function would make such calls fail (we have not compiled this). It would also reject ETH payments that carry extra data.

**A successful `permit` call proves nothing** (`source/weth9.sol:40-42`). WETH9 has no `permit`, so the call succeeds with any signature, even a made-up one. If a contract takes that success as proof that the owner agreed, others may be able to spend the approvals that users gave to that contract. Contracts should check that `nonces(owner)` went up by one after `permit`. For WETH9 this check fails, as it should.

**Read-only calls to missing functions use up all their gas** (`source/weth9.sol:40-46`). Some contracts probe a token for optional functions such as `nonces(address)` or `DOMAIN_SEPARATOR()`. Newer Solidity versions send these as read-only calls, but the fallback function always writes to storage. So the call fails and takes all the gas it was given. Without a limit, that is almost all the gas the caller has left, even inside `try/catch`. Callers should put a gas limit on such probes.

**WETH sent to the zero address or to WETH9 itself is stuck forever** (`source/weth9.sol:64-85`). `transfer` and `transferFrom` do not check `dst`. If Alice transfers 100 WETH to the address of WETH9, the contract is credited with 100 WETH that nobody can ever move. Wallets and front ends should block both addresses.

**Changing an allowance can let the spender use both the old and the new amount** (`source/weth9.sol:58-62`). This is the well-known ERC-20 approval race. If Alice changes an allowance from 100 to 50, the spender can spend 100 just before the change and 50 after it. Owners should set the allowance to 0 first, check what was spent, and then set the new amount.

**Some accounts cannot unwrap directly** (`source/weth9.sol:50`). `msg.sender.transfer(wad)` gives the receiver only 2,300 gas. If the receiver's code needs more than that to accept ETH, `withdraw` reverts. This affects some contract wallets, and some ordinary accounts that have delegated to contract code (EIP-7702). Nothing is lost: the holder can still move the WETH with `transfer(dst, wad)` to an account that accepts plain ETH payments, and unwrap it there.

**Solidity's built-in `transfer` and `send` cannot wrap ETH** (`source/weth9.sol:40-46`). Both pass only 2,300 gas when they send ETH. A deposit always needs more, because it writes to storage. The payment fails and the sender keeps the ETH. Contracts should call `deposit()` and send the ETH with that call.

**`totalSupply()` is not the sum of all WETH balances** (`source/weth9.sol:54-56`). It returns the ETH that the contract holds. ETH can also arrive without a deposit, for example when another contract destroys itself and names WETH9 as the receiver of its ETH. Then `totalSupply()` goes up, no balance does, and that ETH can never leave. Callers should not use `totalSupply()` as the exact amount of WETH.

**Anyone can cause events with an amount of zero** (`source/weth9.sol:43-52`, `source/weth9.sol:68-85`). `transferFrom(alice, x, 0)` needs no approval and logs a `Transfer` from Alice. Nothing moves, and the ERC-20 standard requires that zero transfers work. But spammers use such events to put look-alike addresses into a user's history. `Deposit` and `Withdrawal` events can have an amount of zero too, for example after `withdraw(0)`. Wallets and explorers should hide zero transfers that the `src` account did not send itself. Programs that react to an event should check its amount.

**`Transfer` and `Approval` events do not tell the whole story** (`source/weth9.sol:43-52`, `source/weth9.sol:74-77`). Wrapping and unwrapping log only `Deposit` and `Withdrawal`. Spending an allowance logs no `Approval`. Indexers should follow all four events and read allowances from the contract. They should also accept events only from the address of WETH9. This will matter more after the next Ethereum upgrade, Glamsterdam, which is due on 26 January 2027: every ETH payment will then also log a `Transfer`, but from a system address and not from WETH9.

**Call data that is too short is accepted** (`source/weth9.sol:8`). No line of your code causes this. It comes from the compiler version: code built with Solidity 0.4.19 reads missing bytes as zero. If a program builds the call by hand and drops the last `00` byte of an address, a `transfer` of 3 wei moves 768 wei instead. The balance check still applies. Programs that build call data themselves should reject addresses that are not 20 bytes long.

**The gas shown in a receipt is not a safe gas limit** (`source/weth9.sol:59`). Ethereum pays back some gas when storage is cleared, but only at the end of the transaction, and the receipt shows the amount after that refund. In our test, revoking an approval with `approve(spender, 0)` showed 24,080 gas in the receipt, but failed with a limit below 28,880. Callers should ask for a fresh gas estimate each time. Fixed limits may also break with Glamsterdam: in a test, a `transfer` to an account without WETH needed about 140,000 gas instead of about 51,000.

**Failed calls give no reason** (`source/weth9.sol:48`, `source/weth9.sol:50`, `source/weth9.sol:72`, `source/weth9.sol:75`). A caller cannot tell a low balance from a low allowance or a failed payment. If the reason matters, the caller should read the balance and the allowance first.

## What was proved

These statements are proved mathematically, against the deployed bytecode. They hold for any caller, any input and any other contracts involved, within the limits of the next section.

- Starting from a fresh deployment, WETH9 always holds at least as much ETH as all WETH balances together, even in the middle of a withdrawal.
- New WETH appears only when the same amount of ETH comes in, and ETH leaves only when the same amount of WETH is destroyed.
- Nobody can withdraw more than their own WETH balance.
- A withdrawal pays out in full or changes nothing: if the ETH payment fails, the balance stays as it was.
- A receiver that calls back into WETH9 during a withdrawal cannot withdraw the same balance twice. This does not depend on the 2,300 gas limit.
- A balance goes down only when its owner calls `withdraw`, `transfer` or `transferFrom`, or when a spender with enough allowance calls `transferFrom`.
- An allowance changes only when the owner calls `approve` or when the spender uses it. Spending lowers it by exactly the amount moved, except that an allowance of `uint(-1)` counts as unlimited and is not lowered.
- `transfer` and `transferFrom` move exactly the requested amount or revert, and sending WETH to yourself leaves your balance unchanged.
- `deposit()`, plain ETH payments and calls to unknown functions credit the caller with exactly the ETH sent. Every other function of WETH9 rejects ETH.
- The additions to a balance (`source/weth9.sol:44` and `source/weth9.sol:80`) can never overflow, although Solidity 0.4.19 does not check them.
- A holder whose account accepts a plain ETH payment with 2,300 gas can always unwrap its full balance, given enough gas for the transaction. Nobody else can block this; only a spender that the holder approved can use up the balance first.
- A failed call changes no balance and no allowance, and logs no event.
- The read functions return the stored values, `totalSupply()` returns the contract's ETH balance, and none of them changes anything.

## What was not checked

- **Today's Ethereum rules.** The proofs use the rules of the Fusaka upgrade, which mainnet left on 9 December 2025. The two small upgrades since then changed only the limits for blobs, a kind of extra data that WETH9 does not use. A trial run of all proofs under today's rules passed, but it is not part of the delivered proofs.
- **The next upgrade.** Glamsterdam is due on 26 January 2027, and the proofs do not cover it. Some of the formal statements will not hold as written, because ETH payments will log an extra event and storage will cost more gas. In 13 test calls under its rules, WETH9 itself worked as before.
- **The past and the current balances of the live contract.** WETH9 is older than the rules that the proofs cover, and nobody has checked on chain that its ETH covers all WETH balances today. To close this gap, add up all WETH balances at one recent block and compare the sum with the ETH that the contract holds at that block. If the ETH covers the sum, the proofs apply from that block on, within the other limits listed here. The stored name, symbol and decimals were read on mainnet, and they are as expected.
- **The deployment.** The code that ran when the contract was created was out of scope.
- **Exact totals when ETH is forced in.** Some transactions try to send ETH to WETH9 without a deposit (see `totalSupply()` above), or pay the block's fees to it. For these, the proofs show that the ETH still covers all balances, but not that both totals change by exactly the same amount. What each single call to WETH9 does is proved exactly in every case.
- **Hash collisions.** Solidity uses a hash to decide where in storage a mapping entry goes. Most of the statements above assume that the entries of all accounts involved land in different places, that no other account's balance lands in one of those places, and that nobody finds other code with the same hash as WETH9's code. No such case is known, and finding one is far out of reach for today's computers.
- **The model of Ethereum.** The proofs rely on a formal model of the EVM. A second EVM, written independently, gave the same results in the cases that were compared. The proofs also assume that all ETH in existence is less than 2^256 wei, and that Ethereum itself never changes WETH9's code or storage, or takes ETH from it, between transactions.
- **Other contracts.** Wallets, routers and other contracts that use WETH9 were not reviewed. Nor was the question of which accounts can still receive ETH with 2,300 gas if gas prices change.
