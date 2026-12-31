# WETH9: problems that matter

There are two. The worst can cost people their WETH: if a contract trusts a successful `permit` call on WETH9, a stranger can spend the approvals that its users gave it.

## [WEIRD-4] Calls to `permit` and `decreaseAllowance` report success but do nothing

**Who is affected:** Anyone who has approved WETH to a contract that takes a successful `permit` as proof of a signature. A stranger can make that contract move their WETH, up to the approved amount. Owners who try to lower an approval with `decreaseAllowance` are affected too: the spender can still take the old amount.  
**When:** WETH9 has neither function. It treats every call it does not recognise as a deposit, so the call succeeds even without ETH. For example, a router function takes an `owner` and a signature, calls `permit`, and then calls `transferFrom` on that `owner`. With WETH9 a made-up signature passes, and the transfer works if `owner` approved the router earlier. In January 2022, users of the Multichain (formerly Anyswap) router lost WETH this way.  
**Where:** `source/weth9.sol:40-42`  
**What to do:** WETH9 cannot be changed, so callers must protect themselves. In a contract, take tokens only from `msg.sender`, or check that `permit` raised `nonces(owner)` by one. On WETH9 that check fails, as it should. As an owner, lower an approval only with `approve(spender, newAmount)`, then read `allowance` to confirm it.  
**How sure we are:** Reproduced. Both cases were run on the deployed bytecode under today's mainnet rules. The 2022 incident is public knowledge and was not checked in this audit.

## [INACCURACY-4] Some smart wallets cannot turn their WETH back into ETH directly

**Who is affected:** Holders whose account runs code when it receives ETH, such as ordinary accounts that use smart-wallet code through EIP-7702. `withdraw` can fail for them. They do not lose the WETH, because they can still transfer it.  
**When:** `withdraw` pays with Solidity's `transfer`, which leaves the receiving account only 2,300 gas. That is too little if, for example, the wallet code is a proxy that must first look up its implementation. `withdraw` also fails if the wallet code does not accept plain ETH at all. Either way it reverts without a reason.  
**Where:** `source/weth9.sol:50`  
**What to do:** WETH9 cannot be changed. Wallet developers should accept ETH in an empty `receive()`, placed in the proxy itself if there is one. A holder who is stuck can send the WETH to an account of their own that has no code and unwrap it there, or switch to other wallet code.  
**How sure we are:** Reproduced on the deployed bytecode under today's mainnet rules, for both examples. We do not know how many wallets in use are affected.
