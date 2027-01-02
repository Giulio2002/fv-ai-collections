# Aave v3 Pool on Ethereum: review for maintainers

There is nothing to fix. The audit found no bug in the proxy or in the Pool's own code, and it proved all 97 statements of its specification against the deployed bytecode. It covers the proxy and the Pool contract, but not the five logic libraries, where the lending rules are. The notes below describe behaviour that is safe for the Pool but can surprise integrators or upgrade scripts.

## Good to know, no change needed

Unless a note says otherwise, we ran this behaviour on an EVM.

**Other contracts can read the Pool in the middle of a call.** No view checks the reentrancy guard, and there is no public way to ask whether it is set (`source/aave_pool_eth_impl.sol:500-502`). The Pool itself is safe, because every function that changes positions, reserves or settings checks the guard. But a contract that is called in the middle can read numbers that exist only at that moment. For example, Bob flash-borrows 1,000 WETH from a reserve whose virtual balance is 10,000 WETH. Inside his `executeOperation`, `getVirtualUnderlyingBalance(WETH)` returns 9,000, because the loan is subtracted first (`source/aave_pool_eth_impl.sol:7327-7340`). After he repays, it is 10,000 plus the premium. A reserve token that calls its sender during a transfer, as ERC-777 tokens do, would cause the same during `supply`. Both examples come from the library source; only that views answer mid-call was run on an EVM. Integrators should not use Pool views for prices or limits inside a flash-loan callback or a token hook.

**Views answer zero for an asset that is not listed.** No getter checks the listing. For an unknown token, `getReserveNormalizedIncome` and `getReserveNormalizedVariableDebt` return 0 (`source/aave_pool_eth_impl.sol:8837-8848`). `getReserveData` still returns a non-zero interest rate strategy for such a token (`source/aave_pool_eth_impl.sol:8773`), so that field says nothing about the listing. A protocol that uses the index as a price gets 0. Callers should first check that `getReserveAToken(asset)` is not zero; it is set only when a reserve is added (`source/aave_pool_eth_impl.sol:5146-5150`). Supplying, withdrawing, borrowing, repaying, liquidating, flash-borrowing and changing collateral all refuse an unlisted asset, but the first five do so without an error message. These refusals we only read in the library source.

**Anyone can start a flash loan of nothing.** `flashLoan` accepts empty lists. The library then still calls the receiver's `executeOperation`, with `params` chosen by whoever started the loan (`source/aave_pool_eth_impl.sol:7239-7248`). Flash-loan receivers must therefore check that `msg.sender` is the Pool and that `initiator` is an address they trust. The library's part of this we only read in the source.

**The same call can be written in more than one way.** Solidity's generated decoder for `multicall` (`source/aave_pool_eth_impl.sol:248-258`) accepts an element that lies before the array. `flashLoan` ignores extra bits above each address in `assets` (`source/aave_pool_eth_impl.sol:8697-8731`), and extra bytes after the arguments are ignored everywhere. This gives nobody more power. But tools that filter or display Pool calls, also inside `multicall`, should decode them exactly as the EVM does or reject them. They should not recognise a call by the hash of its calldata.

**A failed upgrade does not say why.** `upgradeToAndCall` drops the error message of the call into the new implementation (`source/aave_pool_eth.sol:309-317`). For example, if a new Pool still has `POOL_REVISION = 12`, its `initialize` fails with "Contract instance has already been initialized", but the upgrade transaction fails without a message. With empty data it always fails, because the Pool has no fallback function; use `upgradeTo` in that case. The proxy's own code cannot be changed, so run each upgrade on a fork and read the error in the trace. Calling `initialize` directly on the new contract is no substitute, because its constructor already locks it (`source/aave_pool_eth_impl.sol:526-529`). A future version of the proxy could pass the error on.

**The proxy accepts any address that has code.** `_setImplementation` checks nothing else (`source/aave_pool_eth.sol:198-210`). Since EIP-7702, an ordinary private-key account can have code too, and whoever holds the key can change that code at any time. The proxy also accepts the Pool's own address; then every user call fails until the next upgrade. Only the PoolAddressesProvider can make this mistake. Before each upgrade, check that the new address holds exactly the code you built.

## What was proved

These hold for every caller, any input and any amount of gas, given the assumptions in the next section. The proofs are about the deployed bytecode. According to the headers of the files in `source/`, recompiling them gives that same bytecode, apart from metadata, immutable values and library addresses.

- Only the PoolAddressesProvider can upgrade the proxy, and only to an address that has code.
- The proxy's `initialize(address,bytes)` cannot be run again. Neither can the Pool's `initialize(provider)`, on the Pool or on the implementation contract itself.
- Every call to a Pool function, from anyone but the PoolAddressesProvider, reaches the Pool's code unchanged, and its answer or error comes back unchanged.
- Only the PoolConfigurator can add a reserve, change reserve settings, eMode categories or the flash-loan premium, sync indexes and rates, or set a liquidation grace period. Only the Umbrella contract can cover a deficit, and only a pool admin can rescue tokens. The caller is checked before any storage changes and before any library runs.
- Every library call gets the right caller, user, asset, amount, oracle, eMode category and storage.
- `withdraw` and `repayWithATokens` always use the caller's own position. The functions that set a user's collateral flags or eMode work only for the caller, or for a user who has approved the caller as position manager.
- Only the user can approve a position manager, and only the user or the manager can end the approval. The role opens only the two `OnBehalfOf` functions.
- Only the asset's own aToken can call `finalizeTransfer`.
- The Pool's own code changes only reserve settings, eMode categories, the flash-loan premium, the number of reserves, position-manager approvals, the initialization data and the reentrancy guard. Indexes, rates, virtual balances and user positions change only inside the libraries.
- While one of the 27 `nonReentrant` functions runs, every call to any of them, or to `flashLoan`, `flashLoanSimple` or `rescueTokens`, fails, however deeply the calls are nested.
- The Pool's own code calls no token, except for `permit`, always with the caller as owner and the Pool as spender. If the token's `permit` reverts, the rest of the call goes on unchanged.
- `multicall` runs each call as the original sender, and undoes all of them if one fails.
- All view functions return what the source describes, including the interest formulas. For `getUserAccountData`, the numbers come from a library that was not checked.
- Calls that send ETH to a Pool function, name an unknown function or carry too little data fail and change nothing.
- With 15 million gas, calls of ordinary size (such as up to 64 KiB of calldata, or batches of up to 256 calls) succeed or revert, and do not run out of gas in the Pool's own code. This assumes that the contracts they call use at most about 4 million gas.

## What was not checked

- **The five logic libraries.** Health factors, interest accrual, liquidation limits, caps, rounding and the repayment of flash loans are there. The proofs stop at the call into a library.
- **Whether the libraries leave four things alone:** the reentrancy guard, the proxy's implementation slot, the initialization data and the position-manager approvals. This was assumed, and the guarantees about reentrancy, upgrades, initialization and position managers rely on it for a whole transaction. The library source in `source/` writes none of them, but this audit did not check the deployed library contracts.
- **The contracts around the Pool.** The PoolAddressesProvider, ACL manager, PoolConfigurator, price oracle, interest rate strategy, aTokens, debt tokens and Umbrella are trusted. For example, only the debt token checks that someone may `borrow` on behalf of another user.
- **The live state of the chain.** It was read once, on 1 January 2027: both codes, the implementation address, revision 12, the eMode labels and the last update times of the reserves were as expected. A few stored bytes were not read, such as the position-manager flags. In tests it made no difference what they held.
- **Two small points were only tested.** One is that `multicall` and `flashLoan` also finish when a library uses more than about 4 million gas. The other is that storing a shorter eMode label clears the rest of the old one.
- **Prices, risk settings and governance decisions.**
