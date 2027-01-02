# `aave-v3-ethereum`

97 guarantees proved in Lean 4 about the deployed bytecode, under the EVM rules of the **fusaka** fork.

**The spec was changed after it was first locked**, when the bytecode had already been analysed. `docs/SPEC_AMENDMENTS.md` lists every change and why it was made.

Start with [`MAINTAINER_REPORT.md`](MAINTAINER_REPORT.md): what was proved, what callers should know, and what was not checked. [`ISSUES.md`](ISSUES.md) lists only the behaviour that can realistically hurt someone.

| Contract | Chain | Address | Bytes | Code hash (Keccak-256) |
|---|---|---|---|---|
| `aave_pool_eth` | 1 | `0x87870Bca3F3fD6335C3F4ce8392D69350B4fA4E2` | 2400 | `0x96107dc4006b4c7fecd1827cfb275ffeef31e6194cd50466f85f8eb24ccf2679` |
| `aave_pool_eth_impl` | 1 | `0x4295fe69b3e978eb511e4558b4407ad871612fcb` | 21814 | `0xe334f592d8ff872871487568216f48dfbe98822bbf8c9c2ec55242db3a07028e` |

## Check it yourself

You need [elan](https://github.com/leanprover/elan). The first build downloads and compiles EthLib, which takes a while.

```bash
cd aave-v3-ethereum
lake build --wfail
lake env lean AaveV3EthereumVerify/Test/Axioms.lean   # only propext, Classical.choice, Quot.sound
```

Then compare the code hash above with the one on chain: `cast codehash <address> --rpc-url <your node>`.

## What is here

| Path | What it is |
|---|---|
| `AaveV3EthereumVerify/Summary.lean` | Every exported theorem. Read this first. |
| `AaveV3EthereumVerify/Spec/` | The guarantees, written without seeing the bytecode and locked before any proof |
| `AaveV3EthereumVerify/Proofs/` | The proofs |
| `source/` | The contract's source, for reading. The proofs are about the bytecode in `data/`. |
| `docs/SPEC.md`, `docs/THREAT_MODEL.md` | The plain-English input. `docs/FINDINGS.md` corrects any mistakes in it. |
| `docs/FINDINGS.md`, `docs/SPEC_DEVIATIONS.md` | Surprising behaviour, and everything the theorems assume |
| `reviews/` | The final AI audit and spec review |

## Requirements left out of the proof

Nothing was excluded.
