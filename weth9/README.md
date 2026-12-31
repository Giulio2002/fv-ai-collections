# `weth9`

39 guarantees proved in Lean 4 about the deployed bytecode, under the EVM rules of the **fusaka** fork.

**The spec was changed after it was first locked**, when the bytecode had already been analysed. `docs/SPEC_AMENDMENTS.md` lists every change and why it was made.

Start with [`MAINTAINER_REPORT.md`](MAINTAINER_REPORT.md): what was proved, what callers should know, and what was not checked. [`ISSUES.md`](ISSUES.md) lists only the behaviour that can realistically hurt someone.

| Contract | Chain | Address | Bytes | Code hash (Keccak-256) |
|---|---|---|---|---|
| `weth9` | 1 | `0xC02aaA39b223FE8D0A0e5C4F27eAD9083C756Cc2` | 3124 | `0xd0a06b12ac47863b5c7be4185c2deaad1c61557033f56c7d4ea74429cbb25e23` |

## Check it yourself

You need [elan](https://github.com/leanprover/elan). The first build downloads and compiles EthLib, which takes a while.

```bash
cd weth9
lake build --wfail
lake env lean Weth9Verify/Test/Axioms.lean   # only propext, Classical.choice, Quot.sound
```

Then compare the code hash above with the one on chain: `cast codehash <address> --rpc-url <your node>`.

## What is here

| Path | What it is |
|---|---|
| `Weth9Verify/Summary.lean` | Every exported theorem. Read this first. |
| `Weth9Verify/Spec/` | The guarantees, written without seeing the bytecode and locked before any proof |
| `Weth9Verify/Proofs/` | The proofs |
| `source/` | The contract's source, for reading. The proofs are about the bytecode in `data/`. |
| `docs/SPEC.md`, `docs/THREAT_MODEL.md` | The plain-English input. `docs/FINDINGS.md` corrects any mistakes in it. |
| `docs/FINDINGS.md`, `docs/SPEC_DEVIATIONS.md` | Surprising behaviour, and everything the theorems assume |
| `reviews/` | The final AI audit and spec review |

## Requirements left out of the proof

Nothing was excluded.
