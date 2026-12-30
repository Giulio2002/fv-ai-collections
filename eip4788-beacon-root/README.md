# `eip4788-beacon-root`

18 guarantees proved in Lean 4 about the deployed bytecode, under the EVM rules of the **fusaka** fork.

Start with [`MAINTAINER_REPORT.md`](MAINTAINER_REPORT.md): what was proved, what callers should know, and what was not checked. [`ISSUES.md`](ISSUES.md) lists only the behaviour that can realistically hurt someone.

| Contract | Chain | Address | Bytes | Code hash (Keccak-256) |
|---|---|---|---|---|
| `eip4788-beacon-root` | 1 | `0x000F3df6D732807Ef1319fB7B8bB8522d0Beac02` | 97 | `0xf57acd40259872606d76197ef052f3d35588dadf919ee1f0e3cb9b62d3f4b02c` |

## Check it yourself

You need [elan](https://github.com/leanprover/elan). The first build downloads and compiles EthLib, which takes a while.

```bash
cd eip4788-beacon-root
lake build --wfail
lake env lean Eip4788BeaconRootVerify/Test/Axioms.lean   # only propext, Classical.choice, Quot.sound
```

Then compare the code hash above with the one on chain: `cast codehash <address> --rpc-url <your node>`.

## What is here

| Path | What it is |
|---|---|
| `Eip4788BeaconRootVerify/Summary.lean` | Every exported theorem. Read this first. |
| `Eip4788BeaconRootVerify/Spec/` | The guarantees, written without seeing the bytecode and locked before any proof |
| `Eip4788BeaconRootVerify/Proofs/` | The proofs |
| `source/` | The contract's source, for reading. The proofs are about the bytecode in `data/`. |
| `docs/SPEC.md`, `docs/THREAT_MODEL.md` | The plain-English input. `docs/FINDINGS.md` corrects any mistakes in it. |
| `docs/FINDINGS.md`, `docs/SPEC_DEVIATIONS.md` | Surprising behaviour, and everything the theorems assume |
| `reviews/` | The final AI audit and spec review |

## Requirements left out of the proof

Nothing was excluded.
