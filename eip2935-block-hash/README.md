# `eip2935-block-hash`

17 guarantees proved in Lean 4 about the deployed bytecode, under the EVM rules of the **fusaka** fork.

Start with [`MAINTAINER_REPORT.md`](MAINTAINER_REPORT.md): what was proved, what callers should know, and what was not checked. [`ISSUES.md`](ISSUES.md) lists only the behaviour that can realistically hurt someone.

| Contract | Chain | Address | Bytes | Code hash (Keccak-256) |
|---|---|---|---|---|
| `eip2935-block-hash` | 1 | `0x0000F90827F1C53a10cb7A02335B175320002935` | 83 | `0x6e49e66782037c0555897870e29fa5e552daf4719552131a0abce779daec0a5d` |

## Check it yourself

You need [elan](https://github.com/leanprover/elan). The first build downloads and compiles EthLib, which takes a while.

```bash
cd eip2935-block-hash
lake build --wfail
lake env lean Eip2935BlockHashVerify/Test/Axioms.lean   # only propext, Classical.choice, Quot.sound
```

Then compare the code hash above with the one on chain: `cast codehash <address> --rpc-url <your node>`.

## What is here

| Path | What it is |
|---|---|
| `Eip2935BlockHashVerify/Summary.lean` | Every exported theorem. Read this first. |
| `Eip2935BlockHashVerify/Spec/` | The guarantees, written without seeing the bytecode and locked before any proof |
| `Eip2935BlockHashVerify/Proofs/` | The proofs |
| `source/` | The contract's source, for reading. The proofs are about the bytecode in `data/`. |
| `docs/SPEC.md`, `docs/THREAT_MODEL.md` | The plain-English input. `docs/FINDINGS.md` corrects any mistakes in it. |
| `docs/FINDINGS.md`, `docs/SPEC_DEVIATIONS.md` | Surprising behaviour, and everything the theorems assume |
| `reviews/` | The final AI audit and spec review |

## Requirements left out of the proof

Nothing was excluded.
