# Verification guide

## Inspect the mathematical statements

Read [the audit](../lean/verify/Audit.lean) and [its recorded output](../lean/Audit.log). Check the order of the quantifiers, definitions used in the signatures, and the boundary cases against the paper. Every theorem in this table has an empty list of universe parameters. Each count is the number of distinct constants used directly in the type. Their source modules lie in Init, Lean, Std or Mathlib.

| Theorem | Standard constants |
|---|---:|
| `Chan.solution` | 77 |
| `Chan.constant_positive` | 44 |
| `Chan.native_variance_integrable` | 65 |
| `Chan.sinc_integrand_integrable` | 44 |

The local audit covered 43 modules, 772 declarations and 647 theorems. The export includes 44,506 theorem entries across the full proof closure. Its axioms are `Classical.choice, Quot.sound, propext`.

## Independently replay the proof

1. Obtain Python 3.10+ and official Lean 4.36.0, revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
2. Download `ChanVariance-4.36.0-kernel.zip` from the [tagged release](https://github.com/xiao-qiu-qiu/chan-squarefull-variance-lean/releases/tag/v1.0.0). Its SHA-256 is `d5f662b266c8357213e909c8b6e3bbec22fd4b13699033f3e0e747dfe0674054`.
3. Extract it and run the command below from the extracted root. Use a short extraction path on Windows for long module names.

```sh
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

The standalone script verifies the stream checksum, export version, axioms and named theorem entries. It starts the default Lean kernel checker in an empty working directory with LEAN_PATH unset. For an inventory check alone use `--inspect-only`.

- `ChanVariance.jsonl` has 397,329,527 bytes. Its SHA-256 is `d80e94042b79749f89f45a5ca8391ed34b7fbcd14f398dace6f0c40ee4a21414`.
- The last messages include `Lean default kernel accepts the solution` and `leanchecker exit 0`.
- Recorded checks are available for the [initial export](../lean/replay.log) and the [extracted copy](../lean/extracted-replay.log).

## Rebuild from the Lean sources

Follow [the build instructions](../lean/README.md) using Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, the [package revisions](../lean/dependencies.json) and the [source manifest](../lean/sources.json). A fresh build verifies the statements against the source files. A replay checks the supplied export.
