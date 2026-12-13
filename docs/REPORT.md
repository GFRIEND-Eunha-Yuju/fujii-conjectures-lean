# Reproducing the formalization

## Scope

[The root module](../Fujii.lean) is the default Lake target. Its project import closure contains 24,507 modules. [Replay.lean](../scripts/Replay.lean) is a separate consumer of the public import. See [PAPER-COVERAGE.md](PAPER-COVERAGE.md) for the paper statements and [CREDITS.md](CREDITS.md) for upstream sources.

## Toolchain and inputs

The pinned Lean version is `4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). Keep [lake-manifest.json](../lake-manifest.json) unchanged. The two input stores under `python/out` contain 52 Euler–Maclaurin rows and 3,504,799 Riemann–Siegel rows, with a manifest for each. The SHA-256 digest of [data.sha256](../scripts/data.sha256) is `0c8f0d6346e83fc701728a1c582256732dff704f0576f4609252b3f8c874588b`.

Run the following commands from a fresh checkout with the pinned `elan` toolchain, Git and Python 3 available.

```sh
lean --version
lake --version
python3 scripts/verify.py --data-only
lake exe cache get
LEAN_NUM_THREADS=4 lake build
python3 scripts/verify.py
```

The cache command downloads available dependency artifacts. The build checks the project sources, including the zero certificates, and generates the artifacts used by the last command. Avoid updating the dependency lock during verification. Build products and machine-local paths are excluded from version control.

## Resource planning

The zero certificates use 17,524 Riemann–Siegel batch modules and one Euler–Maclaurin batch module. In the Linux build, the private proof objects of the Riemann–Siegel batches alone occupied about 1.30 TiB (1,434,790,996,200 bytes). Allow additional space for dependencies, intermediate files and the remaining project modules. The combined import reads a large number of objects and can exceed 65,530 memory mappings. Check the available disk, memory, open-file limit and mapping limit before starting. On Linux, `ulimit -n` and `cat /proc/sys/vm/max_map_count` display the last two limits.

The Lake configuration runs each Lean subprocess with `-j1`. `LEAN_NUM_THREADS` controls concurrency across jobs. The sample value is a starting point. More concurrent processes can exhaust memory or slow down disk reads. For a smaller check, select individual modules such as the historical equivalence or the saddle estimate.

```sh
LEAN_NUM_THREADS=4 lake build +Fujii.WeightedHistory.Historical:olean
LEAN_NUM_THREADS=4 lake build +Fujii.FractionalSmallScaleAsymptotic:olean
```

These commands exercise selected dependencies. The full verification uses the default target and the public replay.

## What the verifier checks

1. `--data-only` checks the 18 listed input files against their SHA-256 digests and rejects missing, duplicate or unexpected inputs. The mathematical checking of the supplied intervals happens in Lean.
2. `lake build` elaborates the root and its dependencies. The bounded-height ordinary zeta statement is supplied by [Zeta.Main](../Zeta/Main.lean). It is distinct from `Fujii.RH4`.
3. [verify.py](../scripts/verify.py) repeats the input checks and runs `lake env lean -j1 scripts/Replay.lean`. It requires Lean to exit successfully, checks that the probe contains 43 axiom commands and matches every reported name exactly once. Each report must contain precisely `propext`, `Classical.choice` and `Quot.sound`.

The replay checks the selected declarations and their transitive axiom dependencies. It does not independently reimplement the Lean kernel or decide whether a theorem's mathematical hypotheses hold. Compare theorem types and definitions against the paper using the index. Some upstream tooling contains metaprogramming support for incomplete blueprints. Its presence is distinct from invoking such a tactic in a proof. Any dependency on `sorryAx` would fail the public axiom check.
