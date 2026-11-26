# Verification record

The source manuscript in this repository is `bootstrap-arxiv.tex`, SHA-256 `36adf0e759ab7a0e2ad5122463e7f33d6c70c5c24113c51f9e1c650fb9a0d4bb`. The [statement index](CORRESPONDENCE.md) refers to this file. To identify the precise proof version in a report or replication, record the output of `git rev-parse HEAD`.

## Submission build

On 26 November 2026, a clean build on Apple Silicon completed with exit status zero and no warnings. It used Lean 4.24.0, compiler commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, on `arm64-apple-darwin23.6.0`. The checks produced these lines.

```text
All 204 proof modules are imported by Bootstrap.lean
Verified index links for 20 numbered statements and 62 Lean declarations
info: Bootstrap.lean:213:0: Audited axiom dependencies of 8414 Bootstrap theorems
Build completed successfully (207 jobs).
```

The proof directory has Git tree ID `ad1242f7623bf82dfe98c72efd8aa62de721b7d8`, reproducible with `git rev-parse HEAD:Bootstrap`. The aggregate entry point and axiom audit in `Bootstrap.lean` have SHA-256 `9f12278e2ce1ff0f975dece1f2bb6029c4db464528700d1694f2ae53e27fa67f`.

## Run locally

From a fresh checkout, run these commands at the repository root. Elan selects the toolchain specified by the project.

```sh
lean --version
python3 scripts/check_imports.py
python3 scripts/check_correspondence.py
lake clean
lake build
```

The import check compares the proof sources on disk with the imports in the root module. The correspondence check reads the manuscript’s numbered theorem environments and verifies that the index links point to each statement and to the named Lean declarations. A clean build elaborates the proofs with warnings treated as errors and has Lean’s kernel check the resulting declarations. The final command in the root module collects transitive axiom dependencies from the checked environment, using the defining module to include private theorem names. It rejects new project axioms even if no result uses them. [Build entry point](../Bootstrap.lean)

The audit accepts the three Lean foundations `propext`, `Classical.choice`, and `Quot.sound`. It counts theorem declarations, including generated helpers. Its output is a check of the compiled formal statements. The [correspondence table](CORRESPONDENCE.md) explains their mathematical relationship to the preprint.

## Checking a particular result

For example, run `lake build Bootstrap.RefinedAnalytic` to compile the refined threshold and its prerequisites. After building, the following commands in a Lean file display the theorem type and the axioms used by its proof.

```lean
import Bootstrap.RefinedAnalytic

#check Bootstrap.RefinedCritical.analytic_uniform
#print axioms Bootstrap.RefinedCritical.analytic_uniform
```

## Validation

Two separate negative checks exercised the audit during preparation. A private test theorem containing a proof placeholder failed on `sorryAx`. An unused test axiom failed the project-axiom check. Both tests used temporary modules outside the submitted proof tree.

Independent `#print axioms` queries for `RealCritical.uniform_critical`, `RefinedCritical.analytic_uniform`, `FineCrossing.analytic_height_squared`, and `EndpointMedian.diagonal_median` each reported exactly `[propext, Classical.choice, Quot.sound]`. The import checker rejected a temporary module missing from the entry point, and the index checker rejected a deliberately shifted manuscript link.

[GitHub Actions](../.github/workflows/verify.yml) repeats the import and build checks on pushes and pull requests. The workflow uses a fresh runner, pinned actions, the project toolchain, and read-only repository permissions.
