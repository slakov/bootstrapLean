# Verification record

The source manuscript in this repository is `bootstrap-arxiv.tex`, SHA-256 `08c27c2ffd7923d6a7e6a5f649126e2b4bf04374a6dc140c6198f5c871cea63f`. The [statement index](CORRESPONDENCE.md) refers to this file. To identify the precise proof version in a report or replication, record the output of `git rev-parse HEAD`.

## Section 4 verification, 27 November 2026

Both builds passed on Apple Silicon with Lean 4.24.0 and warnings treated as errors. The probability proofs and the additional real-variable theorems have separate entry points and axiom audits. The public declarations accept the real density, natural logarithm, variance and ceiling used by the paper. The fixed-density local conclusions and the unnumbered fixed-generation extension are also checked. [Numbered estimates](../paper/Paper/Manuscript.lean) · [Fixed-generation estimate](../paper/Paper/Generations.lean)

```text
All 204 proof modules are imported by Bootstrap.lean
All 9 proof modules are imported by Paper.lean
Verified index links for 20 numbered statements and 59 Lean declarations
Audited axiom dependencies of 8419 Bootstrap theorems
Audited axiom dependencies of 131 paper-facing theorems
```

Independent `#print axioms` queries for `proposition_4_3`, `proposition_4_3_fixed`, `lemma_4_4`, `proposition_4_5` and `fixed_generation_exponent` each returned `[propext, Classical.choice, Quot.sound]`. The two theorem counts refer to disjoint sets of project declarations. They include generated and private helpers. [Core audit](../Bootstrap.lean) · [Second audit](../paper/Paper.lean)

The original submission build and its manuscript checksum are preserved in the [26 November verification record](https://github.com/slakov/bootstrapLean/blob/71d7d71/docs/VERIFICATION.md).

## Run locally

From a fresh checkout, run these commands at the repository root. Elan selects the toolchain specified by the project.

```sh
lean --version
python3 scripts/check_imports.py
python3 scripts/check_correspondence.py
lake clean
lake build
(cd paper && lake clean paper && lake exe cache get && lake build)
```

The import check compares the proof sources in each package with its audited entry point. The correspondence check reads the manuscript’s numbered theorem environments and verifies that the index links point to each statement and to the named Lean declarations. A clean build elaborates the proofs with warnings treated as errors and has Lean’s kernel check the resulting declarations. Each audit collects transitive axiom dependencies from the checked environment, using the defining module to include private theorem names. It rejects new project axioms even if no result uses them. [Build entry point](../Bootstrap.lean)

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
