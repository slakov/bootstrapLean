# Verification record

The source manuscript in this repository is `bootstrap-arxiv.tex`, SHA-256 `36adf0e759ab7a0e2ad5122463e7f33d6c70c5c24113c51f9e1c650fb9a0d4bb`. The [statement index](CORRESPONDENCE.md) refers to this file. To identify the precise proof version in a report or replication, record the output of `git rev-parse HEAD`.

## Run locally

From a fresh checkout, run these commands at the repository root. Elan selects the toolchain specified by the project.

```sh
lean --version
python3 scripts/check_imports.py
python3 scripts/check_correspondence.py
lake clean
lake build
```

The import check compares the proof sources on disk with the imports in the root module. A clean build elaborates the proofs and has Lean’s kernel check the resulting declarations. The final command in the root module collects transitive axiom dependencies from the checked environment, using the defining module to include private theorem names. It rejects new project axioms even if no result uses them. The shared dependency traversal checks the allowlist once per visited dependency. [Build entry point](../Bootstrap.lean)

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

[GitHub Actions](../.github/workflows/verify.yml) repeats the import and build checks on pushes and pull requests. The workflow uses a fresh runner, pinned actions, the project toolchain, and read-only repository permissions.
