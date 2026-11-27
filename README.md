# The tower transition in majority bootstrap percolation

Lean 4 companion to the preprint by **Vyacheslav Koval and Yuval Peres**. For a torus of side $n\ge 3$, let $H(n)$ be its base-two tower height and put $\rho=\min\{H(n)/d,1\}$. Theorem 1.1 gives $p_c=(1-\rho)/(2-\rho)+o(1)$ uniformly in the side. The same limit holds for ordinary boxes when $n\ge d$. At density $1/4$, Corollary 4.2 identifies the least crossing side $f_{1/4}(d)$ to second order,

$$
H(f_{1/4}(d))=\tfrac23 d-\tfrac23\sqrt{d\log d}+O\!\left(\sqrt{d/\log d}\right).
$$

All 20 numbered results have Lean 4 formalizations. The logarithmic estimates in Section 4 are checked at their printed hypotheses, as is the fixed-generation extension following Proposition 4.3. [Preprint](bootstrap-arxiv.tex) · [Correspondence by theorem number](docs/CORRESPONDENCE.md)

## Reproduce the check

From the repository root, with Elan and Python 3 available, run

```sh
python3 scripts/check_imports.py
python3 scripts/check_correspondence.py
lake build
(cd paper && lake exe cache get && lake build)
```

The root package uses Lean 4.24.0 and its bundled libraries. The second package imports these proofs and the pinned version of mathlib to state the Section 4 tests on the standard real line. Both packages treat warnings as errors. The Python checks verify module coverage and the links between the manuscript and the public theorems. [Core manifest](lake-manifest.json) · [Paper manifest](paper/lake-manifest.json)

A successful build exits with status zero and ends with an axiom-audit count followed by `Build completed successfully`. [Local verification record](docs/VERIFICATION.md). The audit includes private helper theorems and compiler-generated theorem declarations, so its count exceeds the number of mathematical results. The allowlist contains propositional extensionality, classical choice, and quotient soundness. The audit rejects project axioms and any theorem depending on another axiom, including Lean’s placeholder axiom. [Audit implementation](Bootstrap.lean) · [Paper theorem audit](paper/Paper.lean) · [CI workflow](.github/workflows/verify.yml)

## Where to start

| Paper | Mathematical question | Lean entry point |
| --- | --- | --- |
| Theorem 1.1 | What is the uniform transition curve for the torus and box? | [RealCritical.uniform_critical](Bootstrap/RealCritical.lean) |
| Theorem 1.1, linear sides | What changes when the ordinary-box side has a fixed positive ratio to the dimension? | [RealLinear.real_linear_box_limit](Bootstrap/RealAspect.lean) |
| Corollary 1.2 | Where is the least side whose critical density is at most a prescribed real $p$? | [RealCritical.first_crossing](Bootstrap/RealCritical.lean) |
| Theorem 1.3 | How many healthy sites become infected below the transition? | [RealDensity.final_density_in_probability](Bootstrap/RealDensity.lean) |
| Proposition 3.7 | How do empty edge-lines determine filling at the endpoint? | [EndpointFilling.real_endpoint](Bootstrap/EndpointReal.lean) · [EndpointMedian.diagonal_median](Bootstrap/DiagonalMedian.lean) |
| Theorem 4.1 | What is the leading correction and its uniform error? | [RefinedCritical.analytic_uniform](Bootstrap/RefinedAnalytic.lean) |
| Corollary 4.2 | What is the second-order first-crossing height, including at $p=1/4$? | [FineCrossing.analytic_height](Bootstrap/FineCrossingAnalytic.lean) · [FineCrossing.leading_fills](Bootstrap/FineCrossing.lean) |
| Proposition 4.3, Lemma 4.4 and Proposition 4.5 | Do the printed logarithmic cutoffs imply the stated failure bounds at every allowed real density? | [Section 4 statements](paper/Paper/Manuscript.lean) |

To inspect a theorem, open its linked module and search for the declaration name. For example, `lake build Bootstrap.RefinedAnalytic` checks Theorem 4.1 and its dependencies. In a Lean editor, `import Bootstrap.RefinedAnalytic` followed by `#check Bootstrap.RefinedCritical.analytic_uniform` displays the statement with its quantifiers.

## How the formalization works

1. **Geometry and dynamics.** A site is a function `Fin d → Fin n`. The ordinary box and torus have different adjacency predicates. The infection threshold is $d$ including at the box boundary. Induction on rounds gives monotonicity in the seeds and under addition of edges. [Dynamics](Bootstrap/Dynamics.lean)
2. **Probability and the critical density.** At rational density $a/(a+b)$, an event on $k$ independent bits has integer weight divided by $(a+b)^k$. This turns finite probability estimates into exact arithmetic. The Bernoulli polynomial extends to the Cauchy completion of the rational unit interval. Bisection constructs the actual critical density, and `critical_le_iff` identifies its closed half-filling cut. [Bernoulli weights](Bootstrap/Bernoulli.lean) · [Finite probabilities at real densities](Bootstrap/ProductPolynomial.lean) · [Critical density](Bootstrap/RealCritical.lean)
3. **Lower and upper bounds.** Outward witnesses and a multiscale rectangle cover obstruct infection below the transition. Above it, face models with independent private bits account for supports supplied by neighbouring sites. Short paths control persistent healthy components, and growth through successively larger rectangles transfers local estimates to filling of the box. [Witnesses](Bootstrap/OutwardProbability.lean) · [Cover](Bootstrap/SuperquadraticCover.lean) · [Faces](Bootstrap/Faces.lean) · [Growth](Bootstrap/NaturalGrowth.lean)
4. **Refinement and inversion.** Binomial likelihood estimates retain the variance and the tail prefactor needed at the compensated threshold. The normalized lower and upper tests bracket the real critical density. The first-crossing argument bounds all smaller sides and exhibits a filling side, without requiring monotonicity in side length. [Lower test](Bootstrap/BalanceLower.lean) · [Upper test](Bootstrap/FineUpper.lean) · [Inversion](Bootstrap/FineCrossing.lean)

The [analytic conventions](docs/ANALYTIC-CONVENTIONS.md) explain how to read the natural logarithm, square root, Wallis product, and asymptotic quantifiers in the Lean statements. The [theorem index](docs/CORRESPONDENCE.md) records the hypotheses and scope of the supporting results. For a citation, record the Git commit with the paper version. [Citation metadata](CITATION.cff)
