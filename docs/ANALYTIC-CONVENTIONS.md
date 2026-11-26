# Reading the analytic statements

## Seed densities and probabilities

`ProductPolynomial.UnitReal` is the quotient of rational Cauchy sequences in `[0,1]` by equality in the limit. `Close e x y` means `|x−y| ≤ e`. For finite Bernoulli experiments, `eval p k E` conditions on each of the `k` independent seed bits. At density `p = a/(a+b)`, `eval_eq_weight` proves that multiplying this probability by `(a+b)^k` gives the integer event weight. For arbitrary real densities, `eventName_same` proves that the probability is independent of the representative sequence. [ProductPolynomial.lean](../Bootstrap/ProductPolynomial.lean)

`RealCritical.critical` is the common limit of the dyadic intervals obtained by bisecting the half-filling cut. The filling probability at this density equals one half by `critical_half`. The equivalence `critical_le_iff` says that a density lies at or above the critical density exactly when its filling probability is at least one half. `Within x r e` is a closed radius-`e` bound on a real value. `IsFirstSide P f` takes the least side `n ≥ 3` satisfying `P`. [RealCritical.lean](../Bootstrap/RealCritical.lean) · [Tower.lean](../Bootstrap/Tower.lean)

## The logarithm and the square root

Write `H_m` for the harmonic sum. For positive integers `M,d`, `LogLikelihood.meshLog M d = H_(Md) − H_M` is the right-endpoint sum of `1/x` on `[1,d]` at spacing `1/M`. Its left-endpoint companion differs by at most `1/M`. The common-refinement and Cauchy estimates identify the natural logarithm by its integral. For `x ≥ 0`, `sqrtAt x k` is a lower square-root approximation with absolute error below `1/k`, as certified by squaring the two endpoints. [LogScale.lean](../Bootstrap/LogScale.lean) · [LogLikelihood.lean](../Bootstrap/LogLikelihood.lean) · [RefinedAnalytic.lean](../Bootstrap/RefinedAnalytic.lean)

The integer scales in the probabilistic proofs are `L d = floor(H_d)` and `unit d = floor(sqrt(d / L d))`. Theorem 4.1 is `RefinedCritical.analytic_uniform`. It bounds the critical density around the printed center simultaneously for every positive logarithm and square-root mesh. Its error constant is uniform over the allowed side lengths and box slopes. The dimension cutoff may depend on the box slope. `radius_bound` gives the squared error-radius estimate `radius² · d · log d ≤ 2C²` at each mesh. [FineScale.lean](../Bootstrap/FineScale.lean) · [RefinedAnalytic.lean](../Bootstrap/RefinedAnalytic.lean)

For Corollary 4.2, `FineCrossing.analytic_height_squared` bounds the squared difference between the first-crossing height and the inverse center, multiplied by the log mesh, by `C_p d`. It applies to every real `0 < p < 1/2`, every dyadic precision `j ≥ d` for `p`, and all positive logarithm and square-root meshes. These independent precisions can grow arbitrarily for each fixed dimension. `quarter_height_expansion` gives the coefficient `2/3` in the integer scales. `leading_fills` bounds the actual failure probability of either graph by `4^(−d)` at the tower of height `floor((1−2p)d/(1−p))`. The closed inequality in `IsLeadingHeight` includes equality when the unrounded height is an integer. The Euler comparison in `leading_fills_exponential` gives the paper’s bound `exp(−d)` directly. [FineCrossingAnalytic.lean](../Bootstrap/FineCrossingAnalytic.lean) · [FineCrossing.lean](../Bootstrap/FineCrossing.lean) · [ExponentialTail.lean](../Bootstrap/ExponentialTail.lean)

## The Wallis constant and Poisson probabilities

`Wallis.BelowPi u v` compares `u/v`, with `v > 0`, to the supremum of twice the Wallis partial products. `wallis_product_step` proves the product recurrence, and `central_wallis_asymptotic` proves that `16^n / (n · choose(2n,n)^2)` converges to this constant. This is the convention for π in the sharp late-infection estimates. The two relative cut inequalities in those theorems express convergence to the coefficient in the paper. [Wallis.lean](../Bootstrap/Wallis.lean) · [PairCoefficient.lean](../Bootstrap/PairCoefficient.lean)

`Poisson.lawName` evaluates a count event in binomial experiments with increasing numbers of trials and vanishing trial probabilities. `poisson_mass_formula` identifies its mass at `k` as `u^k exp(−u)/k!`, with the exponential written as its Euler limit. The binomial comparison estimate is uniform over all count events, which gives total variation convergence. [Poisson.lean](../Bootstrap/Poisson.lean)

## Binomial tails

For a real density `p`, the real displacement `z` is specified by `u = z/N` in the unit interval. The integer `RealBinomial.threshold p u N` is the least `r` with `Np+z ≤ r`. The identity `real_tail_name` identifies its binomial tail with the probability of the exact closed event. `meshShift_enclosure` bounds the displacement approximation error by `N/2^j` at dyadic precision `j`. Equality at an integer threshold is included. `Band H p` puts the infection and health probabilities uniformly away from zero. Every fixed interior density satisfies such a band by `interior_band`. [RealBinomial.lean](../Bootstrap/RealBinomial.lean)

The unnumbered discussion in Section 4 uses three ranges. For `0 ≤ z ≤ G√N` at fixed `G`, `bounded_deviation` gives a positive lower bound for the real tail probability. For `N ≤ z² ≤ C N log N`, the tilt and Gaussian exponent control the tail up to constant factors. As `z²/N` tends to infinity in that range, the limiting factor is `1/√(2π)`. The uniform tilted-mode normalization follows from the logarithmic factorial estimate and Wallis’ product. `MillsRatio.relative` controls the remaining ratio of the tail to its first atom. [RealBoundedDeviation.lean](../Bootstrap/RealBoundedDeviation.lean) · [ModerateAsymptotic.lean](../Bootstrap/ModerateAsymptotic.lean) · [StirlingShape.lean](../Bootstrap/StirlingShape.lean) · [MillsRatio.lean](../Bootstrap/MillsRatio.lean)

## Verification

From the project root, run `lake build` with the toolchain in `lean-toolchain`. To check only the refined inverse theorem and its dependencies, run `lake build Bootstrap.FineCrossingAnalytic`. The aggregate build also audits the transitive axiom dependencies of the project’s theorems. [Bootstrap.lean](../Bootstrap.lean)
