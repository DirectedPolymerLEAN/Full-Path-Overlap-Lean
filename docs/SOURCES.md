# Selected proof credits and conventions

[Project credits](../CREDITS.md) · [Shared implementation notes](https://github.com/DirectedPolymerLEAN/DirectedPolymer-SHF-KPZ-Lean/blob/05857c6542b02a013c912e6abaa746d5c848e324/docs/NOTICES.md) · [Mathlib licence](upstream/Mathlib/LICENSE)

The library referred to below is *Directed Polymer, SHF and KPZ*.

## Comparison of renewal laws

The [normalized power-law tail](../LeanPractice/PathOverlap/Internal/RenewalComparison/PowerLaw.lean) implements a construction developed for this formalization. It supplies the comparison distribution used in the argument related to Birkner and Sun, [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-AIHP319), equations (4.17) and (4.27).

Fix \(p>1\) and \(B>0\). Choose a positive integer \(M\) so large that \(B\sum_{n\ge M}n^{-p}\le 1\). Normalize the weights \(n^{-p}\) on \(n\ge M\) to obtain a probability law. For a threshold at most \(M\), its survival probability is one. Above \(M\), its mass at each integer \(n\) is at least \(Bn^{-p}\). Its survival probability therefore dominates that of every probability law on the positive integers whose masses are bounded by \(Bn^{-p}\). This describes the construction used in Lean. It makes no claim that the cited paper uses this particular construction.

## Section 5

The [enlargement of a family of candidate paths](../Drafts/PathOverlap/Providers/FavoritePathEnlargement.lean) uses the idea credited to Bates, Section 3, Claim 3.2 and (3.7). The implementation joins paths at a meeting and uses a fixed grid to control the loss. This step enters the proofs of the two results on favorite paths. The main full-path overlap theorem does not depend on this step.

## Supplementary estimates

The [one-site estimate](../LeanPractice/PathOverlap/Internal/QuantitativeResponse/Scalar.lean) adapts a preliminary calculation developed for the quantitative version of Proposition 3.1. That quantitative conclusion is supplementary.

The [uniform integrability argument](../LeanPractice/PathOverlap/Internal/StrongDisorderThreshold/HigherMomentUniformIntegrability.lean) builds on a preliminary project draft. Its real-exponent argument uses the restriction estimate in Mathlib. The case of exponent two was informed by the library’s earlier proof in `DirectedPolymer/CollisionSecondMoments/UniformIntegrability.lean`. The Lean proof here treats general real exponents above one.

See the [numbered items](PAPER.md) for the correspondence between the paper and its Lean formalization.

## Proofs shared with the library

The following table locates the twelve earlier renewal arguments adapted in the library. The first column names the library files under `DirectedPolymer/RenewalCounts/Proofs`. Follow the links in the second column to read the arguments in this companion.

| Library file | Companion source under `LeanPractice/PathOverlap/Internal/` | How the arguments are related |
| --- | --- | --- |
| `CountCombinatorics.lean` | [RenewalComparison/CountCombinatorics.lean](../LeanPractice/PathOverlap/Internal/RenewalComparison/CountCombinatorics.lean) | A finite sequence of gaps is decomposed according to its first gap. |
| `CountIntegral.lean` | [RenewalComparison/CountIntegral.lean](../LeanPractice/PathOverlap/Internal/RenewalComparison/CountIntegral.lean) | The integral over a finite product reduces to the initial coordinates. The library also compares penalties for real parameters. |
| `Count.lean` | [PathConcatenation.lean](../LeanPractice/PathOverlap/Internal/PathConcatenation.lean) and [RenewalComparison/Count.lean](../LeanPractice/PathOverlap/Internal/RenewalComparison/Count.lean) | The Laplace transform uses finite coordinates. The correspondence between time indices also adapts the argument in `PathConcatenation`. |
| `CountRecurrence.lean` | [RenewalComparison/CountRecurrence.lean](../LeanPractice/PathOverlap/Internal/RenewalComparison/CountRecurrence.lean) and [RenewalComparison/ConstrainedComparison.lean](../LeanPractice/PathOverlap/Internal/RenewalComparison/ConstrainedComparison.lean) | Conditioning on the first positive gap gives the recurrence. The library treats a zero time horizon separately. The lemma `pmf_real_hasSum` states that the real masses of a probability mass function on the positive integers sum to one. The same proof occurs in `ConstrainedComparison.lean`. |
| `TailOrder.lean` | [RenewalComparison/TailOrder.lean](../LeanPractice/PathOverlap/Internal/RenewalComparison/TailOrder.lean) | Finite summation by parts compares the gap laws using stochastic order. |
| `Comparison.lean` | [RenewalComparison/ConstrainedComparison.lean](../LeanPractice/PathOverlap/Internal/RenewalComparison/ConstrainedComparison.lean) | The paper compares a constrained walk with a renewal process. The library adapts the recurrence and uses a new induction for homogeneous gap laws. |
| `CountEstimate.lean` | [RenewalDecay/CountEstimate.lean](../LeanPractice/PathOverlap/Internal/RenewalDecay/CountEstimate.lean) | Split according to the number of renewals and apply a fractional moment bound to a gap. |
| `GapMoment.lean` | [RenewalDecay/GapMoment.lean](../LeanPractice/PathOverlap/Internal/RenewalDecay/GapMoment.lean) | A global power bound on the gap probabilities suffices for the fractional moment estimate. |
| `PartialSums.lean` | [RenewalDecay/PartialSums.lean](../LeanPractice/PathOverlap/Internal/RenewalDecay/PartialSums.lean) | The proof integrates powers of finite partial sums using the library’s fractional moment inequality. |
| `ScalarLimits.lean` | [RenewalDecay/ScalarLimits.lean](../LeanPractice/PathOverlap/Internal/RenewalDecay/ScalarLimits.lean) | Intermediate powers control the integer parts and the scalar limits. |
| `StretchedExponential.lean` | [StretchedExponential.lean](../LeanPractice/PathOverlap/Internal/StretchedExponential.lean) | The library uses only the decay of a power times a stretched exponential. |
| `Decay.lean` | [RenewalDecay/Decay.lean](../LeanPractice/PathOverlap/Internal/RenewalDecay/Decay.lean) | The limiting estimate starts from a quadratic upper bound on the gap probabilities. |

The library also uses the method of [splitting by the renewal count](../LeanPractice/PathOverlap/Internal/RenewalDecay/CountEstimate.lean) in its capped gap estimate. The estimate retains the contribution of gaps longer than the horizon. The short match with [PartialSums](../LeanPractice/PathOverlap/Internal/RenewalDecay/PartialSums.lean) concerns a finite sum.

Other calculations shared between the projects are listed below. The direction of reuse for uniform integrability is described above.

| Library file | Companion source under `LeanPractice/PathOverlap/Internal/` | How the arguments are related |
| --- | --- | --- |
| `HeatKernelBinomialBounds.lean` | [RandomWalkBinomialBounds.lean](../LeanPractice/PathOverlap/Internal/RandomWalkBinomialBounds.lean) | The proof adapts the recurrence and the bound on normalized central binomial coefficients. |
| `HeatKernelBinomialMoments.lean` | [SimpleWalkHeatKernel/BinomialMoments.lean](../LeanPractice/PathOverlap/Internal/SimpleWalkHeatKernel/BinomialMoments.lean) | The scalar estimate uses binomial moments and a bound on weighted central coefficients. |
| `HeatKernelCoordinateProduct.lean` | [SimpleWalkHeatKernel/CoordinateProduct.lean](../LeanPractice/PathOverlap/Internal/SimpleWalkHeatKernel/CoordinateProduct.lean), [FiniteWalkKernels.lean](../LeanPractice/PathOverlap/Internal/FiniteWalkKernels.lean) and [ThreeCoordinateWalk.lean](../LeanPractice/PathOverlap/Internal/ThreeCoordinateWalk.lean) | The library extends the product in `CoordinateProduct.lean` from coordinates indexed by `Fin d` to any finite index type. The kernel for a single coordinate and its nonnegativity proof also appear in `FiniteWalkKernels.lean`. The calculation of its powers and the bound by the normalized central binomial coefficient follow `ThreeCoordinateWalk.lean`. |
| `HeatKernelFiniteKernels.lean` | [FiniteProbabilityKernels.lean](../LeanPractice/PathOverlap/Internal/FiniteProbabilityKernels.lean) | The finite kernel calculations supply nonnegativity and multiplication rules. |
| `HeatKernelMixtures.lean` | [FiniteKernelMixtures.lean](../LeanPractice/PathOverlap/Internal/FiniteKernelMixtures.lean) | The library uses the method of mixing finite kernels. It constructs a component of positive mass separately for general increments. |
| `HeatKernelSmoothingComponent.lean` | [FiniteWalkKernels.lean](../LeanPractice/PathOverlap/Internal/FiniteWalkKernels.lean) | Four lines about nonnegativity agree. The origin of that short calculation remains unresolved. |
| `PmfSums.lean` | [FinitePolymerOverlap.lean](../LeanPractice/PathOverlap/Internal/FinitePolymerOverlap.lean) | The paper uses finite visit sums. The library proves summability and the identities for a countable probability mass function. |
| `Moments.lean` | [TemperatureMonotonicity/MomentContinuity.lean](../LeanPractice/PathOverlap/Internal/TemperatureMonotonicity/MomentContinuity.lean) | The proof adapts domination at the endpoint and continuity of the cumulant at zero. The deduction for small ratios is separate. |
| `Summability.lean` | [DefectiveConvolution.lean](../LeanPractice/PathOverlap/Internal/DefectiveConvolution.lean) | The first three estimates adapt the convolution argument on the natural numbers. The library then converts it to strictly positive gaps. |

The block argument in `HeatKernelBlocking.lean` is related to the method in [SimpleWalkHeatKernelUpper.lean](../LeanPractice/PathOverlap/Internal/SimpleWalkHeatKernelUpper.lean). For the simple walk, the companion groups steps into blocks of length equal to the dimension and uses a product over the coordinates. The library allows any fixed positive block length for which the hypotheses on the smoothing component hold. This credit concerns the method.

## Subsequent reuse in the library

The [real-exponent uniform integrability proof](../LeanPractice/PathOverlap/Internal/StrongDisorderThreshold/HigherMomentUniformIntegrability.lean) uses Mathlib’s estimate for a restricted measure. The library’s earlier second-moment argument informed the special case of order two. The library subsequently adapted the real-exponent argument for arbitrary index sets and finite measures. These are distinct steps in the implementation history.

The [renewal comparison for power-law tails](../LeanPractice/PathOverlap/Internal/RenewalComparison/PowerLaw.lean) is also used in the library’s critical moment argument. The companion’s Section 5 construction concerning favorite paths remains in this project. Cite the manuscript by Zi’an Li, Rongfeng Sun, Ran Wei and Hang Zhang for its mathematical results and identify the separate software version when using a Lean proof.

## Earlier references in the low-temperature proofs

The [one-dimensional change of measure](../LeanPractice/PathOverlap/Internal/LowTemperature/DimensionOneChangeMeasure.lean) uses the [library’s weighted Hölder estimate](https://github.com/DirectedPolymerLEAN/DirectedPolymer-SHF-KPZ-Lean/blob/05857c6542b02a013c912e6abaa746d5c848e324/DirectedPolymer/Frozen/FractionalMoments/WeightedHolder.lean) at exponent one half. The two integrability conditions are verified for the finite tilt in the companion.

The [walk prefix estimates](../LeanPractice/PathOverlap/Internal/LowTemperature/WalkPrefixMoments.lean) use the finite product argument developed in [PathConcatenation](../LeanPractice/PathOverlap/Internal/PathConcatenation.lean) and [StraddlingAverages](../LeanPractice/PathOverlap/Internal/ConstrainedSummability/StraddlingAverages.lean). The reference to these files credits the construction. It does not mean that the walk prefix estimates import the constrained model.
