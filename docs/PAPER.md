# Where to find the results in Lean

The table gives the starting pages in the 36-page PDF prepared on 29 December 2026 for arXiv submission. Its 16 numbered results and four numbered remarks correspond to 23 Lean declarations. Page numbers may differ in other versions.

Use `import PathOverlap`. Select any Lean name to open its defining file. The [full index](INDEX.md) also covers supporting results, definitions and three supplementary comparisons.

| Manuscript | Page in the checked copy | Lean declaration |
| --- | ---: | --- |
| Prop. 1.1 | 3 | [`LeanPractice.PathOverlap.strong_disorder_iff_normalized_free_energy_neg`](../Drafts/PathOverlap/Frozen/StrongDisorderFreeEnergyGap.lean) |
| Thm. 1.2 | 4 | [`LeanPractice.PathOverlap.full_path_overlap`](../Drafts/PathOverlap/Frozen/FullPathOverlap.lean) |
| Thm. 1.3 | 5 | [`LeanPractice.PathOverlap.exists_favorite_paths`](../Drafts/PathOverlap/Frozen/FavoritePaths.lean) |
| Rem. 1.4 | 5 | [`LeanPractice.PathOverlap.scaling_limit_has_atomic_marginals`](../Drafts/PathOverlap/Frozen/ScalingLimit.lean) |
| Prop. 2.1 | 8 | [`LeanPractice.PathOverlap.small_conditional_overlap_probability_tendsto_zero`](../Drafts/PathOverlap/Frozen/SmallConditionalOverlap.lean) |
| Lem. 2.2 | 8 | [`LeanPractice.PathOverlap.small_visit_probability_disorder_bound`](../Drafts/PathOverlap/Frozen/SmallVisitProbability.lean) |
| Lem. 2.3 | 8 | [`LeanPractice.PathOverlap.large_disorder_path_fraction_tendsto_zero`](../Drafts/PathOverlap/Frozen/LargeDisorderVisits.lean) |
| Prop. 3.1 | 10 | [`LeanPractice.PathOverlap.strict_free_energy_derivative_gap`](../Drafts/PathOverlap/Frozen/StrictFreeEnergyDerivativeGap.lean) |
| Lem. 3.2 | 11 | [`LeanPractice.PathOverlap.expected_full_path_overlap_le_neg_normalized_free_energy_deriv`](../Drafts/PathOverlap/Frozen/NormalizedFreeEnergyDerivative.lean) |
| Lem. 3.3 | 12 | [`LeanPractice.PathOverlap.neg_normalized_free_energy_le_expected_overlap_average`](../Drafts/PathOverlap/Frozen/NormalizedFreeEnergyOverlapAverage.lean) |
| Rem. 3.4 | 13 | [`LeanPractice.PathOverlap.neg_normalized_free_energy_le_overlap_average_of_double_moment`](../Drafts/PathOverlap/Frozen/DoubleMomentOverlapAverage.lean) · [`LeanPractice.PathOverlap.neg_normalized_free_energy_le_overlap_average_of_neg`](../Drafts/PathOverlap/Frozen/NegativeGapOverlapAverage.lean) |
| Lem. 3.5 | 14 | [`LeanPractice.PathOverlap.weighted_sum_log_defect_countable`](../Drafts/PathOverlap/Frozen/CountableWeightedSumLogDefect.lean) · [`LeanPractice.PathOverlap.weighted_sum_log_integrable_countable`](../Drafts/PathOverlap/Frozen/CountableWeightedSumLogIntegrability.lean) · [`LeanPractice.PathOverlap.weighted_sum_normalization_countable`](../Drafts/PathOverlap/Frozen/CountableWeightedSumNormalization.lean) |
| Rem. 3.6 | 16 | [`LeanPractice.PathOverlap.bounded_disorder_free_energy_comparison_and_right_derivative`](../Drafts/PathOverlap/Frozen/BoundedDisorderFreeEnergyComparison.lean) |
| Lem. 4.1 | 18 | [`LeanPractice.PathOverlap.interval_partition_log_ratio_tendsto_free_energy_difference`](../Drafts/PathOverlap/Frozen/IntervalFreeEnergy.lean) |
| Lem. 4.2 | 20 | [`LeanPractice.PathOverlap.path_interval_disorder_upper_and_concentration`](../Drafts/PathOverlap/Frozen/PathDisorder.lean) |
| Prop. 4.3 | 20 | [`LeanPractice.PathOverlap.small_conditional_overlap_probability_polynomial_bound`](../Drafts/PathOverlap/Frozen/ConditionalOverlapPolynomialBound.lean) |
| Lem. 4.4 | 23 | [`LeanPractice.PathOverlap.one_variable_weighted_disorder_bound`](../Drafts/PathOverlap/Frozen/OneVariableWeightedDisorder.lean) |
| Cor. 4.5 | 24 | [`LeanPractice.PathOverlap.small_conditional_overlap_probability_polynomial_bound_of_integrable_path_observable`](../Drafts/PathOverlap/Frozen/ObservableConditionalOverlapLocal.lean) |
| Lem. A.1 | 29 | [`LeanPractice.PathOverlap.expected_normalized_partition_function_max_le_point_to_point_max`](../Drafts/PathOverlap/Frozen/ExpectedPartitionFunctionMaxComparison.lean) |
| Rem. A.2 | 30 | [`LeanPractice.PathOverlap.weak_disorder_at_critical_inverse_temperature`](../Drafts/PathOverlap/Frozen/WeakDisorderAtCriticalInverseTemperature.lean) |

## Reading the correspondence

The links cover the mathematical conclusions. The proofs sometimes use different arguments, and individual intermediate displays do not each have a separate Lean theorem. In particular, the following conventions matter.

- In Theorem 1.3 a single selected favorite path works across all eligible intervals for a sampled path. The [joining step](SOURCES.md#section-5) belongs to the proof concerning favorite paths.
- In Remark 1.4 the subsequence of horizons is deterministic. Convergence is in distribution for the random path laws.
- Proposition 3.1 concerns the sign of the right derivative at interior inverse temperatures with negative normalized free energy. It does not establish differentiability everywhere. The quantitative strengthening is supplementary.
- In Corollary 4.5 the path observable is Borel measurable.
- Lemma A.1 fixes the dimension, which is at least three. The constant may depend on it. The lemma requires a finite exponential moment at the chosen inverse temperature and the strict collision inequality explained below. The normalized weight may have infinite variance. Proposition 1.1 also assumes (1.6). Lemma A.1 requires no centering, unit variance or two-sided exponential moment of the disorder.
- For Remark A.2, the Lean proof treats zero critical inverse temperature separately. At zero the normalized partition function is identically one.

The three [additional comparisons](INDEX.md#supplement) relate visit probabilities, expected interval overlap and conditional overlap in the two sets of definitions. They are checks of the two representations, separate from the numbered results.

## The collision condition in Appendix A

On page 29, equation (A.4) compares the expectations of the two maxima in Lemma A.1. The opening comment in [StrictCollisionCondition.lean](../LeanPractice/PathOverlap/Internal/StrongDisorderThreshold/StrictCollisionCondition.lean) gives an outdated equation number for the strict collision condition. Its derivation appears in the proof of Proposition 1.1 before (A.5).

Consider two independent simple symmetric walks started at the origin in dimension at least three. Count their collisions only at positive times. Under the assumptions of Proposition 1.1, strong disorder forces the product of the expected collision count and the variance of the normalized weight to exceed one. When the product is at most one, Lean proves a [moment bound of order greater than one](../Drafts/PathOverlap/Frozen/CollisionMomentBound.lean) uniform in the horizon. This implies uniform integrability, including at equality.
