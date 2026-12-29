# Full-path overlap for directed polymers in strong disorder

The index covers 198 entries in the paper formalization and [three supplementary comparisons](#supplement). Select any declaration name to open its source.

```lean
import PathOverlap

#check LeanPractice.PathOverlap.full_path_overlap
```

[Selected source notes](SOURCES.md) · [Credits](../CREDITS.md)

## Full Path Overlap

Use `import PathOverlap` in the companion project. These 198 entries include 83 definitions and 115 theorems. The number of Lean declarations is different from the number of numbered results in the manuscript.

- [`LeanPractice.PathOverlap.weighted_sum_log_defect`](../LeanPractice/PathOverlap/WeightedSumLogDefect.lean) · theorem
- [`LeanPractice.PathOverlap.free_energy_le_overlap_average`](../LeanPractice/PathOverlap/Frozen/FreeEnergyOverlapAverage.lean) · theorem
- [`LeanPractice.PathOverlap.rawFiniteFreeEnergy`](../LeanPractice/PathOverlap/Frozen/RawFiniteFreeEnergy.lean) · definition
- [`LeanPractice.PathOverlap.overlap_le_neg_free_energy_deriv`](../LeanPractice/PathOverlap/Frozen/FreeEnergyDerivative.lean) · theorem
- [`LeanPractice.PathOverlap.exponentialMoment`](../LeanPractice/PathOverlap/Frozen/Revised/ExponentialMoment.lean) · definition
- [`LeanPractice.PathOverlap.annealedFreeEnergy`](../LeanPractice/PathOverlap/Frozen/Revised/AnnealedFreeEnergy.lean) · definition
- [`LeanPractice.PathOverlap.walkPositionAt`](../LeanPractice/PathOverlap/Frozen/Revised/WalkPositionAt.lean) · definition
- [`LeanPractice.PathOverlap.polymerPathWeight`](../LeanPractice/PathOverlap/Frozen/Revised/PolymerPathWeight.lean) · definition
- [`LeanPractice.PathOverlap.partitionFunction`](../LeanPractice/PathOverlap/Frozen/Revised/PartitionFunction.lean) · definition
- [`LeanPractice.PathOverlap.polymerPathProbability`](../LeanPractice/PathOverlap/Frozen/Revised/PolymerPathProbability.lean) · definition
- [`LeanPractice.PathOverlap.polymerVisitProbability`](../LeanPractice/PathOverlap/Frozen/Revised/PolymerVisitProbability.lean) · definition
- [`LeanPractice.PathOverlap.pathIntervalOverlap`](../LeanPractice/PathOverlap/Frozen/Revised/PathIntervalOverlap.lean) · definition
- [`LeanPractice.PathOverlap.conditionalOverlap`](../LeanPractice/PathOverlap/Frozen/Revised/ConditionalOverlap.lean) · definition
- [`LeanPractice.PathOverlap.expectedIntervalOverlap`](../LeanPractice/PathOverlap/Frozen/Revised/ExpectedIntervalOverlap.lean) · definition
- [`LeanPractice.PathOverlap.small_visit_probability_disorder_bound`](../Drafts/PathOverlap/Frozen/SmallVisitProbability.lean) · theorem
- [`LeanPractice.PathOverlap.large_disorder_path_fraction_tendsto_zero`](../Drafts/PathOverlap/Frozen/LargeDisorderVisits.lean) · theorem
- [`LeanPractice.PathOverlap.small_conditional_overlap_probability_tendsto_zero`](../Drafts/PathOverlap/Frozen/SmallConditionalOverlap.lean) · theorem
- [`LeanPractice.PathOverlap.expectedIntervalOverlap_eq_sum_polymerPathProbability_mul_conditionalOverlap`](../Drafts/PathOverlap/Frozen/AveragingConditionalOverlap.lean) · theorem
- [`LeanPractice.PathOverlap.small_expected_interval_overlap_indicator_le_conditional_overlap_mass`](../Drafts/PathOverlap/Frozen/ConditionalOverlapComparison.lean) · theorem
- [`LeanPractice.PathOverlap.infinite_annealed_interval_overlap_probability_tendsto_zero`](../Drafts/PathOverlap/Frozen/InfiniteAnnealedIntervalOverlap.lean) · theorem
- [`LeanPractice.PathOverlap.weighted_sum_normalization_countable`](../Drafts/PathOverlap/Frozen/CountableWeightedSumNormalization.lean) · theorem
- [`LeanPractice.PathOverlap.weighted_sum_log_integrable_countable`](../Drafts/PathOverlap/Frozen/CountableWeightedSumLogIntegrability.lean) · theorem
- [`LeanPractice.PathOverlap.weighted_sum_log_defect_countable`](../Drafts/PathOverlap/Frozen/CountableWeightedSumLogDefect.lean) · theorem
- [`LeanPractice.PathOverlap.originalFiniteFreeEnergy`](../LeanPractice/PathOverlap/Frozen/Revised/OriginalFiniteFreeEnergy.lean) · definition
- [`LeanPractice.PathOverlap.normalizedFiniteFreeEnergy`](../LeanPractice/PathOverlap/Frozen/Revised/NormalizedFiniteFreeEnergy.lean) · definition
- [`LeanPractice.PathOverlap.expected_full_path_overlap_le_neg_normalized_free_energy_deriv`](../Drafts/PathOverlap/Frozen/NormalizedFreeEnergyDerivative.lean) · theorem
- [`LeanPractice.PathOverlap.neg_normalized_free_energy_le_expected_overlap_average`](../Drafts/PathOverlap/Frozen/NormalizedFreeEnergyOverlapAverage.lean) · theorem
- [`LeanPractice.PathOverlap.log_partition_function_integrable`](../Drafts/PathOverlap/Frozen/LogPartitionFunctionIntegrability.lean) · theorem
- [`LeanPractice.PathOverlap.original_finite_free_energy_bounds_and_superadditivity`](../Drafts/PathOverlap/Frozen/FiniteFreeEnergyBoundsAndSuperadditivity.lean) · theorem
- [`LeanPractice.PathOverlap.exists_unique_original_free_energy_limit`](../Drafts/PathOverlap/Frozen/OriginalFreeEnergyLimit.lean) · theorem
- [`LeanPractice.PathOverlap.originalFreeEnergy`](../LeanPractice/PathOverlap/Frozen/Revised/OriginalFreeEnergy.lean) · definition
- [`LeanPractice.PathOverlap.originalFreeEnergy_spec`](../LeanPractice/PathOverlap/Frozen/Revised/OriginalFreeEnergySpec.lean) · theorem
- [`LeanPractice.PathOverlap.normalizedFreeEnergy`](../LeanPractice/PathOverlap/Frozen/Revised/NormalizedFreeEnergy.lean) · definition
- [`LeanPractice.PathOverlap.normalizedFreeEnergy_spec`](../LeanPractice/PathOverlap/Frozen/Revised/NormalizedFreeEnergySpec.lean) · theorem
- [`LeanPractice.PathOverlap.exists_unique_free_energy_right_derivatives`](../Drafts/PathOverlap/Frozen/FreeEnergyRightDerivatives.lean) · theorem
- [`LeanPractice.PathOverlap.strict_free_energy_derivative_gap`](../Drafts/PathOverlap/Frozen/StrictFreeEnergyDerivativeGap.lean) · theorem
- [`LeanPractice.PathOverlap.expected_full_path_overlap_tendsto_zero_of_normalized_free_energy_eq_zero_of_mem_interior`](../Drafts/PathOverlap/Frozen/VanishingOverlapInterior.lean) · theorem
- [`LeanPractice.PathOverlap.pathIntervalDisorderAverage`](../LeanPractice/PathOverlap/Frozen/Revised/PathIntervalDisorderAverage.lean) · definition
- [`LeanPractice.PathOverlap.intervalPerturbedPartitionFunction`](../LeanPractice/PathOverlap/Frozen/Revised/IntervalPerturbedPartitionFunction.lean) · definition
- [`LeanPractice.PathOverlap.originalFreeEnergyRightDerivative`](../LeanPractice/PathOverlap/Frozen/Revised/OriginalFreeEnergyRightDerivative.lean) · definition
- [`LeanPractice.PathOverlap.originalFreeEnergyRightDerivative_spec`](../LeanPractice/PathOverlap/Frozen/Revised/OriginalFreeEnergyRightDerivativeSpec.lean) · theorem
- [`LeanPractice.PathOverlap.interval_partition_log_ratio_tendsto_free_energy_difference`](../Drafts/PathOverlap/Frozen/IntervalFreeEnergy.lean) · theorem
- [`LeanPractice.PathOverlap.path_interval_disorder_upper_and_concentration`](../Drafts/PathOverlap/Frozen/PathDisorder.lean) · theorem
- [`LeanPractice.PathOverlap.one_variable_weighted_disorder_bound`](../Drafts/PathOverlap/Frozen/OneVariableWeightedDisorder.lean) · theorem
- [`LeanPractice.PathOverlap.small_conditional_overlap_probability_polynomial_bound`](../Drafts/PathOverlap/Frozen/ConditionalOverlapPolynomialBound.lean) · theorem
- [`LeanPractice.PathOverlap.interior_negative_free_energy_interval_overlap_probability_tendsto_zero`](../Drafts/PathOverlap/Frozen/InteriorNegativeFreeEnergyIntervalOverlap.lean) · theorem
- [`LeanPractice.PathOverlap.boundedDisorderObservable`](../LeanPractice/PathOverlap/Frozen/Revised/BoundedDisorderObservable.lean) · definition
- [`LeanPractice.PathOverlap.auxiliaryAnnealedFreeEnergy`](../LeanPractice/PathOverlap/Frozen/Revised/AuxiliaryAnnealedFreeEnergy.lean) · definition
- [`LeanPractice.PathOverlap.auxiliaryNormalizedWeight`](../LeanPractice/PathOverlap/Frozen/Revised/AuxiliaryNormalizedWeight.lean) · definition
- [`LeanPractice.PathOverlap.auxiliaryPartitionFunctionSegment`](../LeanPractice/PathOverlap/Frozen/Revised/AuxiliaryPartitionFunctionSegment.lean) · definition
- [`LeanPractice.PathOverlap.auxiliaryPartitionFunction`](../LeanPractice/PathOverlap/Frozen/Revised/AuxiliaryPartitionFunction.lean) · definition
- [`LeanPractice.PathOverlap.auxiliaryPathProbability`](../LeanPractice/PathOverlap/Frozen/Revised/AuxiliaryPathProbability.lean) · definition
- [`LeanPractice.PathOverlap.auxiliaryFiniteFreeEnergy`](../LeanPractice/PathOverlap/Frozen/Revised/AuxiliaryFiniteFreeEnergy.lean) · definition
- [`LeanPractice.PathOverlap.auxiliaryNormalizedFiniteFreeEnergy`](../LeanPractice/PathOverlap/Frozen/Revised/AuxiliaryNormalizedFiniteFreeEnergy.lean) · definition
- [`LeanPractice.PathOverlap.auxiliaryOverlap`](../LeanPractice/PathOverlap/Frozen/Revised/AuxiliaryOverlap.lean) · definition
- [`LeanPractice.PathOverlap.auxiliary_annealed_free_energy_smooth_derivative`](../Drafts/PathOverlap/Frozen/AuxiliaryAnnealedFreeEnergySmoothDerivative.lean) · theorem
- [`LeanPractice.PathOverlap.exists_unique_auxiliary_free_energy_limit`](../Drafts/PathOverlap/Frozen/AuxiliaryFreeEnergyLimit.lean) · theorem
- [`LeanPractice.PathOverlap.auxiliary_normalized_weight_uniform_bounds`](../Drafts/PathOverlap/Frozen/AuxiliaryNormalizedWeightUniformBounds.lean) · theorem
- [`LeanPractice.PathOverlap.auxiliaryFreeEnergy`](../LeanPractice/PathOverlap/Frozen/Revised/AuxiliaryFreeEnergy.lean) · definition
- [`LeanPractice.PathOverlap.auxiliaryNormalizedFreeEnergy`](../LeanPractice/PathOverlap/Frozen/Revised/AuxiliaryNormalizedFreeEnergy.lean) · definition
- [`LeanPractice.PathOverlap.auxiliaryFreeEnergy_spec`](../LeanPractice/PathOverlap/Frozen/Revised/AuxiliaryFreeEnergySpec.lean) · theorem
- [`LeanPractice.PathOverlap.uniformIntegrable_auxiliaryNormalizedWeight`](../Drafts/PathOverlap/Frozen/AuxiliaryWeightUniformIntegrability.lean) · theorem
- [`LeanPractice.PathOverlap.auxiliary_normalized_weight_negative_log_second_moment_bound`](../Drafts/PathOverlap/Frozen/AuxiliaryWeightNegativeLogSecondMoment.lean) · theorem
- [`LeanPractice.PathOverlap.iInf_integral_sqrt_auxiliaryNormalizedWeight_pos`](../Drafts/PathOverlap/Frozen/AuxiliaryWeightSqrtExpectation.lean) · theorem
- [`LeanPractice.PathOverlap.auxiliary_normalized_weight_log_difference_lower_bound`](../Drafts/PathOverlap/Frozen/AuxiliaryWeightLogDifference.lean) · theorem
- [`LeanPractice.PathOverlap.expected_auxiliary_overlap_le_neg_normalized_finite_free_energy_deriv`](../Drafts/PathOverlap/Frozen/AuxiliaryFreeEnergyDerivativeOverlap.lean) · theorem
- [`LeanPractice.PathOverlap.auxiliary_normalized_free_energy_increment_le_expected_overlap`](../Drafts/PathOverlap/Frozen/AuxiliaryFreeEnergyIncrementOverlap.lean) · theorem
- [`LeanPractice.PathOverlap.auxiliary_normalized_free_energy_gap_bound`](../Drafts/PathOverlap/Frozen/AuxiliaryFreeEnergyGapBound.lean) · theorem
- [`LeanPractice.PathOverlap.strict_auxiliary_free_energy_right_derivative_gap`](../Drafts/PathOverlap/Frozen/StrictAuxiliaryFreeEnergyDerivativeGap.lean) · theorem
- [`LeanPractice.PathOverlap.expected_full_path_overlap_tendsto_zero_of_normalized_free_energy_eq_zero`](../Drafts/PathOverlap/Frozen/VanishingOverlapFinite.lean) · theorem
- [`LeanPractice.PathOverlap.auxiliaryIntervalPartitionFunction`](../LeanPractice/PathOverlap/Frozen/Revised/AuxiliaryIntervalPartitionFunction.lean) · definition
- [`LeanPractice.PathOverlap.auxiliary_interval_partition_log_ratio_tendsto_free_energy_difference`](../Drafts/PathOverlap/Frozen/AuxiliaryIntervalFreeEnergy.lean) · theorem
- [`LeanPractice.PathOverlap.auxiliary_path_interval_observable_upper`](../Drafts/PathOverlap/Frozen/AuxiliaryPathObservable.lean) · theorem
- [`LeanPractice.PathOverlap.small_conditional_overlap_probability_polynomial_bound_of_normalized_free_energy_neg`](../Drafts/PathOverlap/Frozen/FiniteConditionalOverlapPolynomialBound.lean) · theorem
- [`LeanPractice.PathOverlap.negative_normalized_free_energy_interval_overlap_probability_tendsto_zero`](../Drafts/PathOverlap/Frozen/FiniteNegativeFreeEnergyIntervalOverlap.lean) · theorem
- [`LeanPractice.PathOverlap.normalizedPartitionFunction`](../LeanPractice/PathOverlap/Frozen/Revised/NormalizedPartitionFunction.lean) · definition
- [`LeanPractice.PathOverlap.StrongDisorder`](../LeanPractice/PathOverlap/Frozen/Revised/StrongDisorder.lean) · definition
- [`LeanPractice.PathOverlap.strong_disorder_iff_normalized_free_energy_neg`](../Drafts/PathOverlap/Frozen/StrongDisorderFreeEnergyGap.lean) · theorem
- [`LeanPractice.PathOverlap.pointToPointPartitionFunction`](../LeanPractice/PathOverlap/Frozen/Revised/PointToPointPartitionFunction.lean) · definition
- [`LeanPractice.PathOverlap.normalizedPointToPointPartitionFunction`](../LeanPractice/PathOverlap/Frozen/Revised/NormalizedPointToPointPartitionFunction.lean) · definition
- [`LeanPractice.PathOverlap.exists_unique_normalized_partition_function_maxima`](../Drafts/PathOverlap/Frozen/NormalizedPartitionFunctionMaxima.lean) · theorem
- [`LeanPractice.PathOverlap.normalizedPartitionFunctionMax`](../LeanPractice/PathOverlap/Frozen/Revised/NormalizedPartitionFunctionMax.lean) · definition
- [`LeanPractice.PathOverlap.normalizedPointToPointPartitionFunctionMax`](../LeanPractice/PathOverlap/Frozen/Revised/NormalizedPointToPointPartitionFunctionMax.lean) · definition
- [`LeanPractice.PathOverlap.normalizedPartitionFunctionMaxima_spec`](../Drafts/PathOverlap/Frozen/NormalizedPartitionFunctionMaximaSpec.lean) · theorem
- [`LeanPractice.PathOverlap.normalizedDisorderWeight`](../LeanPractice/PathOverlap/Frozen/Revised/NormalizedDisorderWeight.lean) · definition
- [`LeanPractice.PathOverlap.normalizedDisorderWeightVariance`](../LeanPractice/PathOverlap/Frozen/Revised/NormalizedDisorderWeightVariance.lean) · definition
- [`LeanPractice.PathOverlap.normalizedDisorderWeight_spec`](../Drafts/PathOverlap/Frozen/NormalizedDisorderWeightSpec.lean) · theorem
- [`LeanPractice.PathOverlap.walkCollisionProbability`](../LeanPractice/PathOverlap/Frozen/Revised/WalkCollisionProbability.lean) · definition
- [`LeanPractice.PathOverlap.walkCollisionGreenFunction`](../LeanPractice/PathOverlap/Frozen/Revised/WalkCollisionGreenFunction.lean) · definition
- [`LeanPractice.PathOverlap.walkCollisionGreenFunction_spec`](../Drafts/PathOverlap/Frozen/WalkCollisionGreenFunctionSpec.lean) · theorem
- [`LeanPractice.PathOverlap.expected_normalized_partition_function_max_le_point_to_point_max`](../Drafts/PathOverlap/Frozen/ExpectedPartitionFunctionMaxComparison.lean) · theorem
- [`LeanPractice.PathOverlap.uniform_normalized_partition_moment_of_variance_mul_green_le_one`](../Drafts/PathOverlap/Frozen/CollisionMomentBound.lean) · theorem
- [`LeanPractice.PathOverlap.normalized_free_energy_neg_of_dimension_le_two`](../Drafts/PathOverlap/Frozen/LowDimensionalFreeEnergyGap.lean) · theorem
- [`LeanPractice.PathOverlap.normalized_free_energy_le_of_small_sqrt_moment`](../Drafts/PathOverlap/Frozen/FiniteBlockFreeEnergyCriterion.lean) · theorem
- [`LeanPractice.PathOverlap.walkCollisionCount`](../LeanPractice/PathOverlap/Frozen/WalkPinning/CollisionCount.lean) · definition
- [`LeanPractice.PathOverlap.walkPinningPartitionFunction`](../LeanPractice/PathOverlap/Frozen/WalkPinning/PartitionFunction.lean) · definition
- [`LeanPractice.PathOverlap.uniform_walk_pinning_fractional_moment_at_collision_threshold`](../Drafts/PathOverlap/Frozen/WalkPinningCriticalMoment.lean) · theorem
- [`LeanPractice.PathOverlap.simpleWalkTransitionProbability`](../LeanPractice/PathOverlap/Frozen/WalkPinning/TransitionProbability.lean) · definition
- [`LeanPractice.PathOverlap.walkPinningConstrainedPartitionFunction`](../LeanPractice/PathOverlap/Frozen/WalkPinning/ConstrainedPartitionFunction.lean) · definition
- [`LeanPractice.PathOverlap.walkPinningRenewalKernel`](../LeanPractice/PathOverlap/Frozen/WalkPinning/RenewalKernel.lean) · definition
- [`LeanPractice.PathOverlap.walkPinningRenewalWeight`](../LeanPractice/PathOverlap/Frozen/WalkPinning/RenewalWeight.lean) · definition
- [`LeanPractice.PathOverlap.walk_pinning_constrained_fractional_moments_summable_at_collision_threshold`](../Drafts/PathOverlap/Frozen/WalkPinningConstrainedMomentSummability.lean) · theorem
- [`LeanPractice.PathOverlap.walkPinningPreviousMarkedTime`](../LeanPractice/PathOverlap/Frozen/WalkPinning/PreviousMarkedTime.lean) · definition
- [`LeanPractice.PathOverlap.walkPinningMarkedWeight`](../LeanPractice/PathOverlap/Frozen/WalkPinning/MarkedWeight.lean) · definition
- [`LeanPractice.PathOverlap.walkPinningRenewalConstrainedPartitionFunction`](../LeanPractice/PathOverlap/Frozen/WalkPinning/RenewalConstrainedPartitionFunction.lean) · definition
- [`LeanPractice.PathOverlap.walkPinningVisitedBlocks`](../LeanPractice/PathOverlap/Frozen/WalkPinning/VisitedBlocks.lean) · definition
- [`LeanPractice.PathOverlap.walkPinningCoarsePartitionFunction`](../LeanPractice/PathOverlap/Frozen/WalkPinning/CoarsePartitionFunction.lean) · definition
- [`LeanPractice.PathOverlap.walkPinningChangeMatrixEntry`](../LeanPractice/PathOverlap/Frozen/WalkPinning/ChangeMatrixEntry.lean) · definition
- [`LeanPractice.PathOverlap.walkPinningBlockQuadraticForm`](../LeanPractice/PathOverlap/Frozen/WalkPinning/BlockQuadraticForm.lean) · definition
- [`LeanPractice.PathOverlap.walkPinningChangeEpsilon`](../LeanPractice/PathOverlap/Frozen/WalkPinning/ChangeEpsilon.lean) · definition
- [`LeanPractice.PathOverlap.walkPinningChangeWeight`](../LeanPractice/PathOverlap/Frozen/WalkPinning/ChangeWeight.lean) · definition
- [`LeanPractice.PathOverlap.uniform_walk_pinning_block_quadratic_second_moment`](../Drafts/PathOverlap/Frozen/WalkPinningQuadraticSecondMoment.lean) · theorem
- [`LeanPractice.PathOverlap.walk_pinning_block_quadratic_iterated_tail_limits`](../Drafts/PathOverlap/Frozen/WalkPinningQuadraticTailLimits.lean) · theorem
- [`LeanPractice.PathOverlap.walkPinningRenewalBlockProbability`](../LeanPractice/PathOverlap/Frozen/WalkPinning/RenewalBlockProbability.lean) · definition
- [`LeanPractice.PathOverlap.walk_pinning_coarse_partition_annealed_identity`](../Drafts/PathOverlap/Frozen/WalkPinningCoarseAnnealedIdentity.lean) · theorem
- [`LeanPractice.PathOverlap.walk_pinning_renewal_block_probability_bounds`](../Drafts/PathOverlap/Frozen/WalkPinningRenewalBlockProbabilityBounds.lean) · theorem
- [`LeanPractice.PathOverlap.walk_pinning_three_dimensional_renewal_block_spacing_bound`](../Drafts/PathOverlap/Frozen/WalkPinningThreeDimensionalRenewalBlockSpacingBound.lean) · theorem
- [`LeanPractice.PathOverlap.walk_pinning_three_dimensional_change_measure_estimate`](../Drafts/PathOverlap/Frozen/WalkPinningThreeDimensionalChangeMeasureEstimate.lean) · theorem
- [`LeanPractice.PathOverlap.walkPinningTiltedWalkMass`](../LeanPractice/PathOverlap/Frozen/WalkPinning/TiltedWalkMass.lean) · definition
- [`LeanPractice.PathOverlap.walkPinningTiltedExpectation`](../LeanPractice/PathOverlap/Frozen/WalkPinning/TiltedExpectation.lean) · definition
- [`LeanPractice.PathOverlap.walkPinningConditionalRenewalExpectation`](../LeanPractice/PathOverlap/Frozen/WalkPinning/ConditionalRenewalExpectation.lean) · definition
- [`LeanPractice.PathOverlap.walk_pinning_conditional_mean_lower_tail`](../Drafts/PathOverlap/Frozen/WalkPinningConditionalMeanLowerTail.lean) · theorem
- [`LeanPractice.PathOverlap.walk_pinning_conditional_variance_bound`](../Drafts/PathOverlap/Frozen/WalkPinningConditionalVarianceBound.lean) · theorem
- [`LeanPractice.PathOverlap.walkPinningTwoStepTiltPairFactor`](../LeanPractice/PathOverlap/Frozen/WalkPinning/TwoStepTiltPairFactor.lean) · definition
- [`LeanPractice.PathOverlap.walkPinningTwoStepTiltDensity`](../LeanPractice/PathOverlap/Frozen/WalkPinning/TwoStepTiltDensity.lean) · definition
- [`LeanPractice.PathOverlap.walkPinningTwoStepTiltExpectation`](../LeanPractice/PathOverlap/Frozen/WalkPinning/TwoStepTiltExpectation.lean) · definition
- [`LeanPractice.PathOverlap.walkPinningTwoStepTiltEvenStartReturnProbability`](../LeanPractice/PathOverlap/Frozen/WalkPinning/TwoStepTiltEvenStartReturnProbability.lean) · definition
- [`LeanPractice.PathOverlap.walkPinningTwoStepTiltOddStartReturnProbability`](../LeanPractice/PathOverlap/Frozen/WalkPinning/TwoStepTiltOddStartReturnProbability.lean) · definition
- [`LeanPractice.PathOverlap.walkPinningTwoStepTiltEvenStartGreenFunction`](../LeanPractice/PathOverlap/Frozen/WalkPinning/TwoStepTiltEvenStartGreenFunction.lean) · definition
- [`LeanPractice.PathOverlap.walkPinningTwoStepTiltOddStartGreenFunction`](../LeanPractice/PathOverlap/Frozen/WalkPinning/TwoStepTiltOddStartGreenFunction.lean) · definition
- [`LeanPractice.PathOverlap.walk_pinning_two_step_tilt_green_functions_pos_finite`](../Drafts/PathOverlap/Frozen/WalkPinningTwoStepTiltGreenFunctionSpec.lean) · theorem
- [`LeanPractice.PathOverlap.walkPinningTwoStepTiltRenewalKernel`](../LeanPractice/PathOverlap/Frozen/WalkPinning/TwoStepTiltRenewalKernel.lean) · definition
- [`LeanPractice.PathOverlap.walk_pinning_two_step_tilt_renewal_annealed_identity`](../Drafts/PathOverlap/Frozen/WalkPinningTwoStepTiltRenewalAnnealedIdentity.lean) · theorem
- [`LeanPractice.PathOverlap.walk_pinning_two_step_tilt_green_functions_decrease`](../Drafts/PathOverlap/Frozen/WalkPinningTwoStepTiltGreenFunctionDecrease.lean) · theorem
- [`LeanPractice.PathOverlap.renewalCountLaplaceTransform`](../LeanPractice/PathOverlap/Frozen/WalkPinning/RenewalCountLaplaceTransform.lean) · definition
- [`LeanPractice.PathOverlap.walk_pinning_two_step_tilt_change_of_measure_bound`](../Drafts/PathOverlap/Frozen/WalkPinningTwoStepTiltChangeOfMeasureBound.lean) · theorem
- [`LeanPractice.PathOverlap.walk_pinning_two_step_tilt_renewal_comparison`](../Drafts/PathOverlap/Frozen/WalkPinningTwoStepTiltRenewalComparison.lean) · theorem
- [`LeanPractice.PathOverlap.renewal_count_laplace_transform_decay`](../Drafts/PathOverlap/Frozen/RenewalCountLaplaceTransformDecay.lean) · theorem
- [`LeanPractice.PathOverlap.walk_pinning_renewal_constrained_fractional_moments_time_window_decay`](../Drafts/PathOverlap/Frozen/WalkPinningFractionalMomentTimeWindow.lean) · theorem
- [`LeanPractice.PathOverlap.normalized_partition_one_add_moment_le_walk_pinning_moment`](../Drafts/PathOverlap/Frozen/PolymerWalkPinningMomentComparison.lean) · theorem
- [`LeanPractice.PathOverlap.normalized_free_energy_neg_for_small_temperature_of_dimension_le_two`](../Drafts/PathOverlap/Frozen/LowDimensionalSmallTemperature.lean) · theorem
- [`LeanPractice.PathOverlap.normalized_free_energy_le_of_temperature_le`](../Drafts/PathOverlap/Frozen/NormalizedFreeEnergyMonotonicity.lean) · theorem
- [`LeanPractice.PathOverlap.finiteEnvironmentTiltDensity`](../LeanPractice/PathOverlap/Frozen/LowTemperature/FiniteEnvironmentTiltDensity.lean) · definition
- [`LeanPractice.PathOverlap.arbitrarily_large_endpoint_tail_of_strong_disorder`](../Drafts/PathOverlap/Frozen/StrongDisorderEndpointTail.lean) · theorem
- [`LeanPractice.PathOverlap.endpoint_max_tail_restart`](../Drafts/PathOverlap/Frozen/EndpointMaximumRestart.lean) · theorem
- [`LeanPractice.PathOverlap.short_block_tail_of_strong_disorder`](../Drafts/PathOverlap/Frozen/StrongDisorderShortBlockTail.lean) · theorem
- [`LeanPractice.PathOverlap.small_conditional_overlap_probability_polynomial_bound_of_path_observable`](../Drafts/PathOverlap/Frozen/ObservableConditionalOverlap.lean) · theorem
- [`LeanPractice.PathOverlap.sizeBiasedDisorderMeasure`](../LeanPractice/PathOverlap/Frozen/StrongDisorder/SizeBiasedDisorderMeasure.lean) · definition
- [`LeanPractice.PathOverlap.sizeBiasedDisorderMeasure_spec`](../Drafts/PathOverlap/Frozen/SizeBiasedDisorderMeasureSpec.lean) · theorem
- [`LeanPractice.PathOverlap.sizeBiasedPathDisorderMeasure`](../LeanPractice/PathOverlap/Frozen/StrongDisorder/SizeBiasedPathDisorderMeasure.lean) · definition
- [`LeanPractice.PathOverlap.sizeBiasedPathDisorderMeasure_map_snd`](../Drafts/PathOverlap/Frozen/SizeBiasedPathDisorderMarginal.lean) · theorem
- [`LeanPractice.PathOverlap.sizeBiasedPathDisorderMeasure_spec`](../Drafts/PathOverlap/Frozen/SizeBiasedPathDisorderSpec.lean) · theorem
- [`LeanPractice.PathOverlap.coarseLatticeCell`](../LeanPractice/PathOverlap/Frozen/LowTemperature/CoarseLatticeCell.lean) · definition
- [`LeanPractice.PathOverlap.normalizedCoarsePartitionFunction`](../LeanPractice/PathOverlap/Frozen/LowTemperature/NormalizedCoarsePartitionFunction.lean) · definition
- [`LeanPractice.PathOverlap.coarseSpaceTimeBlock`](../LeanPractice/PathOverlap/Frozen/LowTemperature/CoarseSpaceTimeBlock.lean) · definition
- [`LeanPractice.PathOverlap.coarsePairCoefficient`](../LeanPractice/PathOverlap/Frozen/LowTemperature/CoarsePairCoefficient.lean) · definition
- [`LeanPractice.PathOverlap.coarse_pair_coefficient_block_bounds`](../Drafts/PathOverlap/Frozen/CoarsePairCoefficientBlockBounds.lean) · theorem
- [`LeanPractice.PathOverlap.coarse_block_quadratic_original_moments`](../Drafts/PathOverlap/Frozen/OriginalBlockQuadraticMoments.lean) · theorem
- [`LeanPractice.PathOverlap.exists_near_zero_coarse_block_quadratic_tilted_moments`](../Drafts/PathOverlap/Frozen/TiltedBlockQuadraticMoments.lean) · theorem
- [`LeanPractice.PathOverlap.coarseBlockPenalty`](../LeanPractice/PathOverlap/Frozen/LowTemperature/CoarseBlockPenalty.lean) · definition
- [`LeanPractice.PathOverlap.coarseBlockPenalty_original_cost`](../Drafts/PathOverlap/Frozen/OriginalBlockPenaltyCost.lean) · theorem
- [`LeanPractice.PathOverlap.coarseBlockPenalty_tilted_expectation`](../Drafts/PathOverlap/Frozen/TiltedBlockPenaltyExpectation.lean) · theorem
- [`LeanPractice.PathOverlap.coarseTimePairSum`](../LeanPractice/PathOverlap/Frozen/LowTemperature/CoarseTimePairSum.lean) · definition
- [`LeanPractice.PathOverlap.coarseWalkPairSum`](../LeanPractice/PathOverlap/Frozen/LowTemperature/CoarseWalkPairSum.lean) · definition
- [`LeanPractice.PathOverlap.coarse_pair_sum_bounds`](../Drafts/PathOverlap/Frozen/CoarsePairSumBounds.lean) · theorem
- [`LeanPractice.PathOverlap.coarse_walk_pair_sum_probability`](../Drafts/PathOverlap/Frozen/CoarseWalkPairSumProbability.lean) · theorem
- [`LeanPractice.PathOverlap.coarseVisitedBlockSites`](../LeanPractice/PathOverlap/Frozen/LowTemperature/CoarseVisitedBlockSites.lean) · definition
- [`LeanPractice.PathOverlap.coarse_visited_pair_sum`](../Drafts/PathOverlap/Frozen/CoarseVisitedPairSum.lean) · theorem
- [`LeanPractice.PathOverlap.walk_maximal_displacement_le`](../Drafts/PathOverlap/Frozen/WalkMaximalDisplacement.lean) · theorem
- [`LeanPractice.PathOverlap.coarse_visited_pair_sum_probability`](../Drafts/PathOverlap/Frozen/CoarseVisitedPairSumProbability.lean) · theorem
- [`LeanPractice.PathOverlap.exists_near_zero_coarse_block_penalty_walk_average`](../Drafts/PathOverlap/Frozen/CoarseBlockPenaltyWalkAverage.lean) · theorem
- [`LeanPractice.PathOverlap.exists_favorite_path_enlargement`](../Drafts/PathOverlap/Frozen/FavoritePathEnlargement.lean) · theorem
- [`LeanPractice.PathOverlap.exists_favorite_paths`](../Drafts/PathOverlap/Frozen/FavoritePaths.lean) · theorem
- [`LeanPractice.PathOverlap.WeakDisorder`](../LeanPractice/PathOverlap/Frozen/Revised/WeakDisorder.lean) · definition
- [`LeanPractice.PathOverlap.criticalInverseTemperature`](../LeanPractice/PathOverlap/Frozen/Revised/CriticalInverseTemperature.lean) · definition
- [`LeanPractice.PathOverlap.disorder_phases_at_admissible_temperatures`](../Drafts/PathOverlap/Frozen/DisorderPhasesAtAdmissibleTemperatures.lean) · theorem
- [`LeanPractice.PathOverlap.weak_disorder_at_critical_inverse_temperature`](../Drafts/PathOverlap/Frozen/WeakDisorderAtCriticalInverseTemperature.lean) · theorem
- [`LeanPractice.PathOverlap.lintegral_partitionFunction_and_annealedFreeEnergy`](../Drafts/PathOverlap/Frozen/AnnealedExpectation.lean) · theorem
- [`LeanPractice.PathOverlap.polymerVisitProbability_conditional_site_law`](../Drafts/PathOverlap/Frozen/PolymerVisitProbabilityConditionalSiteLaw.lean) · theorem
- [`LeanPractice.PathOverlap.tendsto_single_site_disorder_density`](../Drafts/PathOverlap/Frozen/TendstoSingleSiteDisorderDensity.lean) · theorem
- [`LeanPractice.PathOverlap.small_conditional_overlap_probability_polynomial_bound_of_integrable_path_observable`](../Drafts/PathOverlap/Frozen/ObservableConditionalOverlapLocal.lean) · theorem
- [`LeanPractice.PathOverlap.full_path_overlap`](../Drafts/PathOverlap/Frozen/FullPathOverlap.lean) · theorem
- [`LeanPractice.PathOverlap.neg_normalized_free_energy_le_overlap_average_of_neg`](../Drafts/PathOverlap/Frozen/NegativeGapOverlapAverage.lean) · theorem
- [`LeanPractice.PathOverlap.neg_normalized_free_energy_le_overlap_average_of_double_moment`](../Drafts/PathOverlap/Frozen/DoubleMomentOverlapAverage.lean) · theorem
- [`LeanPractice.PathOverlap.bounded_disorder_free_energy_comparison_and_right_derivative`](../Drafts/PathOverlap/Frozen/BoundedDisorderFreeEnergyComparison.lean) · theorem
- [`LeanPractice.PathOverlap.rescaledWalkPath`](../LeanPractice/PathOverlap/Frozen/Revised/RescaledWalkPath.lean) · definition
- [`LeanPractice.PathOverlap.rescaledPolymerPathLaw`](../LeanPractice/PathOverlap/Frozen/Revised/RescaledPolymerPathLaw.lean) · definition
- [`LeanPractice.PathOverlap.scaling_limit_has_atomic_marginals`](../Drafts/PathOverlap/Frozen/ScalingLimit.lean) · theorem
- [`LeanPractice.PathOverlap.expected_max_interval_log_ratio_error_le`](../Drafts/PathOverlap/Frozen/IntervalMaximum.lean) · theorem
- [`LeanPractice.PathOverlap.weighted_sum_log_loss_le_truncated_quadratic`](../Drafts/PathOverlap/Frozen/WeightedSumLogLoss.lean) · theorem
- [`LeanPractice.PathOverlap.restored_layer_cost_and_log_loss_le_response`](../Drafts/PathOverlap/Frozen/RestoredLayerResponse.lean) · theorem
- [`LeanPractice.PathOverlap.quantitative_free_energy_derivative_gap_and_comparison`](../Drafts/PathOverlap/Frozen/QuantitativeFreeEnergyGap.lean) · theorem
- [`LeanPractice.PathOverlap.library_pointToPlanePartitionFunction_eq_partitionFunction`](../Drafts/PathOverlap/Frozen/LibraryPointToPlanePartitionFunctionComparison.lean) · theorem
- [`LeanPractice.PathOverlap.library_pointToPointPartitionFunction_eq_pointToPointPartitionFunction`](../Drafts/PathOverlap/Frozen/LibraryPointToPointPartitionFunctionComparison.lean) · theorem
- [`LeanPractice.PathOverlap.library_normalizedPointToPlanePartitionFunction_eq_normalizedPartitionFunction`](../Drafts/PathOverlap/Frozen/LibraryNormalizedPointToPlanePartitionFunctionComparison.lean) · theorem
- [`LeanPractice.PathOverlap.library_normalizedPointToPointPartitionFunction_eq_normalizedPointToPointPartitionFunction`](../Drafts/PathOverlap/Frozen/LibraryNormalizedPointToPointPartitionFunctionComparison.lean) · theorem
- [`LeanPractice.PathOverlap.library_collisionProbability_and_collisionGreenFunction_eq`](../Drafts/PathOverlap/Frozen/LibraryCollisionGreenFunctionComparison.lean) · theorem
- [`LeanPractice.PathOverlap.library_normalizedDisorderWeightVariance_eq`](../Drafts/PathOverlap/Frozen/LibraryNormalizedDisorderWeightVarianceComparison.lean) · theorem

<a id="supplement"></a>

## Supplementary comparisons

The same import gives three more theorems. They compare visit probability, expected interval overlap and conditional overlap across the two projects. They are supplementary checks of the representations.

- [`LeanPractice.PathOverlap.Internal.LibraryComparison.library_polymerVisitProbability_eq`](../Drafts/PathOverlap/Frozen/OverlapComparisons/P1.lean) · theorem
- [`LeanPractice.PathOverlap.Internal.LibraryComparison.library_expectedIntervalOverlap_eq`](../Drafts/PathOverlap/Frozen/OverlapComparisons/P2.lean) · theorem
- [`LeanPractice.PathOverlap.Internal.LibraryComparison.library_conditionalOverlap_eq`](../Drafts/PathOverlap/Frozen/OverlapComparisons/P3.lean) · theorem
