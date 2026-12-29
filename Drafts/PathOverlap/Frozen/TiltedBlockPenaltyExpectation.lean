-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseBlockPenalty
public import Mathlib.Probability.Moments.Variance

import Drafts.PathOverlap.Providers.TiltedBlockPenaltyExpectation

open MeasureTheory ProbabilityTheory
universe u
namespace LeanPractice.PathOverlap
public section

theorem coarseBlockPenalty_tilted_expectation : (
∀ (Ω : Type u) [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (U : Ω → ℝ) (_hL2 : MemLp U 2 Q) (_hvar : variance U Q ≤ 10)
    (K : ℝ) (_hK : 0 ≤ K),
  let weight := fun z => Real.exp (coarseBlockPenalty K (U z))
  Integrable weight Q ∧ (∫ z, weight z ∂Q) ≤ 1 ∧
    (2 * Real.exp (K ^ 2) ≤ (∫ z, U z ∂Q) →
      Q.real {z | U z ≤ Real.exp (K ^ 2)} ≤ 10 * Real.exp (-2 * K ^ 2) ∧
      (∫ z, weight z ∂Q) ≤ Real.exp (-K) + 10 * Real.exp (-2 * K ^ 2))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.coarseBlockPenalty_tilted_expectation
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
