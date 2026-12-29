-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseBlockPenalty
public import Mathlib.Probability.Moments.Variance

import Drafts.PathOverlap.Providers.OriginalBlockPenaltyCost

open MeasureTheory ProbabilityTheory
universe u
namespace LeanPractice.PathOverlap
public section

theorem coarseBlockPenalty_original_cost : (
∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → ℝ) (_hL2 : MemLp U 2 P)
    (_hmean : (∫ z, U z ∂P) = 0) (_hvar : variance U P ≤ 1)
    (K t : ℝ) (_hK : 0 ≤ K) (_ht : 0 ≤ t),
  let cost := fun z => Real.exp (-t * coarseBlockPenalty K (U z))
  P.real {z | Real.exp (K ^ 2) ≤ U z} ≤ Real.exp (-2 * K ^ 2) ∧
    Integrable cost P ∧
    (∫ z, cost z ∂P) ≤ 1 + Real.exp (-2 * K ^ 2 + t * K) ∧
    (t ≤ 2 * K → (∫ z, cost z ∂P) ≤ 2)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.coarseBlockPenalty_original_cost
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
