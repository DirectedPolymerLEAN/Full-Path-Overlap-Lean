-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.AuxiliaryDefinitions
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Drafts.PathOverlap.Providers.AuxiliaryWeightNegativeLogSecondMoment

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology

namespace LeanPractice.PathOverlap
public section

theorem auxiliary_normalized_weight_negative_log_second_moment_bound : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (_hsecond : Integrable (fun x : ℝ => x ^ 2) ν)
    (β : AdmissibleTemperature ν) (τ : ℝ)
    (_hτ : 0 < τ) (_hτβ : τ < β.val),
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, t ∈ Set.Icc (-τ) τ →
        Integrable (fun x : ℝ =>
          (max (-Real.log (auxiliaryNormalizedWeight ν β t x)) 0) ^ 2) ν ∧
        (∫ x, (max (-Real.log (auxiliaryNormalizedWeight ν β t x)) 0) ^ 2 ∂ν) ≤ C
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.auxiliary_normalized_weight_negative_log_second_moment_bound
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
