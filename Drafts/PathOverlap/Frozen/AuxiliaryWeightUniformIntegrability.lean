-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.AuxiliaryDefinitions
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Drafts.PathOverlap.Providers.AuxiliaryWeightUniformIntegrability

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology

namespace LeanPractice.PathOverlap
public section

theorem uniformIntegrable_auxiliaryNormalizedWeight : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) (τ : ℝ)
    (_hτ : 0 < τ) (_hτβ : τ < β.val),
    UniformIntegrable
      (fun t : Set.Icc (-τ) τ => fun x : ℝ =>
        auxiliaryNormalizedWeight ν β (t : ℝ) x)
      (1 : ℝ≥0∞) ν
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.uniformIntegrable_auxiliaryNormalizedWeight
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
