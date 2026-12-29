-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.AuxiliaryDefinitions
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Drafts.PathOverlap.Providers.AuxiliaryWeightSqrtExpectation

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology

namespace LeanPractice.PathOverlap
public section

theorem iInf_integral_sqrt_auxiliaryNormalizedWeight_pos : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) (τ : ℝ)
    (_hτ : 0 < τ) (_hτβ : τ < β.val),
    (∀ t : ℝ, t ∈ Set.Icc (-τ) τ →
      Integrable (fun x : ℝ => Real.sqrt (auxiliaryNormalizedWeight ν β t x)) ν) ∧
    0 < (⨅ t : Set.Icc (-τ) τ,
      ∫ x, Real.sqrt (auxiliaryNormalizedWeight ν β (t : ℝ) x) ∂ν)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.iInf_integral_sqrt_auxiliaryNormalizedWeight_pos
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
