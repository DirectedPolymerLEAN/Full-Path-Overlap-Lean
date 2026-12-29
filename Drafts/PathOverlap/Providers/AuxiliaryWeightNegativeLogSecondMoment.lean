module

public import LeanPractice.PathOverlap.AuxiliaryDefinitions
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import LeanPractice.PathOverlap.Internal.AuxiliaryWeightUniformity

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology

namespace LeanPractice.PathOverlap.Internal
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
) := by
  intro ν _ hsecond β τ hτ hτβ
  exact negative_log_auxiliaryNormalizedWeight_sq_uniform_bound ν hsecond β τ hτ hτβ

end
end LeanPractice.PathOverlap.Internal
