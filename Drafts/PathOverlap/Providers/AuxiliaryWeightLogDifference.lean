module

public import LeanPractice.PathOverlap.AuxiliaryFiniteVolumeDefinitions
public import LeanPractice.PathOverlap.Internal.FinitePartition
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPractice.PathOverlap.Internal.BoundedDisorderGeometry

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem auxiliary_normalized_weight_log_difference_lower_bound : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) (τ : ℝ)
    (_hτ : 0 < τ) (_hτβ : τ < β.val)
    (t : ℝ) (_ht : t ∈ Set.Icc (-τ) τ)
    (x y : ℝ) (_hxy : y < x),
    (β.val - τ) * (x - y) ≤
        Real.log (auxiliaryNormalizedWeight ν β t x) -
          Real.log (auxiliaryNormalizedWeight ν β t y) ∧
      0 < (β.val - τ) * (x - y)
) := by
  intro ν _ β τ hτ hτβ t ht x y hxy
  exact auxiliary_log_difference_lower_bound ν β τ hτ hτβ t ht x y hxy

end
end LeanPractice.PathOverlap.Internal
