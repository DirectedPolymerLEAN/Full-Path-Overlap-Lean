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

theorem uniformIntegrable_auxiliaryNormalizedWeight : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) (τ : ℝ)
    (_hτ : 0 < τ) (_hτβ : τ < β.val),
    UniformIntegrable
      (fun t : Set.Icc (-τ) τ => fun x : ℝ =>
        auxiliaryNormalizedWeight ν β (t : ℝ) x)
      (1 : ℝ≥0∞) ν
) := by
  intro ν _ β τ hτ hτβ
  exact uniformIntegrable_auxiliaryNormalizedWeight_on_Icc ν β τ hτ hτβ

end
end LeanPractice.PathOverlap.Internal
