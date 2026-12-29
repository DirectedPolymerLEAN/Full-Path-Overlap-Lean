module

public import LeanPractice.PathOverlap.CollisionLibraryComparison.Comparison

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace LeanPractice.PathOverlap.Internal.CollisionLibraryComparison
public section

theorem library_normalizedDisorderWeightVariance_eq : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun r : ℝ => Real.exp ((β : ℝ) * r)) ν),
  DirectedPolymer.normalizedDisorderWeightVariance ν (β : ℝ) hExp =
    normalizedDisorderWeightVariance ν β hExp
) := by
  exact LeanPractice.PathOverlap.Internal.CollisionLibraryComparison.variance_comparison

end
end LeanPractice.PathOverlap.Internal.CollisionLibraryComparison
