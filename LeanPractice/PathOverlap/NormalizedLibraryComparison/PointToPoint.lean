module

public import DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunction
public import DirectedPolymer.RandomEnvironment.NormalizedPointToPointPartitionFunction
public import DirectedPolymer.Foundations.PointToPlanePartitionFunction
public import LeanPractice.PathOverlap.LibraryComparison
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedPartitionFunction
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedPointToPointPartitionFunction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace LeanPractice.PathOverlap.Internal
public section

theorem library_normalizedPointToPointPartitionFunction_eq_normalizedPointToPointPartitionFunction : (
∀ {d : ℕ+} (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun r : ℝ => Real.exp ((β : ℝ) * r)) ν)
  (ω : ℕ+ × DirectedPolymer.LatticeSite d → ℝ) (n : ℕ)
  (y : DirectedPolymer.LatticeSite d),
  DirectedPolymer.normalizedPointToPointPartitionFunction
    (DirectedPolymer.simpleSymmetricStepDistribution d) ν (β : ℝ) hExp
    ω 0 n (Nat.zero_le n) 0 y =
  ENNReal.ofReal (LeanPractice.PathOverlap.normalizedPointToPointPartitionFunction d.property ν β hExp ω n y)
) := by
  intro d ν _ β hExp ω n y
  change ENNReal.ofReal (Real.exp (-(n : ℝ) * cgf id ν (β : ℝ))) *
    DirectedPolymer.pointToPointPartitionFunction (DirectedPolymer.simpleSymmetricStepDistribution d)
      (DirectedPolymer.gibbsFactor (β : ℝ) ω) 0 n (Nat.zero_le n) 0 y = _
  rw [LeanPractice.PathOverlap.library_pointToPointPartitionFunction_eq_pointToPointPartitionFunction]
  exact (ENNReal.ofReal_mul (Real.exp_pos _).le).symm

end
end LeanPractice.PathOverlap.Internal
