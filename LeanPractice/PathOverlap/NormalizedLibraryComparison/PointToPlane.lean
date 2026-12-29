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

theorem library_normalizedPointToPlanePartitionFunction_eq_normalizedPartitionFunction : (
∀ {d : ℕ+} (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun r : ℝ => Real.exp ((β : ℝ) * r)) ν)
  (ω : ℕ+ × DirectedPolymer.LatticeSite d → ℝ) (n : ℕ),
  DirectedPolymer.normalizedPointToPlanePartitionFunction
    (DirectedPolymer.simpleSymmetricStepDistribution d) ν (β : ℝ) hExp
    ω 0 n (Nat.zero_le n) 0 =
  ENNReal.ofReal (LeanPractice.PathOverlap.normalizedPartitionFunction d.property ν β hExp ω n)
) := by
  intro d ν _ β hExp ω n
  change (∑' y, ENNReal.ofReal (Real.exp (-(n : ℝ) * cgf id ν (β : ℝ))) *
    DirectedPolymer.pointToPointPartitionFunction (DirectedPolymer.simpleSymmetricStepDistribution d)
      (DirectedPolymer.gibbsFactor (β : ℝ) ω) 0 n (Nat.zero_le n) 0 y) = _
  rw [ENNReal.tsum_mul_left]
  change ENNReal.ofReal (Real.exp (-(n : ℝ) * cgf id ν (β : ℝ))) *
    DirectedPolymer.pointToPlanePartitionFunction (DirectedPolymer.simpleSymmetricStepDistribution d)
      (DirectedPolymer.gibbsFactor (β : ℝ) ω) 0 n (Nat.zero_le n) 0 = _
  rw [LeanPractice.PathOverlap.library_pointToPlanePartitionFunction_eq_partitionFunction]
  exact (ENNReal.ofReal_mul (Real.exp_pos _).le).symm

end
end LeanPractice.PathOverlap.Internal
