-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunction
public import DirectedPolymer.RandomEnvironment.NormalizedPointToPointPartitionFunction
public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedPartitionFunction
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedPointToPointPartitionFunction
import LeanPractice.PathOverlap.NormalizedLibraryComparison.PointToPoint

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace LeanPractice.PathOverlap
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
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.library_normalizedPointToPointPartitionFunction_eq_normalizedPointToPointPartitionFunction
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
