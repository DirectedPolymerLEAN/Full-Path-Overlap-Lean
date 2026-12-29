-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunction
public import DirectedPolymer.RandomEnvironment.NormalizedPointToPointPartitionFunction
public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedPartitionFunction
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedPointToPointPartitionFunction
import LeanPractice.PathOverlap.NormalizedLibraryComparison.PointToPlane

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace LeanPractice.PathOverlap
public section

theorem library_normalizedPointToPlanePartitionFunction_eq_normalizedPartitionFunction : (
∀ {d : ℕ+} (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun r : ℝ => Real.exp ((β : ℝ) * r)) ν)
  (ω : ℕ+ × DirectedPolymer.LatticeSite d → ℝ) (n : ℕ),
  DirectedPolymer.normalizedPointToPlanePartitionFunction
    (DirectedPolymer.simpleSymmetricStepDistribution d) ν (β : ℝ) hExp
    ω 0 n (Nat.zero_le n) 0 =
  ENNReal.ofReal (LeanPractice.PathOverlap.normalizedPartitionFunction d.property ν β hExp ω n)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.library_normalizedPointToPlanePartitionFunction_eq_normalizedPartitionFunction
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
