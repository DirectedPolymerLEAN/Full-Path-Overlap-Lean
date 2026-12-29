-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import DirectedPolymer.Foundations.PointToPlanePartitionFunction
public import DirectedPolymer.Foundations.GibbsFactor
public import LeanPractice.PathOverlap.Frozen.Revised.PartitionFunction
import LeanPractice.PathOverlap.LibraryComparison.PointToPlane

set_option autoImplicit false
open scoped ENNReal NNReal Classical
namespace LeanPractice.PathOverlap
public section

theorem library_pointToPlanePartitionFunction_eq_partitionFunction : (
∀ {d : ℕ+} (β : ℝ≥0)
    (ω : ℕ+ × DirectedPolymer.LatticeSite d → ℝ) (n : ℕ),
  DirectedPolymer.pointToPlanePartitionFunction
    (DirectedPolymer.simpleSymmetricStepDistribution d)
    (DirectedPolymer.gibbsFactor (β : ℝ) ω) 0 n (Nat.zero_le n) 0 =
  ENNReal.ofReal (LeanPractice.PathOverlap.partitionFunction d.property β ω n)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.library_pointToPlanePartitionFunction_eq_partitionFunction
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
