-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import DirectedPolymer.Foundations.PointToPointPartitionFunction
public import DirectedPolymer.Foundations.GibbsFactor
public import LeanPractice.PathOverlap.Frozen.Revised.PointToPointPartitionFunction
import LeanPractice.PathOverlap.LibraryComparison.PointToPoint

set_option autoImplicit false
open scoped ENNReal NNReal Classical
namespace LeanPractice.PathOverlap
public section

theorem library_pointToPointPartitionFunction_eq_pointToPointPartitionFunction : (
∀ {d : ℕ+} (β : ℝ≥0)
    (ω : ℕ+ × DirectedPolymer.LatticeSite d → ℝ) (n : ℕ)
    (y : DirectedPolymer.LatticeSite d),
  DirectedPolymer.pointToPointPartitionFunction
    (DirectedPolymer.simpleSymmetricStepDistribution d)
    (DirectedPolymer.gibbsFactor (β : ℝ) ω) 0 n (Nat.zero_le n) 0 y =
  ENNReal.ofReal (LeanPractice.PathOverlap.pointToPointPartitionFunction d.property β ω n y)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.library_pointToPointPartitionFunction_eq_pointToPointPartitionFunction
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
