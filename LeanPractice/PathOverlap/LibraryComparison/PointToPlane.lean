module

public import LeanPractice.PathOverlap.LibraryComparison.SimpleSymmetricPartitionFunctions

set_option autoImplicit false
open scoped ENNReal NNReal Classical
namespace LeanPractice.PathOverlap.Internal
public section

theorem library_pointToPlanePartitionFunction_eq_partitionFunction : (
∀ {d : ℕ+} (β : ℝ≥0)
    (ω : ℕ+ × DirectedPolymer.LatticeSite d → ℝ) (n : ℕ),
  DirectedPolymer.pointToPlanePartitionFunction
    (DirectedPolymer.simpleSymmetricStepDistribution d)
    (DirectedPolymer.gibbsFactor (β : ℝ) ω) 0 n (Nat.zero_le n) 0 =
  ENNReal.ofReal (LeanPractice.PathOverlap.partitionFunction d.property β ω n)
) := by
  exact LibraryComparison.pointToPlane_comparison

end
end LeanPractice.PathOverlap.Internal
