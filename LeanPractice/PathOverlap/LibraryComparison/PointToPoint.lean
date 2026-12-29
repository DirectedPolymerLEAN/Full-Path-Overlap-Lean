module

public import LeanPractice.PathOverlap.LibraryComparison.SimpleSymmetricPartitionFunctions

set_option autoImplicit false
open scoped ENNReal NNReal Classical
namespace LeanPractice.PathOverlap.Internal
public section

theorem library_pointToPointPartitionFunction_eq_pointToPointPartitionFunction : (
∀ {d : ℕ+} (β : ℝ≥0)
    (ω : ℕ+ × DirectedPolymer.LatticeSite d → ℝ) (n : ℕ)
    (y : DirectedPolymer.LatticeSite d),
  DirectedPolymer.pointToPointPartitionFunction
    (DirectedPolymer.simpleSymmetricStepDistribution d)
    (DirectedPolymer.gibbsFactor (β : ℝ) ω) 0 n (Nat.zero_le n) 0 y =
  ENNReal.ofReal (LeanPractice.PathOverlap.pointToPointPartitionFunction d.property β ω n y)
) := by
  exact LibraryComparison.pointToPoint_comparison

end
end LeanPractice.PathOverlap.Internal
