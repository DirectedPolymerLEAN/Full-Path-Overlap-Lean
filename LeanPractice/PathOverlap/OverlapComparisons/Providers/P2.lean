module

public import LeanPractice.PathOverlap.OverlapComparisons.Proofs.Comparison

set_option autoImplicit false
open scoped ENNReal NNReal Classical BigOperators
namespace LeanPractice.PathOverlap.Internal.LibraryComparison.Internal.OverlapComparisons.Providers
public section

theorem P2 : (
∀ {d : ℕ+} (β : ℝ≥0) (ω : ℕ+ × DirectedPolymer.LatticeSite d → ℝ) (N : ℕ),
  let p := DirectedPolymer.simpleSymmetricStepDistribution d
  let w := DirectedPolymer.gibbsFactor (β : ℝ) ω
  ∃ hf : DirectedPolymer.pointToPlanePartitionFunction p w 0 N (Nat.zero_le N) 0 ≠ ∞,
    ∀ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N),
      DirectedPolymer.expectedIntervalOverlap p w 0 N (Nat.zero_le N) 0 hf
        a b (Nat.zero_le a) hab hb =
      LeanPractice.PathOverlap.expectedIntervalOverlap d.property β ω a b ha hab hb
) := @LeanPractice.PathOverlap.Internal.LibraryComparison.Internal.OverlapComparisons.Proofs.P2

end
end LeanPractice.PathOverlap.Internal.LibraryComparison.Internal.OverlapComparisons.Providers
