module

public import LeanPractice.PathOverlap.OverlapComparisons.Proofs.Comparison

set_option autoImplicit false
open scoped ENNReal NNReal Classical BigOperators
namespace LeanPractice.PathOverlap.Internal.LibraryComparison.Internal.OverlapComparisons.Providers
public section

theorem P1 : (
∀ {d : ℕ+} (β : ℝ≥0) (ω : ℕ+ × DirectedPolymer.LatticeSite d → ℝ) (N : ℕ),
  let p := DirectedPolymer.simpleSymmetricStepDistribution d
  let w := DirectedPolymer.gibbsFactor (β : ℝ) ω
  ∃ hf : DirectedPolymer.pointToPlanePartitionFunction p w 0 N (Nat.zero_le N) 0 ≠ ∞,
    ∀ (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N) (y : DirectedPolymer.LatticeSite d),
      DirectedPolymer.polymerVisitProbability p w 0 N (Nat.zero_le N) 0 hf
        ⟨k, Nat.zero_le k, hk.2⟩ y =
      LeanPractice.PathOverlap.polymerVisitProbability d.property β ω k hk y
) := @LeanPractice.PathOverlap.Internal.LibraryComparison.Internal.OverlapComparisons.Proofs.P1

end
end LeanPractice.PathOverlap.Internal.LibraryComparison.Internal.OverlapComparisons.Providers
