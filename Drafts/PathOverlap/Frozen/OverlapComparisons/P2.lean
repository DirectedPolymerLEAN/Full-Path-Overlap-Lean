-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import LeanPractice.PathOverlap.LibraryComparison.PointToPlane
public import LeanPractice.PathOverlap.Frozen.Revised.PolymerVisitProbability
public import LeanPractice.PathOverlap.Frozen.Revised.ExpectedIntervalOverlap
public import LeanPractice.PathOverlap.Frozen.Revised.ConditionalOverlap
public import DirectedPolymer.FiniteVolume.ExpectedIntervalOverlap
public import DirectedPolymer.FiniteVolume.ConditionalOverlap

import LeanPractice.PathOverlap.OverlapComparisons.Providers.P2

set_option autoImplicit false
open scoped ENNReal NNReal Classical
namespace LeanPractice.PathOverlap.Internal.LibraryComparison
public section

theorem library_expectedIntervalOverlap_eq : (
∀ {d : ℕ+} (β : ℝ≥0) (ω : ℕ+ × DirectedPolymer.LatticeSite d → ℝ) (N : ℕ),
  let p := DirectedPolymer.simpleSymmetricStepDistribution d
  let w := DirectedPolymer.gibbsFactor (β : ℝ) ω
  ∃ hf : DirectedPolymer.pointToPlanePartitionFunction p w 0 N (Nat.zero_le N) 0 ≠ ∞,
    ∀ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N),
      DirectedPolymer.expectedIntervalOverlap p w 0 N (Nat.zero_le N) 0 hf
        a b (Nat.zero_le a) hab hb =
      LeanPractice.PathOverlap.expectedIntervalOverlap d.property β ω a b ha hab hb
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.LibraryComparison.Internal.OverlapComparisons.Providers.P2
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap.Internal.LibraryComparison
-- FROZEN_ANCHOR_SUFFIX_END
