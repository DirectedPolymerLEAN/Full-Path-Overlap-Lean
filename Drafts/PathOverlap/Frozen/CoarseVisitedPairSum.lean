-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseVisitedBlockSites
public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarsePairCoefficient
public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseWalkPairSum

import Drafts.PathOverlap.Providers.CoarseVisitedPairSum

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap
public section

theorem coarse_visited_pair_sum : (
∀ (d : ℕ) (n k : ℕ+) (a : LatticeSite d) (r : ℕ)
    (S : ↥(Finset.Icc (1 : ℕ+) n) → LatticeSite d),
  let B := coarseSpaceTimeBlock n k a r
  let T := coarseVisitedBlockSites n k a r S
  Set.InjOn (fun p : ↥B => p.val.1) (T : Set ↥B) ∧
    ∀ (hn : 1 < n.val) (C₆ C₇ : ℝ) (h₆ : 0 < C₆) (h₇ : 0 < C₇),
      (∀ i : ↥(Finset.Icc (1 : ℕ+) n), ∀ j : Fin d, |S i j - a j| ≤ (r : ℤ)) →
      let V := fun p q : ↥B => coarsePairCoefficient n hn C₆ C₇ h₆ h₇ p.val q.val
      (∑ p ∈ T, ∑ q ∈ T, V p q) = coarseWalkPairSum n hn C₇ h₇.le S / (100 * C₆ * C₇)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.coarse_visited_pair_sum
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
