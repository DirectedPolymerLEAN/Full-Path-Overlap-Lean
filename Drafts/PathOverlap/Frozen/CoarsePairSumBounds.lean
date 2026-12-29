-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseTimePairSum
public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseWalkPairSum

import Drafts.PathOverlap.Providers.CoarsePairSumBounds

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap
public section

theorem coarse_pair_sum_bounds : (
∀ (n : ℕ+) (hn : 1 < n.val),
  let D := coarseTimePairSum n hn
  0 < D ∧
    Real.sqrt (Real.log (n.val : ℝ)) ≤ D ∧
    ∀ (d : ℕ) (C₇ : ℝ) (h₇ : 0 ≤ C₇)
        (S : ↥(Finset.Icc (1 : ℕ+) n) → LatticeSite d),
      let X := coarseWalkPairSum n hn C₇ h₇ S
      0 ≤ X ∧ X ≤ D
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.coarse_pair_sum_bounds
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
