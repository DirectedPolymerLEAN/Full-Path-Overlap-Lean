-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseTimePairSum
public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseWalkPairSum
public import LeanPractice.PathOverlap.Frozen.Revised.WalkPositionAt

import Drafts.PathOverlap.Providers.CoarseWalkPairSumProbability

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap
public section

theorem coarse_walk_pair_sum_probability : (
∀ (δ : ℝ) (_hδ : 0 < δ),
  ∃ C : ℝ, ∃ hC : 1 ≤ C,
    ∀ (C₇ : ℝ) (h₇ : C ≤ C₇) (d : ℕ) (hd : 0 < d)
        (n : ℕ+) (hn : 1 < n.val) (x : LatticeSite d),
      let D := coarseTimePairSum n hn
      let X := fun s : WalkSteps d n.val =>
        coarseWalkPairSum n hn C₇ (zero_le_one.trans (hC.trans h₇))
          (fun i => x + walkPositionAt hd s i.val.val (Finset.mem_Icc.mp i.property).2)
      (1 - δ) * D ≤ (∑ s : WalkSteps d n.val, X s) / (2 * (d : ℝ)) ^ n.val ∧
      1 - 2 * δ ≤
        (∑ s : WalkSteps d n.val, if D / 2 < X s then (1 : ℝ) else 0) /
          (2 * (d : ℝ)) ^ n.val
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.coarse_walk_pair_sum_probability
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
