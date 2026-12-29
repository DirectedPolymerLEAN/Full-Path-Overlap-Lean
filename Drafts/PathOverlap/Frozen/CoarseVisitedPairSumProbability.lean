-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseVisitedBlockSites
public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarsePairCoefficient
public import LeanPractice.PathOverlap.Frozen.Revised.WalkPositionAt

import Drafts.PathOverlap.Providers.CoarseVisitedPairSumProbability

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap
public section

theorem coarse_visited_pair_sum_probability : (
∀ (δ : ℝ) (_hδ : 0 < δ),
  ∃ A : ℝ, ∃ hA : 1 ≤ A, ∃ B : ℝ, ∃ hB : 1 ≤ B,
    ∀ (C₆ C₇ : ℝ) (h₆ : A ≤ C₆) (h₇ : B ≤ C₇)
        (d : ℕ) (hd : 0 < d) (n k : ℕ+) (hn : 1 < n.val) (a x : LatticeSite d)
        (_hx : ∀ j : Fin d, |(x j : ℝ) - (a j : ℝ)| ≤ Real.sqrt (n.val : ℝ)),
      let r := ⌊C₆ * Real.sqrt (n.val : ℝ)⌋₊
      let V := fun p q : ↥(coarseSpaceTimeBlock n k a r) =>
        coarsePairCoefficient n hn C₆ C₇ (zero_lt_one.trans_le (hA.trans h₆))
          (zero_lt_one.trans_le (hB.trans h₇)) p.val q.val
      let S := fun (s : WalkSteps d n.val) (i : ↥(Finset.Icc (1 : ℕ+) n)) =>
        x + walkPositionAt hd s i.val.val (Finset.mem_Icc.mp i.property).2
      let T := fun s => coarseVisitedBlockSites n k a r (S s)
      1 - δ ≤
        (∑ s : WalkSteps d n.val,
          if (∀ i : ↥(Finset.Icc (1 : ℕ+) n), ∀ j : Fin d, |S s i j - a j| ≤ (r : ℤ)) ∧
              Real.sqrt (Real.log (n.val : ℝ)) / (200 * C₆ * C₇) <
                ∑ p ∈ T s, ∑ q ∈ T s, V p q
          then (1 : ℝ) else 0) / (2 * (d : ℝ)) ^ n.val
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.coarse_visited_pair_sum_probability
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
