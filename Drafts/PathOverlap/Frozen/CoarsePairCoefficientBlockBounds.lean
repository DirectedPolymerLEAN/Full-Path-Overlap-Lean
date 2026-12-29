-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseSpaceTimeBlock
public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarsePairCoefficient

import Drafts.PathOverlap.Providers.CoarsePairCoefficientBlockBounds

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap
public section

theorem coarse_pair_coefficient_block_bounds : (
∀ (n k : ℕ+) (hn : 1 < n.val) (a : LatticeSite 2) (r : ℕ)
    (C₆ C₇ : ℝ) (h₆ : 1 ≤ C₆) (h₇ : 1 ≤ C₇)
    (_hr : (r : ℝ) ≤ C₆ * Real.sqrt (n.val : ℝ)),
  let B := coarseSpaceTimeBlock n k a r
  let V := fun p q : ↥B => coarsePairCoefficient n hn C₆ C₇
    (zero_lt_one.trans_le h₆) (zero_lt_one.trans_le h₇) p.val q.val
  (∑ p : ↥B, ∑ q : ↥B, (V p q) ^ 2) ≤ 1 / 8 ∧
  ∀ T : Finset ↥B, Set.InjOn (fun q : ↥B => q.val.1) (T : Set ↥B) →
    (∀ p : ↥B, (∑ q ∈ T, V p q) ≤
      Real.sqrt (Real.log (n.val : ℝ)) / (C₆ * C₇ * (n.val : ℝ))) ∧
    (∑ p : ↥B, ∑ q ∈ T, V p q) ≤
      C₇ * (n.val : ℝ) / (C₆ * Real.sqrt (Real.log (n.val : ℝ))) ∧
    (∑ p : ↥B, (∑ q ∈ T, V p q) ^ 2) ≤ 1
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.coarse_pair_coefficient_block_bounds
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
