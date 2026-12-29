-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.BlockQuadraticForm
import Drafts.PathOverlap.Providers.WalkPinningQuadraticSecondMoment

open scoped BigOperators Classical Topology
namespace LeanPractice.PathOverlap
public section

theorem uniform_walk_pinning_block_quadratic_second_moment : (
∀ (d : ℕ) (hd : 0 < d),
  ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ+,
    (∑ s : WalkSteps d (L : ℕ),
      (walkPinningBlockQuadraticForm hd L s 1 (by simp)) ^ (2 : ℕ)) /
      (2 * (d : ℝ)) ^ (L : ℕ) ≤ C
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Providers.uniform_walk_pinning_block_quadratic_second_moment
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
