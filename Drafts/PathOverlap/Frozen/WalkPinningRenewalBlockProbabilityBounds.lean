-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalBlockProbability
import Drafts.PathOverlap.Providers.WalkPinningRenewalBlockProbabilityBounds

open scoped BigOperators Classical Topology
namespace LeanPractice.PathOverlap
public section

theorem walk_pinning_renewal_block_probability_bounds : (
∀ (d : ℕ) (hd : 0 < d) (hd3 : 3 ≤ d) (N : ℕ) (L : ℕ+) (I : Finset ℕ+),
  0 ≤ walkPinningRenewalBlockProbability hd hd3 N L I ∧
    walkPinningRenewalBlockProbability hd hd3 N L I ≤ 1
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Providers.walk_pinning_renewal_block_probability_bounds
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
