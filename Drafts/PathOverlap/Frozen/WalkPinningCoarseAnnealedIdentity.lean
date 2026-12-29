-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalBlockProbability
public import LeanPractice.PathOverlap.Frozen.WalkPinning.CoarsePartitionFunction
import Drafts.PathOverlap.Providers.WalkPinningCoarseAnnealedIdentity

open scoped BigOperators Classical Topology
namespace LeanPractice.PathOverlap
public section

theorem walk_pinning_coarse_partition_annealed_identity : (
∀ (d : ℕ) (hd : 0 < d) (hd3 : 3 ≤ d) (N : ℕ) (L : ℕ+) (I : Finset ℕ+),
  (∑ s : WalkSteps d N, walkPinningCoarsePartitionFunction hd hd3 1 L s I) /
    (2 * (d : ℝ)) ^ N = walkPinningRenewalBlockProbability hd hd3 N L I
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Providers.walk_pinning_coarse_partition_annealed_identity
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
