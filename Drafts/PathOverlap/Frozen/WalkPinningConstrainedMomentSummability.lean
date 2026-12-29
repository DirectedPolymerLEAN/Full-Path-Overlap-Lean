-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.ConstrainedPartitionFunction
public import LeanPractice.PathOverlap.Frozen.Revised.WalkCollisionGreenFunction
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Drafts.PathOverlap.Providers.WalkPinningConstrainedMomentSummability

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace LeanPractice.PathOverlap
public section

theorem walk_pinning_constrained_fractional_moments_summable_at_collision_threshold : (
∀ (d : ℕ) (hd : 0 < d) (_hd3 : 3 ≤ d),
  ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
    Summable (fun N : ℕ+ =>
      (∑ s : WalkSteps d (N : ℕ),
        Real.rpow (walkPinningConstrainedPartitionFunction hd
          (Real.log (1 + (walkCollisionGreenFunction hd).toReal⁻¹)) s) γ) /
        (2 * (d : ℝ)) ^ (N : ℕ))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.walk_pinning_constrained_fractional_moments_summable_at_collision_threshold
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
