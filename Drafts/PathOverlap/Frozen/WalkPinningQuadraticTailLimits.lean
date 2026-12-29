-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.ChangeEpsilon
public import Mathlib.Topology.Order.LiminfLimsup
import Drafts.PathOverlap.Providers.WalkPinningQuadraticTailLimits

open scoped BigOperators Classical Topology
namespace LeanPractice.PathOverlap
public section

theorem walk_pinning_block_quadratic_iterated_tail_limits : (
∀ (d : ℕ) (hd : 0 < d) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1),
  Filter.Tendsto
    (fun K : ℝ => Filter.limsup
      (fun L : ℕ+ => walkPinningChangeEpsilon hd L K γ hγ hγ1) Filter.atTop)
    Filter.atTop (𝓝 (0 : ℝ)) ∧
  Filter.Tendsto
    (fun K : ℝ => Filter.limsup
      (fun L : ℕ+ =>
        (∑ s : WalkSteps d (L : ℕ),
          if K < walkPinningBlockQuadraticForm hd L s 1 (by simp) then (1 : ℝ) else 0) /
          (2 * (d : ℝ)) ^ (L : ℕ)) Filter.atTop)
    Filter.atTop (𝓝 (0 : ℝ))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Providers.walk_pinning_block_quadratic_iterated_tail_limits
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
