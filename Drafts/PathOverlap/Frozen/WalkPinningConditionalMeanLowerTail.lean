-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Drafts.PathOverlap.Providers.WalkPinningConditionalMeanLowerTail
public import LeanPractice.PathOverlap.Frozen.WalkPinning.BlockQuadraticForm
public import LeanPractice.PathOverlap.Frozen.WalkPinning.TiltedExpectation
public import LeanPractice.PathOverlap.Frozen.WalkPinning.ConditionalRenewalExpectation

open scoped BigOperators Classical Topology
namespace LeanPractice.PathOverlap
public section

theorem walk_pinning_conditional_mean_lower_tail (ε ζ : ℝ) (hε : 0 < ε) (hζ : 0 < ζ) :
    ∃ u : ℝ, 0 < u ∧ ∃ L0 : ℕ+, ∀ L : ℕ+, L0 ≤ L →
      ∀ a b : Fin (L.val + 1), ∀ hab : a ≤ b, 1 ≤ a.val →
        ε * (L.val : ℝ) ≤ (b.val : ℝ) - (a.val : ℝ) →
        let F : WalkSteps 3 L.val → ℝ :=
          fun s => walkPinningBlockQuadraticForm (by decide : 0 < 3) L s 1 (by simp)
        walkPinningConditionalRenewalExpectation (by decide : 0 < 3) (by decide : 3 ≤ 3)
          a b hab (fun A hA =>
            if walkPinningTiltedExpectation (by decide : 0 < 3) a A hA F ≤
                u * Real.sqrt (Real.log (L.val : ℝ))
              then 1 else 0) ≤ ζ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Providers.walk_pinning_conditional_mean_lower_tail ε ζ hε hζ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
