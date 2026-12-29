-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Drafts.PathOverlap.Providers.WalkPinningConditionalVarianceBound
public import LeanPractice.PathOverlap.Frozen.WalkPinning.BlockQuadraticForm
public import LeanPractice.PathOverlap.Frozen.WalkPinning.TiltedExpectation
public import LeanPractice.PathOverlap.Frozen.WalkPinning.ConditionalRenewalExpectation

open scoped BigOperators Classical Topology
namespace LeanPractice.PathOverlap
public section

theorem walk_pinning_conditional_variance_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ+, 1 < L.val →
      ∀ a b : Fin (L.val + 1), ∀ hab : a ≤ b, 1 ≤ a.val →
        ε * (L.val : ℝ) ≤ (b.val : ℝ) - (a.val : ℝ) →
        let F : WalkSteps 3 L.val → ℝ :=
          fun s => walkPinningBlockQuadraticForm (by decide : 0 < 3) L s 1 (by simp)
        walkPinningConditionalRenewalExpectation (by decide : 0 < 3) (by decide : 3 ≤ 3)
          a b hab (fun A hA =>
            walkPinningTiltedExpectation (by decide : 0 < 3) a A hA
              (fun s => (F s - walkPinningTiltedExpectation (by decide : 0 < 3) a A hA F) ^ 2)) ≤
          C * Real.rpow (Real.log (L.val : ℝ)) ((3 : ℝ) / 4) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Providers.walk_pinning_conditional_variance_bound
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
