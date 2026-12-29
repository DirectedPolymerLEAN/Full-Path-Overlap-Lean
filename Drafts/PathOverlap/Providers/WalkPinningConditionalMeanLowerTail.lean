module

public import LeanPractice.PathOverlap.Internal.ConditionalMean.MeanLowerTail

open scoped BigOperators Classical Topology
namespace LeanPractice.PathOverlap.Providers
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
              then 1 else 0) ≤ ζ := by
  exact LeanPractice.PathOverlap.Internal.ConditionalMean.conditional_mean_lower_tail ε ζ hε hζ

end
end LeanPractice.PathOverlap.Providers
