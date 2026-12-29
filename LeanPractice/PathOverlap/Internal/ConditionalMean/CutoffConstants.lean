module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Positive tilt and cutoff choices for the final lower-tail estimate. -/

namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

/-- Choose the tilt first, then a positive mean cutoff, with fixed exponential
factor and an arbitrarily small final probability bound. -/
theorem exists_mean_cutoff_constants (C ε ζ : ℝ) (hC : 0 < C)
    (hε : 0 < ε) (hζ : 0 < ζ) :
    ∃ θ u : ℝ, 0 < θ ∧ 0 < u ∧ 2 * u * θ = 1 ∧
      Real.exp 1 * (C / (ε * θ)) ≤ ζ := by
  let θ : ℝ := 1 + Real.exp 1 * C / (ε * ζ)
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  let u : ℝ := 1 / (2 * θ)
  have hu : 0 < u := by dsimp only [u]; positivity
  refine ⟨θ, u, hθ, hu, ?_, ?_⟩
  · dsimp only [u]
    field_simp [hθ.ne']
  · have hidentity : (ε * ζ) * θ = ε * ζ + Real.exp 1 * C := by
      dsimp only [θ]
      field_simp [hε.ne', hζ.ne']
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (mul_pos hε hθ)).mpr
    have hpositive : 0 ≤ ε * ζ := (mul_pos hε hζ).le
    nlinarith only [hidentity, hpositive]

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
