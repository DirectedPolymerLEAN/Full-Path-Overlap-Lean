module

public import LeanPractice.PathOverlap.Internal.RenewalDecay.Decay

open Filter
namespace LeanPractice.PathOverlap.Providers
public section

theorem renewal_count_laplace_transform_decay
    (K : PMF ℕ+) (p b : ℝ) (hp : 2 ≤ p) (hb : 0 < b)
    (hK : Tendsto
      (fun n : ℕ+ => (K n).toReal * Real.rpow (n : ℝ) p)
      atTop (nhds b))
    (c δ₁ δ₂ : ℝ) (hc : 0 < c)
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂ : δ₂ < 1) :
    Tendsto
      (fun N : ℕ+ =>
        Real.rpow (N : ℝ) (1 - δ₂) *
          renewalCountLaplaceTransform K
            (c * Real.rpow (N : ℝ) (-δ₁)) (N : ℕ))
      atTop (nhds 0) :=
by
  exact Internal.RenewalDecay.count_laplace_transform_decay
    K p b hp hb hK c δ₁ δ₂ hc hδ₁ hδ₁₂ hδ₂

end
end LeanPractice.PathOverlap.Providers
