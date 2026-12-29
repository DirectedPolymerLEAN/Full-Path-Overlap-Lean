-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Drafts.PathOverlap.Providers.RenewalCountLaplaceTransformDecay
public import LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalCountLaplaceTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter
namespace LeanPractice.PathOverlap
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
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Providers.renewal_count_laplace_transform_decay K p b hp hb hK c δ₁ δ₂ hc hδ₁ hδ₁₂ hδ₂
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
