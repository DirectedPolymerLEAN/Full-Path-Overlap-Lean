-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Drafts.PathOverlap.Providers.WalkPinningFractionalMomentTimeWindow
public import LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalConstrainedPartitionFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic

open scoped BigOperators Classical
open Filter
namespace LeanPractice.PathOverlap
public section

theorem walk_pinning_renewal_constrained_fractional_moments_time_window_decay :
    ∀ {d : ℕ} (hd : 0 < d) (hd4 : 4 ≤ d),
      ∀ (ε γ : ℝ),
        0 < ε → ε < 1 / 2 →
        0 < γ → γ < 1 →
        1 - ε < 2 * γ - 1 →
        2 - 2 * γ < γ * (1 / 2 - ε) →
        ∀ η : ℝ, 0 < η →
          ∀ᶠ L : ℕ+ in atTop,
            ∀ N : ℕ,
              Real.rpow (L : ℝ) (1 - ε) ≤ (N : ℝ) →
              N ≤ (L : ℕ) →
              Real.rpow (L : ℝ) (2 - 2 * γ) *
                ((∑ s : WalkSteps d N,
                    Real.rpow
                      (walkPinningRenewalConstrainedPartitionFunction hd
                        (Nat.le_trans (Nat.le_succ 3) hd4)
                        (1 + (L : ℝ)⁻¹) s) γ) /
                  (2 * (d : ℝ)) ^ N) < η :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Providers.walk_pinning_renewal_constrained_fractional_moments_time_window_decay
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
