-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Drafts.PathOverlap.Providers.WalkPinningTwoStepTiltRenewalComparison
public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltRenewalKernel
public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltExpectation
public import LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalConstrainedPartitionFunction
public import LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalCountLaplaceTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators Classical ENNReal
open Filter
namespace LeanPractice.PathOverlap
public section

theorem walk_pinning_two_step_tilt_renewal_comparison :
    ∀ {d : ℕ} (hd : 0 < d) (hd4 : 4 ≤ d),
    ∃ (K : PMF ℕ+) (b : ℝ), 0 < b ∧
      Tendsto
        (fun n : ℕ+ => (K n).toReal * Real.rpow (n : ℝ) ((d : ℝ) / 2))
        atTop (nhds b) ∧
      ∃ c : ℝ, 0 < c ∧
        ∃ δ : ℝ, 0 < δ ∧
          ∀ (t : ℝ) (ht : 0 < t) (htd : t < (2 * (d : ℝ))⁻¹),
            t < δ →
              (∀ (i : ℕ) (n : ℕ+),
                (∑' r : ℕ+, if n ≤ r then
                  walkPinningTwoStepTiltRenewalKernel hd
                    (Nat.le_trans (Nat.le_succ 3) hd4) t ht.le htd
                    i (i + (r : ℕ)) (Nat.lt_add_of_pos_right r.pos)
                  else 0) ≤
                ∑' r : ℕ+, if n ≤ r then (K r).toReal else 0) ∧
              ∀ (N : ℕ), 0 < N →
                walkPinningTwoStepTiltExpectation hd t ht.le htd
                  (fun s : WalkSteps d N =>
                    walkPinningRenewalConstrainedPartitionFunction hd
                      (Nat.le_trans (Nat.le_succ 3) hd4) (1 + t ^ 2) s) ≤
                  renewalCountLaplaceTransform K (c * t) N :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Providers.walk_pinning_two_step_tilt_renewal_comparison
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
