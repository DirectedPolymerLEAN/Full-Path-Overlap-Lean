module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltRenewalKernel
public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltExpectation
public import LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalConstrainedPartitionFunction
public import LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalCountLaplaceTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import LeanPractice.PathOverlap.Internal.RenewalComparison.ConstrainedComparison
import LeanPractice.PathOverlap.Internal.RenewalComparison.ContactPenalty

/-! Exact approved joint comparison, assembled from actual proved producers. -/

open scoped BigOperators Classical ENNReal
open Filter
namespace LeanPractice.PathOverlap.Providers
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
by
  intro d hd hd4
  let hd3 := Nat.le_trans (Nat.le_succ 3) hd4
  obtain ⟨K, b, hb, hlim, htail⟩ :=
    Internal.RenewalComparison.two_step_tilt_exists_dominating_gap_law hd hd3
  obtain ⟨c, hc, δ, hδ, hcontact⟩ := Internal.twoStepTilt_contact_factor_le hd hd4
  refine ⟨K, b, hb, hlim, c, hc, δ, hδ, ?_⟩
  intro t ht htd htδ
  constructor
  · exact htail t ht.le htd
  · intro N hN
    apply Internal.RenewalComparison.two_step_tilt_constrained_le_count
      hd hd4 t ht htd K (c * t) (mul_nonneg hc.le ht.le) (htail t ht.le htd) _ N hN
    intro i
    simpa only [neg_mul] using (hcontact t ht htd htδ i).2

end
end LeanPractice.PathOverlap.Providers
