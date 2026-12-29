-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Drafts.PathOverlap.Providers.WalkPinningTwoStepTiltChangeOfMeasureBound
public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltExpectation
public import LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalConstrainedPartitionFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators Classical ENNReal
open Filter
namespace LeanPractice.PathOverlap
public section

theorem walk_pinning_two_step_tilt_change_of_measure_bound :
    ∀ {d : ℕ} (hd : 0 < d) (hd4 : 4 ≤ d),
    ∀ (γ : ℝ), 0 < γ → γ < 1 →
    ∃ C : ℝ, 0 < C ∧
      ∃ δ : ℝ, 0 < δ ∧
        ∀ (t : ℝ) (ht : 0 < t) (htd : t < (2 * (d : ℝ))⁻¹),
          t < δ →
            ∀ (z : ℝ), 1 < z → ∀ (N : ℕ), 0 < N →
              (∑ s : WalkSteps d N,
                Real.rpow
                  (walkPinningRenewalConstrainedPartitionFunction hd
                    (Nat.le_trans (Nat.le_succ 3) hd4) z s) γ) /
                  (2 * (d : ℝ)) ^ N ≤
                Real.exp (C * (N : ℝ) * t ^ 2) *
                  Real.rpow
                    (walkPinningTwoStepTiltExpectation hd t ht.le htd
                      (fun s : WalkSteps d N =>
                        walkPinningRenewalConstrainedPartitionFunction hd
                          (Nat.le_trans (Nat.le_succ 3) hd4) z s)) γ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Providers.walk_pinning_two_step_tilt_change_of_measure_bound
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
