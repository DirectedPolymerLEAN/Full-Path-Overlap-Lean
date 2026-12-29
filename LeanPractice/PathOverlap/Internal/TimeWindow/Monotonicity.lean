module

public import LeanPractice.PathOverlap.Internal.RenewalComparison.Count
public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltExpectation
public import LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalConstrainedPartitionFunction
import LeanPractice.PathOverlap.WalkPinningTwoStepTiltLaws
import LeanPractice.PathOverlap.WalkPinningCoarseGraining

/-! The count penalty is antitone, and the actual tilted constrained average is
nonnegative. The finite weighted-sum argument is the same one already used by the
private helper in `Internal/TwoStepTilt/RenewalNormalization`. -/

open scoped BigOperators Classical
open MeasureTheory
namespace LeanPractice.PathOverlap.Internal.TimeWindow
public section

theorem count_transform_antitone_penalty (K : PMF ℕ+) (N : ℕ) :
    Antitone (fun a : ℝ => renewalCountLaplaceTransform K a N) := by
  let : MeasurableSpace ℕ+ := ⊤
  intro a b hab
  unfold renewalCountLaplaceTransform
  apply integral_mono (RenewalComparison.renewal_count_penalty_integrable K b N)
    (RenewalComparison.renewal_count_penalty_integrable K a N)
  intro r
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hab) (Nat.cast_nonneg _))

theorem tilted_constrained_nonneg {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ walkPinningTwoStepTiltExpectation hd t ht0 htd
      (fun s : WalkSteps d N => walkPinningRenewalConstrainedPartitionFunction hd hd3 z s) := by
  unfold walkPinningTwoStepTiltExpectation
  apply div_nonneg
  · exact Finset.sum_nonneg (fun s _ =>
      mul_nonneg (twoStepTiltDensity_pos hd t ht0 htd s).le
        (walkPinningRenewalConstrainedPartitionFunction_nonneg hd hd3 hz s))
  · positivity

end
end LeanPractice.PathOverlap.Internal.TimeWindow
