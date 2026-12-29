module

public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedDisorderWeightVariance
public import Drafts.PathOverlap.Frozen.NormalizedDisorderWeightSpec
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith

/-! Scalar moments needed for the finite polymer/pinning comparison. The mean-one
result is the earlier certified paper theorem; the second moment follows from
Mathlib's extended variance criterion. No original disorder moments are assumed. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace LeanPractice.PathOverlap.Internal.PolymerMomentComparison
public section

theorem measurable_weight (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν) :
    Measurable (normalizedDisorderWeight ν β hExp) := by
  change Measurable (fun y : ℝ => Real.exp ((β : ℝ) * y - cgf id ν (β : ℝ)))
  exact ((measurable_id.const_mul _).sub_const _).exp

theorem weight_memLp_two (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (hχ : normalizedDisorderWeightVariance ν β hExp ≠ ∞) :
    MemLp (normalizedDisorderWeight ν β hExp) 2 ν := by
  have hmean := (normalizedDisorderWeight_spec ν β hExp).2.2
  have he : evariance (normalizedDisorderWeight ν β hExp) ν =
      normalizedDisorderWeightVariance ν β hExp := by
    rw [evariance_eq_lintegral_ofReal, hmean]
    rfl
  apply (evariance_lt_top_iff_memLp
    (normalizedDisorderWeight_spec ν β hExp).2.1.aestronglyMeasurable).mp
  rw [he]
  exact lt_top_iff_ne_top.mpr hχ

theorem integral_weight_sq (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (hχ : normalizedDisorderWeightVariance ν β hExp ≠ ∞) :
    (∫ y, normalizedDisorderWeight ν β hExp y ^ 2 ∂ν) =
      1 + (normalizedDisorderWeightVariance ν β hExp).toReal := by
  have hmean := (normalizedDisorderWeight_spec ν β hExp).2.2
  have he : evariance (normalizedDisorderWeight ν β hExp) ν =
      normalizedDisorderWeightVariance ν β hExp := by
    rw [evariance_eq_lintegral_ofReal, hmean]
    rfl
  have hv : variance (normalizedDisorderWeight ν β hExp) ν =
      (normalizedDisorderWeightVariance ν β hExp).toReal := by
    unfold variance
    rw [he]
  rw [variance_eq_sub (weight_memLp_two ν β hExp hχ), hmean, one_pow] at hv
  change (∫ y, normalizedDisorderWeight ν β hExp y ^ 2 ∂ν) = _
  change (∫ y, normalizedDisorderWeight ν β hExp y ^ 2 ∂ν) - 1 = _ at hv
  linarith only [hv]

end
end LeanPractice.PathOverlap.Internal.PolymerMomentComparison
