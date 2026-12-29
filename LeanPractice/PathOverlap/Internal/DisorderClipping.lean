module

public import LeanPractice.PathOverlap.Internal.ClippedRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Exponential absolute moments control the error from bounding the disorder. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap.Internal

public section

theorem abs_sub_clampDisorder_le_abs (T : ℝ≥0) (x : ℝ) :
    |x - clampDisorder T x| ≤ |x| := by
  by_cases hl : x ≤ -(T : ℝ)
  · have hxT : x ≤ (T : ℝ) := hl.trans (by linarith only [T.coe_nonneg])
    have hx0 : x ≤ 0 := hl.trans (neg_nonpos.mpr T.coe_nonneg)
    simp only [clampDisorder, min_eq_right hxT, max_eq_left hl, sub_neg_eq_add,
      abs_of_nonpos (by linarith only [hl] : x + T ≤ 0), abs_of_nonpos hx0]
    linarith only [T.coe_nonneg]
  by_cases hr : (T : ℝ) ≤ x
  · have hx0 : 0 ≤ x := T.coe_nonneg.trans hr
    simp only [clampDisorder, min_eq_left hr, max_eq_right (by linarith only [T.coe_nonneg] :
      -(T : ℝ) ≤ T), abs_of_nonneg (sub_nonneg.mpr hr), abs_of_nonneg hx0]
    linarith only [T.coe_nonneg]
  have hx : |x| ≤ (T : ℝ) := abs_le.mpr ⟨(not_le.mp hl).le, (not_le.mp hr).le⟩
  rw [clampDisorder_eq T hx, sub_self, abs_zero]
  exact abs_nonneg _

theorem abs_sub_clampDisorder_le_exp (T : ℝ≥0) (a : ℝ) (ha : 0 < a) (x : ℝ) :
    |x - clampDisorder T x| ≤
      (2 / a) * Real.exp (a * |x|) * Real.exp (-(a / 2) * (T : ℝ)) := by
  by_cases hx : |x| ≤ (T : ℝ)
  · rw [clampDisorder_eq T hx, sub_self, abs_zero]
    positivity
  have hTx : (T : ℝ) ≤ |x| := (not_le.mp hx).le
  have ha2 : 0 < a / 2 := half_pos ha
  have hr : |x| ≤ Real.exp ((a / 2) * |x|) / (a / 2) := by
    apply (le_div_iff₀ ha2).2
    calc
      _ = (a / 2) * |x| := mul_comm _ _
      _ ≤ (a / 2) * |x| + 1 := le_add_of_nonneg_right zero_le_one
      _ ≤ _ := Real.add_one_le_exp _
  calc
    _ ≤ |x| := abs_sub_clampDisorder_le_abs T x
    _ ≤ (2 / a) * Real.exp ((a / 2) * |x|) := by
      convert hr using 1
      field_simp
    _ ≤ (2 / a) * (Real.exp (a * |x|) * Real.exp (-(a / 2) * (T : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := mul_nonneg ha2.le (sub_nonneg.mpr hTx)
      nlinarith only [h]
    _ = _ := (mul_assoc _ _ _).symm

theorem integral_abs_sub_clampDisorder_le_exp (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (a : ℝ) (ha : 0 < a) (he : Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (T : ℝ≥0) :
    (∫ x, |x - clampDisorder T x| ∂ν) ≤
      ((2 / a) * ∫ x : ℝ, Real.exp (a * |x|) ∂ν) * Real.exp (-(a / 2) * (T : ℝ)) := by
  have hE : Integrable (fun x : ℝ =>
      (2 / a) * Real.exp (a * |x|) * Real.exp (-(a / 2) * (T : ℝ))) ν :=
    (he.const_mul _).mul_const _
  have hD : Integrable (fun x : ℝ => |x - clampDisorder T x|) ν := by
    have hm : Measurable (fun x : ℝ => |x - clampDisorder T x|) := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply, id_eq] using
        (measurable_id.sub (measurable_clampDisorder T)).norm
    apply hE.mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_abs]
      exact abs_sub_clampDisorder_le_exp T a ha x
  calc
    _ ≤ ∫ x : ℝ, (2 / a) * Real.exp (a * |x|) * Real.exp (-(a / 2) * (T : ℝ)) ∂ν :=
      integral_mono hD hE (abs_sub_clampDisorder_le_exp T a ha)
    _ = _ := by rw [integral_mul_const, integral_const_mul]

theorem measureReal_abs_gt_le_exp (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (a : ℝ) (ha : 0 < a) (he : Integrable (fun x : ℝ => Real.exp (a * |x|)) ν) (T : ℝ) :
    ν.real {x : ℝ | T < |x|} ≤
      (∫ x : ℝ, Real.exp (a * |x|) ∂ν) * Real.exp (-a * T) := by
  calc
    _ ≤ ν.real {x : ℝ | T ≤ |x|} := measureReal_mono (fun x h => (show T < |x| from h).le)
    _ ≤ Real.exp (-a * T) * mgf (fun x : ℝ => |x|) ν a :=
      measure_ge_le_exp_mul_mgf T ha.le he
    _ = _ := mul_comm _ _

end
end LeanPractice.PathOverlap.Internal
