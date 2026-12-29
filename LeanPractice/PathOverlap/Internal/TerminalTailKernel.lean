module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic

/-! Scalar tail kernels for a terminal square-root moment estimate. -/
open MeasureTheory Set
open scoped ENNReal NNReal
namespace LeanPractice.PathOverlap.Internal
public section

theorem terminal_rpow_neg_two (t : ℝ) : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
  change t ^ (-(2 : ℕ) : ℝ) = (t ^ 2)⁻¹
  rw [Real.rpow_neg_natCast, zpow_neg, zpow_natCast]

theorem integral_Ioi_div_square (s r : ℝ) (hr : 0 < r) :
    (∫ t : ℝ in Ioi r, s / t ^ 2) = s / r := by
  have heq : (fun t : ℝ => s / t ^ 2) = fun t => s * t ^ (-2 : ℝ) := by
    funext t
    rw [terminal_rpow_neg_two]
    ring
  rw [heq, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hr]
  norm_num [Real.rpow_neg_one, div_eq_mul_inv]

theorem integrableOn_Ioi_div_square (s r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => s / t ^ 2) (Ioi r) := by
  have heq : (fun t : ℝ => s / t ^ 2) = fun t => s * t ^ (-2 : ℝ) := by
    funext t
    rw [terminal_rpow_neg_two]
    ring
  rw [heq]
  exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hr).const_mul s

theorem lintegral_Ioi_ofReal_div_square (s r : ℝ) (hs : 0 ≤ s) (hr : 0 < r) :
    (∫⁻ t : ℝ in Ioi r, ENNReal.ofReal (s / t ^ 2)) = ENNReal.ofReal (s / r) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_div_square s r hr)
    (Filter.Eventually.of_forall fun t => div_nonneg hs (sq_nonneg t)), integral_Ioi_div_square s r hr]

theorem terminal_tail_kernel_le (b t : ℝ) (hb : 0 ≤ b)
    (ht : Real.sqrt (Real.sqrt b) < t) :
    min (b / t ^ 4) 1 ≤ Real.sqrt b / t ^ 2 := by
  have ht0 : 0 < t := (Real.sqrt_nonneg _).trans_lt ht
  have hst : Real.sqrt b ≤ t ^ 2 := by
    have h := Real.sq_sqrt (Real.sqrt_nonneg b)
    nlinarith only [sq_nonneg (t - Real.sqrt (Real.sqrt b)), h, ht, Real.sqrt_nonneg (Real.sqrt b)]
  have hdiv0 : 0 ≤ Real.sqrt b / t ^ 2 := div_nonneg (Real.sqrt_nonneg b) (sq_nonneg t)
  have hdiv1 : Real.sqrt b / t ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos ht0)).mpr hst
  have heq : b / t ^ 4 = (Real.sqrt b / t ^ 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hb]
    ring
  exact (min_le_left _ _).trans (heq.le.trans (by nlinarith only [hdiv0, hdiv1]))

theorem lintegral_terminal_tail_kernel (b : ℝ) (hb : 0 ≤ b) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (min (b / t ^ 4) 1)) ≤
      2 * ENNReal.ofReal (Real.sqrt (Real.sqrt b)) := by
  by_cases hb0 : b = 0
  · simp only [hb0, zero_div, min_eq_left (zero_le_one), ENNReal.ofReal_zero,
      lintegral_zero, Real.sqrt_zero, mul_zero, le_refl]
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  let r := Real.sqrt (Real.sqrt b)
  have hr : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hbpos)
  rw [← Ioc_union_Ioi_eq_Ioi hr.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  have hsmall : (∫⁻ t : ℝ in Ioc 0 r, ENNReal.ofReal (min (b / t ^ 4) 1)) ≤ ENNReal.ofReal r := by
    calc
      _ ≤ ∫⁻ _t : ℝ in Ioc 0 r, (1 : ℝ≥0∞) :=
        lintegral_mono (fun t => (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq ENNReal.ofReal_one)
      _ = ENNReal.ofReal r := by rw [setLIntegral_one, Real.volume_Ioc, sub_zero]
  have hlarge : (∫⁻ t : ℝ in Ioi r, ENNReal.ofReal (min (b / t ^ 4) 1)) ≤ ENNReal.ofReal r := by
    calc
      _ ≤ ∫⁻ t : ℝ in Ioi r, ENNReal.ofReal (Real.sqrt b / t ^ 2) := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro t ht
        exact ENNReal.ofReal_le_ofReal (terminal_tail_kernel_le b t hb ht)
      _ = ENNReal.ofReal (Real.sqrt b / r) := lintegral_Ioi_ofReal_div_square _ _ (Real.sqrt_nonneg _) hr
      _ = ENNReal.ofReal r := by
        congr 1
        apply (div_eq_iff hr.ne').mpr
        simpa only [r, pow_two] using (Real.sq_sqrt (Real.sqrt_nonneg b)).symm
  calc
    _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := add_le_add hsmall hlarge
    _ = 2 * ENNReal.ofReal r := (two_mul _).symm

end
end LeanPractice.PathOverlap.Internal
