module

public import LeanPractice.PathOverlap.Internal.AuxiliaryOneSite
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith

/-! Direct comparison of bounded perturbations, without differentiation in temperature. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem exp_add_boundedDisorderObservable_le (a t s x : ℝ) :
    Real.exp (a + t * boundedDisorderObservable x) ≤
      Real.exp |t - s| * Real.exp (a + s * boundedDisorderObservable x) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_boundedDisorderObservable_le_abs (t - s) x
  rw [sub_mul] at h
  linarith only [h]

theorem auxiliaryAnnealedFreeEnergy_sub_le_abs
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (t s : ℝ) :
    auxiliaryAnnealedFreeEnergy ν β t - auxiliaryAnnealedFreeEnergy ν β s ≤ |t - s| := by
  have he : (∫ x, Real.exp (β.val * x + t * boundedDisorderObservable x) ∂ν) ≤
      Real.exp |t - s| *
        (∫ x, Real.exp (β.val * x + s * boundedDisorderObservable x) ∂ν) := by
    rw [← integral_const_mul]
    exact integral_mono (integrable_auxiliary_exponential ν β t)
      ((integrable_auxiliary_exponential ν β s).const_mul _)
      (fun x => exp_add_boundedDisorderObservable_le (β.val * x) t s x)
  have hlog := Real.log_le_log (integral_auxiliary_exponential_pos ν β t) he
  rw [Real.log_mul (Real.exp_pos _).ne'
    (integral_auxiliary_exponential_pos ν β s).ne', Real.log_exp] at hlog
  change auxiliaryAnnealedFreeEnergy ν β t ≤ |t - s| + auxiliaryAnnealedFreeEnergy ν β s at hlog
  linarith only [hlog]

theorem abs_auxiliaryAnnealedFreeEnergy_sub_le
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (t s : ℝ) :
    |auxiliaryAnnealedFreeEnergy ν β t - auxiliaryAnnealedFreeEnergy ν β s| ≤ |t - s| := by
  have hts := auxiliaryAnnealedFreeEnergy_sub_le_abs ν β t s
  have hst := auxiliaryAnnealedFreeEnergy_sub_le_abs ν β s t
  rw [abs_sub_comm s t] at hst
  exact abs_le.mpr ⟨by linarith only [hst], hts⟩

theorem lipschitzWith_auxiliaryAnnealedFreeEnergy
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) :
    LipschitzWith 1 (auxiliaryAnnealedFreeEnergy ν β) := by
  apply LipschitzWith.of_dist_le_mul
  intro t s
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    abs_auxiliaryAnnealedFreeEnergy_sub_le ν β t s

theorem log_auxiliaryNormalizedWeight
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (t x : ℝ) :
    Real.log (auxiliaryNormalizedWeight ν β t x) =
      β.val * x + t * boundedDisorderObservable x - auxiliaryAnnealedFreeEnergy ν β t :=
  Real.log_exp _

theorem abs_log_auxiliaryNormalizedWeight_sub_zero_le
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (τ t x : ℝ) (ht : t ∈ Set.Icc (-τ) τ) :
    |Real.log (auxiliaryNormalizedWeight ν β t x) -
      Real.log (auxiliaryNormalizedWeight ν β 0 x)| ≤ 2 * τ := by
  have htau : |t| ≤ τ := abs_le.mpr ht
  have hLam : |auxiliaryAnnealedFreeEnergy ν β t -
      auxiliaryAnnealedFreeEnergy ν β 0| ≤ τ := by
    exact (abs_auxiliaryAnnealedFreeEnergy_sub_le ν β t 0).trans
      (by simpa only [sub_zero] using htau)
  have hh : |t * boundedDisorderObservable x| ≤ τ := by
    calc
      _ = |t| * |boundedDisorderObservable x| := abs_mul _ _
      _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left (abs_boundedDisorderObservable_le_one x) (abs_nonneg t)
      _ = |t| := mul_one _
      _ ≤ τ := htau
  rw [log_auxiliaryNormalizedWeight, log_auxiliaryNormalizedWeight]
  simp only [zero_mul, add_zero]
  have hh' := abs_le.mp hh
  have hLam' := abs_le.mp hLam
  exact abs_le.mpr ⟨by linarith only [hh'.1, hLam'.2],
    by linarith only [hh'.2, hLam'.1]⟩

theorem auxiliaryNormalizedWeight_lower
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (τ t x : ℝ) (ht : t ∈ Set.Icc (-τ) τ) :
    Real.exp (-2 * τ) * auxiliaryNormalizedWeight ν β 0 x ≤
      auxiliaryNormalizedWeight ν β t x := by
  have h := (abs_le.mp (abs_log_auxiliaryNormalizedWeight_sub_zero_le ν β τ t x ht)).1
  rw [log_auxiliaryNormalizedWeight, log_auxiliaryNormalizedWeight] at h
  simp only [zero_mul, add_zero] at h
  change Real.exp (-2 * τ) * Real.exp (β.val * x + 0 * boundedDisorderObservable x -
    auxiliaryAnnealedFreeEnergy ν β 0) ≤ Real.exp _
  simp only [zero_mul, add_zero]
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [h])

theorem auxiliaryNormalizedWeight_upper
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (τ t x : ℝ) (ht : t ∈ Set.Icc (-τ) τ) :
    auxiliaryNormalizedWeight ν β t x ≤
      Real.exp (2 * τ) * auxiliaryNormalizedWeight ν β 0 x := by
  have h := (abs_le.mp (abs_log_auxiliaryNormalizedWeight_sub_zero_le ν β τ t x ht)).2
  rw [log_auxiliaryNormalizedWeight, log_auxiliaryNormalizedWeight] at h
  simp only [zero_mul, add_zero] at h
  change Real.exp _ ≤ Real.exp (2 * τ) * Real.exp
    (β.val * x + 0 * boundedDisorderObservable x - auxiliaryAnnealedFreeEnergy ν β 0)
  simp only [zero_mul, add_zero]
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [h])

theorem negative_log_auxiliaryNormalizedWeight_le
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (τ : ℝ) (hτ : 0 ≤ τ) (t x : ℝ) (ht : t ∈ Set.Icc (-τ) τ) :
    max (-Real.log (auxiliaryNormalizedWeight ν β t x)) 0 ≤
      β.val * |x| + |auxiliaryAnnealedFreeEnergy ν β 0| + 2 * τ := by
  have htau : |t| ≤ τ := abs_le.mpr ht
  have hLam : auxiliaryAnnealedFreeEnergy ν β t ≤
      |auxiliaryAnnealedFreeEnergy ν β 0| + τ := by
    have h := auxiliaryAnnealedFreeEnergy_sub_le_abs ν β t 0
    simp only [sub_zero] at h
    have h0 := le_abs_self (auxiliaryAnnealedFreeEnergy ν β 0)
    linarith only [h, htau, h0]
  have hh : -(t * boundedDisorderObservable x) ≤ τ := by
    have h := mul_boundedDisorderObservable_le_abs (-t) x
    rw [neg_mul, abs_neg] at h
    exact h.trans htau
  have hx := mul_le_mul_of_nonneg_left (neg_le_abs x) β.property.1.le
  rw [mul_neg] at hx
  apply max_le
  · rw [log_auxiliaryNormalizedWeight]
    linarith only [hx, hh, hLam]
  · exact add_nonneg (add_nonneg (mul_nonneg β.property.1.le (abs_nonneg x))
      (abs_nonneg _)) (mul_nonneg (by norm_num) hτ)

end
end LeanPractice.PathOverlap.Internal
