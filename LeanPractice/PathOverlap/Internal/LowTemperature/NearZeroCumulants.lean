module

public import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!+# Cumulants near zero for a general environment

These are ordinary analytic support lemmas for the approved low-dimensional
small-temperature proof. They specialize the pinned Mathlib cumulant API to the
paper's absolute exponential moment, mean zero, and second moment one assumptions.
The intended source application is Lacoin, arXiv:0901.0699v3, (3.20)--(3.22)
and (4.43). No Gaussian law is assumed.+-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

theorem integrable_exp_mul_of_integrable_exp_abs (ν : Measure ℝ) {a t : ℝ}
    (ha : Integrable (fun x : ℝ => Real.exp (a * |x|)) ν) (ht : |t| ≤ a) :
    Integrable (fun x : ℝ => Real.exp (t * x)) ν := by
  refine ha.mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  calc
    t * x ≤ |t * x| := le_abs_self _
    _ = |t| * |x| := abs_mul _ _
    _ ≤ a * |x| := mul_le_mul_of_nonneg_right ht (abs_nonneg x)

theorem mem_interior_integrableExpSet_of_integrable_exp_abs (ν : Measure ℝ)
    {a t : ℝ} (ha : Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (ht : |t| < a) :
    t ∈ interior (integrableExpSet id ν) := by
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset ((isOpen_lt continuous_abs continuous_const).mem_nhds ht) ?_
  intro u hu
  exact integrable_exp_mul_of_integrable_exp_abs ν ha hu.le

theorem zero_mem_interior_integrableExpSet (ν : Measure ℝ)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν) :
    0 ∈ interior (integrableExpSet id ν) := by
  obtain ⟨a, ha, hi⟩ := hexp
  exact mem_interior_integrableExpSet_of_integrable_exp_abs ν hi
    (by simpa only [abs_zero] using ha)

theorem deriv_cgf_zero_of_mean_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x : ℝ, x ∂ν) = 0)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν) :
    deriv (cgf id ν) 0 = 0 := by
  rw [deriv_cgf_zero (zero_mem_interior_integrableExpSet ν hexp)]
  change (∫ x : ℝ, x ∂ν) / ν.real univ = 0
  rw [hmean, zero_div]

theorem iteratedDeriv_two_cgf_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x : ℝ, x ∂ν) = 0)
    (hsecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν) :
    iteratedDeriv 2 (cgf id ν) 0 = 1 := by
  rw [iteratedDeriv_two_cgf (zero_mem_interior_integrableExpSet ν hexp),
    deriv_cgf_zero_of_mean_zero ν hmean hexp, mgf_zero]
  simpa only [id_eq, zero_mul, Real.exp_zero, mul_one, div_one, zero_pow (by decide : 2 ≠ 0),
    sub_zero] using hsecond

theorem exists_near_zero_second_derivative_bounds (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x : ℝ, x ∂ν) = 0)
    (hsecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| < r →
      t ∈ interior (integrableExpSet id ν) ∧
      (1 / 2 : ℝ) ≤ iteratedDeriv 2 (cgf id ν) t ∧
      iteratedDeriv 2 (cgf id ν) t ≤ 2 := by
  have hz := zero_mem_interior_integrableExpSet ν hexp
  have hvalue := iteratedDeriv_two_cgf_zero ν hmean hsecond hexp
  have hc : ContinuousAt (iteratedDeriv 2 (cgf id ν)) 0 := by
    rw [iteratedDeriv_eq_iterate]
    exact ((analyticAt_cgf hz).iterated_deriv 2).continuousAt
  have hbounds : ∀ᶠ t in 𝓝 (0 : ℝ),
      iteratedDeriv 2 (cgf id ν) t ∈ Ioo (1 / 2 : ℝ) 2 := by
    apply hc
    rw [hvalue]
    exact Ioo_mem_nhds (by norm_num) (by norm_num)
  have hinterior : ∀ᶠ t in 𝓝 (0 : ℝ),
      t ∈ interior (integrableExpSet id ν) := isOpen_interior.mem_nhds hz
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hinterior.and hbounds)
  refine ⟨r, hr, fun t ht => ?_⟩
  have h : t ∈ interior (integrableExpSet id ν) ∧
      iteratedDeriv 2 (cgf id ν) t ∈ Ioo (1 / 2 : ℝ) 2 :=
    hball (by simpa only [Real.dist_eq, sub_zero] using ht)
  exact ⟨h.1, h.2.1.le, h.2.2.le⟩

end
end LeanPractice.PathOverlap.Internal.LowTemperature
