module

public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Continuity at a finite upper moment endpoint, using one integrable dominator. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem exp_mul_norm_le_endpoint_dominator {B t : ℝ} (ht : t ∈ Icc (0 : ℝ) B)
    (x : ℝ) : ‖Real.exp (t * x)‖ ≤ 1 + Real.exp (B * x) := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases le_total x 0 with hx | hx
  · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht.1 hx)).trans
      (le_add_of_nonneg_right (Real.exp_nonneg _))
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 hx)).trans
      (le_add_of_nonneg_left zero_le_one)

theorem continuousOn_cgf_zero_endpoint (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (B : ℝ) (hB : Integrable (fun x : ℝ => Real.exp (B * x)) ν) :
    ContinuousOn (cgf id ν) (Icc (0 : ℝ) B) := by
  have hdom : Integrable (fun x : ℝ => 1 + Real.exp (B * x)) ν :=
    (integrable_const (1 : ℝ)).add hB
  have hc : ContinuousOn (fun t : ℝ => ∫ x : ℝ, Real.exp (t * x) ∂ν)
      (Icc (0 : ℝ) B) := by
    apply continuousOn_of_dominated (bound := fun x : ℝ => 1 + Real.exp (B * x))
    · intro t _ht
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.aestronglyMeasurable
    · intro t ht
      exact Eventually.of_forall (exp_mul_norm_le_endpoint_dominator ht)
    · exact hdom
    · exact Eventually.of_forall fun x =>
        (Real.continuous_exp.comp (continuous_id.mul continuous_const)).continuousOn
  change ContinuousOn (fun t : ℝ => Real.log (∫ x : ℝ, Real.exp (t * x) ∂ν)) _
  apply hc.log
  intro t ht
  exact (mgf_pos (integrable_exp_mul_of_nonneg_of_le hB ht.1 ht.2)).ne'

theorem Ioo_zero_subset_interior_integrableExpSet_of_endpoint
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (B : ℝ)
    (hB : Integrable (fun x : ℝ => Real.exp (B * x)) ν) :
    Ioo (0 : ℝ) B ⊆ interior (integrableExpSet id ν) := by
  apply interior_maximal _ isOpen_Ioo
  intro t ht
  exact integrable_exp_mul_of_nonneg_of_le hB ht.1.le ht.2.le

end
end LeanPractice.PathOverlap.Internal
