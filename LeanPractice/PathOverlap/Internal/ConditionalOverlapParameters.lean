module

public import Drafts.PathOverlap.Frozen.OneVariableWeightedDisorder
public import LeanPractice.PathOverlap.Internal.ConditionalOverlapDerivativeGap
public import LeanPractice.PathOverlap.Internal.OneVariableWeight

/-! Choose the scalar exponent and a nonnegative constant before any realization. -/

open MeasureTheory ProbabilityTheory Set
open scoped Classical

namespace LeanPractice.PathOverlap.Internal
public section

theorem exists_conditional_overlap_parameters (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun x : ℝ => Real.exp (t * |x|)) ν)
    (β : AdmissibleTemperature ν) (hβ : β.val ∈ interior (integrableExpSet id ν))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ Ioo (0 : ℝ) 1, ∃ K : ℝ, 0 ≤ K ∧
      ∀ α ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
        (∫ x, oneVariableWeight a α c (Real.exp (β.val * x)) *
          (deriv (cgf id ν) β.val - x) ∂ν) ≤
          ε * (∫ x, oneVariableWeight a α c (Real.exp (β.val * x)) ∂ν) +
          K * (∫ x, oneVariableWeight a α c (Real.exp (β.val * x)) *
            oneVariableVisit α (Real.exp (β.val * x)) ∂ν) := by
  have hExp : Integrable (fun x : ℝ => Real.exp (β.val * x)) ν := β.property.2
  have hInt := integrable_exponential_weighted_disorder ν hβ hexp
  obtain ⟨a, ha, K, hall⟩ := LeanPractice.PathOverlap.one_variable_weighted_disorder_bound
    ν β.val β.property.1 hExp id measurable_id hInt ε hε
  refine ⟨a, ha, max 0 K, le_max_left _ _, ?_⟩
  intro α hα c hc
  have h := hall a ⟨ha.1.le, le_rfl⟩ α hα c hc
  change (∫ x, oneVariableWeight a α c (Real.exp (β.val * x)) *
      (((∫ x, Real.exp (β.val * x) * x ∂ν) / ∫ x, Real.exp (β.val * x) ∂ν) - x) ∂ν) ≤
    ε * (∫ x, oneVariableWeight a α c (Real.exp (β.val * x)) ∂ν) +
    K * (∫ x, oneVariableWeight a α c (Real.exp (β.val * x)) *
      oneVariableVisit α (Real.exp (β.val * x)) ∂ν) at h
  rw [exponential_weighted_disorder_mean ν hβ] at h
  have hD : 0 ≤ ∫ x, oneVariableWeight a α c (Real.exp (β.val * x)) *
      oneVariableVisit α (Real.exp (β.val * x)) ∂ν :=
    integral_nonneg fun x => mul_nonneg
      (oneVariableWeight_pos hα hc (Real.exp_pos _)).le
      (oneVariableVisit_bounds hα (Real.exp_pos _)).1
  exact h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (le_max_right 0 K) hD))

end
end LeanPractice.PathOverlap.Internal
