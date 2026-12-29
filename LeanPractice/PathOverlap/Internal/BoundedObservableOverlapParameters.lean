module

public import LeanPractice.PathOverlap.Internal.BoundedObservableOneSite
public import Drafts.PathOverlap.Frozen.OneVariableWeightedDisorder
public import Drafts.PathOverlap.Frozen.AuxiliaryAnnealedFreeEnergySmoothDerivative
import Mathlib.Tactic.Positivity

/-! One-site constants for the bounded observable at every positive finite-annealed temperature. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap.Internal
public section

theorem integrable_exponential_weighted_bounded_observable (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) :
    Integrable (fun x : ℝ => (1 + Real.exp (β.val * x)) * |boundedDisorderObservable x|) ν := by
  have hb := (integrable_const (1 : ℝ)).add β.property.2
  have hm : Measurable (fun x : ℝ => (1 + Real.exp (β.val * x)) * |boundedDisorderObservable x|) :=
    ((continuous_const.add (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      continuous_boundedDisorderObservable.abs).measurable
  apply hb.mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
    exact mul_le_of_le_one_right (by positivity) (abs_boundedDisorderObservable_le_one x)

theorem auxiliary_annealed_derivative_zero_eq_tilted_mean
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) :
    deriv (auxiliaryAnnealedFreeEnergy ν β) 0 =
      (∫ x, Real.exp (β.val * x) * boundedDisorderObservable x ∂ν) /
        (∫ x, Real.exp (β.val * x) ∂ν) := by
  rw [((LeanPractice.PathOverlap.auxiliary_annealed_free_energy_smooth_derivative ν β).2 0).1.deriv]
  simp only [auxiliaryNormalizedWeight, zero_mul, add_zero, Real.exp_sub, ← mul_div_assoc]
  rw [integral_div, exp_auxiliaryAnnealedFreeEnergy]
  simp only [zero_mul, add_zero]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

theorem exists_bounded_observable_overlap_parameters
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ Ioo (0 : ℝ) 1, ∃ K : ℝ, 0 ≤ K ∧
      ∀ α ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
        (∫ x, oneVariableWeight a α c (Real.exp (β.val * x)) *
          (deriv (auxiliaryAnnealedFreeEnergy ν β) 0 - boundedDisorderObservable x) ∂ν) ≤
          ε * (∫ x, oneVariableWeight a α c (Real.exp (β.val * x)) ∂ν) +
          K * (∫ x, oneVariableWeight a α c (Real.exp (β.val * x)) *
            oneVariableVisit α (Real.exp (β.val * x)) ∂ν) := by
  obtain ⟨a, ha, K, hall⟩ := LeanPractice.PathOverlap.one_variable_weighted_disorder_bound
    ν β.val β.property.1 β.property.2 boundedDisorderObservable
      continuous_boundedDisorderObservable.measurable
      (integrable_exponential_weighted_bounded_observable ν β) ε hε
  refine ⟨a, ha, max 0 K, le_max_left _ _, ?_⟩
  intro α hα c hc
  have h := hall a ⟨ha.1.le, le_rfl⟩ α hα c hc
  change (∫ x, oneVariableWeight a α c (Real.exp (β.val * x)) *
      (((∫ x, Real.exp (β.val * x) * boundedDisorderObservable x ∂ν) /
        ∫ x, Real.exp (β.val * x) ∂ν) - boundedDisorderObservable x) ∂ν) ≤
    ε * (∫ x, oneVariableWeight a α c (Real.exp (β.val * x)) ∂ν) +
    K * (∫ x, oneVariableWeight a α c (Real.exp (β.val * x)) *
      oneVariableVisit α (Real.exp (β.val * x)) ∂ν) at h
  rw [← auxiliary_annealed_derivative_zero_eq_tilted_mean ν β] at h
  have hD : 0 ≤ ∫ x, oneVariableWeight a α c (Real.exp (β.val * x)) *
      oneVariableVisit α (Real.exp (β.val * x)) ∂ν :=
    integral_nonneg fun x => mul_nonneg
      (oneVariableWeight_pos hα hc (Real.exp_pos _)).le
      (oneVariableVisit_bounds hα (Real.exp_pos _)).1
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right 0 K) hD))

end
end LeanPractice.PathOverlap.Internal
