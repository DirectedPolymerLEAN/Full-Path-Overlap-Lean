module

public import LeanPractice.PathOverlap.Internal.ObservableOverlap.OneSiteIntegrability
public import LeanPractice.PathOverlap.Internal.OneVariableWeight
public import Drafts.PathOverlap.Frozen.OneVariableWeightedDisorder

/-!
# One-site constants for a general path observable

Specializes the independently proved general-g source lemma to the normalized
weighted integrability hypothesis of cor:observable-overlap. The tilted mean
is the actual normalized integral, with no derivative or interior-temperature
assumption. The scalar constants are chosen before the iid realization.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace LeanPractice.PathOverlap.Internal.ObservableOverlap
public section

theorem exists_observable_overlap_parameters
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0) (hβ : 0 < (β : ℝ))
    (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    (g : ℝ → ℝ) (hg : Measurable g)
    (hInt : Integrable (fun x : ℝ =>
      (1 + normalizedDisorderWeight ν β hExp x) * |g x|) ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ Ioo (0 : ℝ) 1, ∃ K : ℝ, 0 ≤ K ∧
      ∀ α ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
        (∫ x, oneVariableWeight a α c (Real.exp ((β : ℝ) * x)) *
          ((∫ y, normalizedDisorderWeight ν β hExp y * g y ∂ν) - g x) ∂ν) ≤
          ε * (∫ x, oneVariableWeight a α c (Real.exp ((β : ℝ) * x)) ∂ν) +
          K * (∫ x, oneVariableWeight a α c (Real.exp ((β : ℝ) * x)) *
            oneVariableVisit α (Real.exp ((β : ℝ) * x)) ∂ν) := by
  obtain ⟨a, ha, K, hall⟩ := LeanPractice.PathOverlap.one_variable_weighted_disorder_bound
    ν (β : ℝ) hβ hExp g hg
      (integrable_exponential_weighted_observable_of_normalized_weighted_integrable
        ν β hExp g hg hInt) ε hε
  refine ⟨a, ha, max 0 K, le_max_left _ _, ?_⟩
  intro α hα c hc
  have h := hall a ⟨ha.1.le, le_rfl⟩ α hα c hc
  change (∫ x, oneVariableWeight a α c (Real.exp ((β : ℝ) * x)) *
      (((∫ x, Real.exp ((β : ℝ) * x) * g x ∂ν) /
        (∫ x, Real.exp ((β : ℝ) * x) ∂ν)) - g x) ∂ν) ≤
    ε * (∫ x, oneVariableWeight a α c (Real.exp ((β : ℝ) * x)) ∂ν) +
    K * (∫ x, oneVariableWeight a α c (Real.exp ((β : ℝ) * x)) *
      oneVariableVisit α (Real.exp ((β : ℝ) * x)) ∂ν) at h
  rw [← normalized_weighted_observable_mean_eq_ratio ν β hExp g] at h
  have hD : 0 ≤ ∫ x, oneVariableWeight a α c (Real.exp ((β : ℝ) * x)) *
      oneVariableVisit α (Real.exp ((β : ℝ) * x)) ∂ν :=
    integral_nonneg fun x => mul_nonneg
      (oneVariableWeight_pos hα hc (Real.exp_pos _)).le
      (oneVariableVisit_bounds hα (Real.exp_pos _)).1
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right 0 K) hD))

end
end LeanPractice.PathOverlap.Internal.ObservableOverlap
