module

public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedDisorderWeight
public import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic.Ring

/-!
# Integrability for the general path observable

In Corollary 4.5 the observable g is Borel measurable and need not be bounded.
The hypothesis uses the normalized one-site weight. The proof obtains the
exponential weight in Lemma 4.4 by rescaling by a constant.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace LeanPractice.PathOverlap.Internal.ObservableOverlap
public section

theorem integrable_observable_of_normalized_weighted_integrable
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    (g : ℝ → ℝ) (hg : Measurable g)
    (hInt : Integrable (fun x : ℝ =>
      (1 + normalizedDisorderWeight ν β hExp x) * |g x|) ν) :
    Integrable g ν := by
  refine hInt.mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  calc
    |g x| = 1 * |g x| := (one_mul _).symm
    _ ≤ (1 + normalizedDisorderWeight ν β hExp x) * |g x| :=
      mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (Real.exp_pos _).le) (abs_nonneg _)

theorem integrable_normalized_weighted_observable
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    (g : ℝ → ℝ) (hg : Measurable g)
    (hInt : Integrable (fun x : ℝ =>
      (1 + normalizedDisorderWeight ν β hExp x) * |g x|) ν) :
    Integrable (fun x : ℝ => normalizedDisorderWeight ν β hExp x * g x) ν := by
  have hY : Measurable (normalizedDisorderWeight ν β hExp) := by
    unfold normalizedDisorderWeight
    exact ((measurable_const.mul measurable_id).sub_const _).exp
  refine hInt.mono' (hY.mul hg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_pos (show 0 < normalizedDisorderWeight ν β hExp x from Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)

theorem integrable_exponential_weighted_observable_of_normalized_weighted_integrable
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    (g : ℝ → ℝ) (hg : Measurable g)
    (hInt : Integrable (fun x : ℝ =>
      (1 + normalizedDisorderWeight ν β hExp x) * |g x|) ν) :
    Integrable (fun x : ℝ => (1 + Real.exp ((β : ℝ) * x)) * |g x|) ν := by
  have hgInt := integrable_observable_of_normalized_weighted_integrable ν β hExp g hg hInt
  have hYg : Integrable (fun x : ℝ => normalizedDisorderWeight ν β hExp x * |g x|) ν :=
    (hInt.sub hgInt.abs).congr (Filter.Eventually.of_forall fun x => by dsimp; ring)
  have hscale (x : ℝ) : Real.exp ((β : ℝ) * x) =
      Real.exp (cgf id ν (β : ℝ)) * normalizedDisorderWeight ν β hExp x := by
    rw [normalizedDisorderWeight, ← Real.exp_add]
    congr 1
    ring
  exact (hgInt.abs.add (hYg.const_mul (Real.exp (cgf id ν (β : ℝ))))).congr
    (Filter.Eventually.of_forall fun x => by dsimp; rw [hscale]; ring)

theorem normalized_weighted_observable_mean_eq_ratio
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν) (g : ℝ → ℝ) :
    (∫ x : ℝ, normalizedDisorderWeight ν β hExp x * g x ∂ν) =
      (∫ x : ℝ, Real.exp ((β : ℝ) * x) * g x ∂ν) /
        (∫ x : ℝ, Real.exp ((β : ℝ) * x) ∂ν) := by
  simp only [normalizedDisorderWeight, Real.exp_sub, div_mul_eq_mul_div, integral_div,
    exp_cgf (X := id) hExp]
  rfl

end
end LeanPractice.PathOverlap.Internal.ObservableOverlap
