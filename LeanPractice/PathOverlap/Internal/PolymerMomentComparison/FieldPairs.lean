module

public import LeanPractice.PathOverlap.Internal.PolymerMomentComparison.FieldMoments
public import Mathlib.Probability.Independence.Integration

/-! One pair of actual normalized coordinates: a meeting contributes the square
moment, and distinct sites contribute the product of the two mean-one moments. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal ENNReal
namespace LeanPractice.PathOverlap.Internal.PolymerMomentComparison
public section

theorem independent_weights {J Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (P : Measure Ω) (ω : J → Ω → ℝ) (hI : iIndepFun ω P) :
    iIndepFun (fun j z => normalizedDisorderWeight ν β hExp (ω j z)) P :=
  hI.comp (fun _ => normalizedDisorderWeight ν β hExp) (fun _ => measurable_weight ν β hExp)

theorem field_pair_moments {J Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (hχ : normalizedDisorderWeightVariance ν β hExp ≠ ∞)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : J → Ω → ℝ) (hI : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (a b : J) :
    Integrable (fun z => normalizedDisorderWeight ν β hExp (ω a z) *
      normalizedDisorderWeight ν β hExp (ω b z)) P ∧
      (∫ z, normalizedDisorderWeight ν β hExp (ω a z) *
        normalizedDisorderWeight ν β hExp (ω b z) ∂P) =
      if a = b then 1 + (normalizedDisorderWeightVariance ν β hExp).toReal else 1 := by
  by_cases hab : a = b
  · subst b
    constructor
    · simpa only [pow_two] using field_weight_sq_integrable ν β hExp hχ P (ω a) (hLaw a)
    · rw [ite_eq_left (rfl : a = a)]
      simpa only [pow_two] using field_weight_sq_integral ν β hExp hχ P (ω a) (hLaw a)
  · have hind := (independent_weights ν β hExp P ω hI).indepFun hab
    have ha := field_weight_integrable ν β hExp P (ω a) (hLaw a)
    have hb := field_weight_integrable ν β hExp P (ω b) (hLaw b)
    constructor
    · simpa only [Pi.mul_def] using hind.integrable_mul ha hb
    · rw [ite_eq_right hab, hind.integral_fun_mul_eq_mul_integral
        ha.aestronglyMeasurable hb.aestronglyMeasurable,
        field_weight_integral ν β hExp P (ω a) (hLaw a),
        field_weight_integral ν β hExp P (ω b) (hLaw b), one_mul]

end
end LeanPractice.PathOverlap.Internal.PolymerMomentComparison
