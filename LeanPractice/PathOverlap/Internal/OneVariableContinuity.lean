module

public import LeanPractice.PathOverlap.Internal.OneVariableWeight
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! Dominated continuity on the closed parameter cube in the Section 4.3 scalar lemma. -/

open MeasureTheory Set
open scoped Classical

namespace LeanPractice.PathOverlap.Internal
@[expose] public section

abbrev OneVariableParameters := Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1

theorem continuous_oneVariableWeight {y : ℝ} (hy : 0 < y) :
    Continuous (fun p : OneVariableParameters =>
      oneVariableWeight p.1 p.2.1 p.2.2 y) := by
  have ha : Continuous (fun p : OneVariableParameters => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hα : Continuous (fun p : OneVariableParameters => (p.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hc : Continuous (fun p : OneVariableParameters => (p.2.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hA : Continuous (fun p : OneVariableParameters => 1 - (p.2.1 : ℝ) + p.2.1 * y) :=
    (continuous_const.sub hα).add (hα.mul continuous_const)
  have hB : Continuous (fun p : OneVariableParameters => 1 - (p.2.2 : ℝ) + p.2.2 * y) :=
    (continuous_const.sub hc).add (hc.mul continuous_const)
  exact continuous_const.div
    ((hA.rpow (continuous_const.sub ha)
      (fun p => Or.inl (affine_factor_pos p.2.1.property hy).ne')).mul
      (hB.rpow ha (fun p => Or.inl (affine_factor_pos p.2.2.property hy).ne')))
    (fun p => (mul_pos (Real.rpow_pos_of_pos (affine_factor_pos p.2.1.property hy) _)
      (Real.rpow_pos_of_pos (affine_factor_pos p.2.2.property hy) _)).ne')

theorem continuous_oneVariableVisit {y : ℝ} (hy : 0 < y) :
    Continuous (fun p : OneVariableParameters => oneVariableVisit p.2.1 y) := by
  have hα : Continuous (fun p : OneVariableParameters => (p.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  exact (hα.mul continuous_const).div
    ((continuous_const.sub hα).add (hα.mul continuous_const))
    (fun p => (affine_factor_pos p.2.1.property hy).ne')

theorem continuous_integral_oneVariableWeight (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {β : ℝ} (hExp : Integrable (fun x : ℝ => Real.exp (β * x)) ν) :
    Continuous (fun p : OneVariableParameters =>
      ∫ x, oneVariableWeight p.1 p.2.1 p.2.2 (Real.exp (β * x)) ∂ν) := by
  apply continuous_of_dominated
    (bound := fun x : ℝ => 1 + Real.exp (β * x))
  · intro p
    exact (measurable_oneVariableWeight β p.1 p.2.1 p.2.2).aestronglyMeasurable
  · intro p
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos
        (oneVariableWeight_pos p.2.1.property p.2.2.property (Real.exp_pos _))]
      exact oneVariableWeight_le_one_add p.1.property p.2.1.property p.2.2.property
        (Real.exp_pos _)
  · exact (integrable_const (1 : ℝ)).add hExp
  · exact Filter.Eventually.of_forall fun x => continuous_oneVariableWeight (Real.exp_pos _)

theorem continuous_integral_oneVariableWeight_mul (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {β : ℝ} {g : ℝ → ℝ} (hg : Measurable g)
    (hInt : Integrable (fun x : ℝ => (1 + Real.exp (β * x)) * |g x|) ν) :
    Continuous (fun p : OneVariableParameters =>
      ∫ x, oneVariableWeight p.1 p.2.1 p.2.2 (Real.exp (β * x)) * g x ∂ν) := by
  apply continuous_of_dominated
    (bound := fun x : ℝ => (1 + Real.exp (β * x)) * |g x|)
  · intro p
    exact ((measurable_oneVariableWeight β p.1 p.2.1 p.2.2).mul hg).aestronglyMeasurable
  · intro p
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos
        (oneVariableWeight_pos p.2.1.property p.2.2.property (Real.exp_pos _))]
      exact mul_le_mul_of_nonneg_right
        (oneVariableWeight_le_one_add p.1.property p.2.1.property p.2.2.property
          (Real.exp_pos _)) (abs_nonneg _)
  · exact hInt
  · exact Filter.Eventually.of_forall fun x =>
      (continuous_oneVariableWeight (Real.exp_pos _)).mul continuous_const

theorem continuous_integral_oneVariableWeight_visit (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {β : ℝ} (hExp : Integrable (fun x : ℝ => Real.exp (β * x)) ν) :
    Continuous (fun p : OneVariableParameters =>
      ∫ x, oneVariableWeight p.1 p.2.1 p.2.2 (Real.exp (β * x)) *
        oneVariableVisit p.2.1 (Real.exp (β * x)) ∂ν) := by
  apply continuous_of_dominated
    (bound := fun x : ℝ => 1 + Real.exp (β * x))
  · intro p
    exact ((measurable_oneVariableWeight β p.1 p.2.1 p.2.2).mul
      (measurable_oneVariableVisit β p.2.1)).aestronglyMeasurable
  · intro p
    exact Filter.Eventually.of_forall fun x => by
      have hV := (oneVariableWeight_pos (a := (p.1 : ℝ)) p.2.1.property p.2.2.property
        (Real.exp_pos (β * x))).le
      have hQ := oneVariableVisit_bounds p.2.1.property (Real.exp_pos (β * x))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hV hQ.1)]
      exact (mul_le_of_le_one_right hV hQ.2).trans
        (oneVariableWeight_le_one_add p.1.property p.2.1.property p.2.2.property
          (Real.exp_pos _))
  · exact (integrable_const (1 : ℝ)).add hExp
  · exact Filter.Eventually.of_forall fun x =>
      (continuous_oneVariableWeight (Real.exp_pos _)).mul
        (continuous_oneVariableVisit (Real.exp_pos _))

theorem integral_oneVariableWeight_pos (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {β : ℝ} (hExp : Integrable (fun x : ℝ => Real.exp (β * x)) ν)
    (p : OneVariableParameters) :
    0 < ∫ x, oneVariableWeight p.1 p.2.1 p.2.2 (Real.exp (β * x)) ∂ν := by
  have hp (x : ℝ) : 0 < oneVariableWeight p.1 p.2.1 p.2.2 (Real.exp (β * x)) :=
    oneVariableWeight_pos p.2.1.property p.2.2.property (Real.exp_pos _)
  rw [integral_pos_iff_support_of_nonneg (fun x => (hp x).le)
    (integrable_oneVariableWeight ν hExp p.1.property p.2.1.property p.2.2.property)]
  have hs : Function.support (fun x : ℝ =>
      oneVariableWeight p.1 p.2.1 p.2.2 (Real.exp (β * x))) = univ := by
    ext x
    exact iff_true_intro (hp x).ne'
  simp only [hs, measure_univ, zero_lt_one]

theorem integral_oneVariableWeight_visit_pos (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {β : ℝ} (hExp : Integrable (fun x : ℝ => Real.exp (β * x)) ν)
    (p : OneVariableParameters) (hα : 0 < (p.2.1 : ℝ)) :
    0 < ∫ x, oneVariableWeight p.1 p.2.1 p.2.2 (Real.exp (β * x)) *
      oneVariableVisit p.2.1 (Real.exp (β * x)) ∂ν := by
  have hp (x : ℝ) : 0 < oneVariableWeight p.1 p.2.1 p.2.2 (Real.exp (β * x)) *
      oneVariableVisit p.2.1 (Real.exp (β * x)) :=
    mul_pos (oneVariableWeight_pos p.2.1.property p.2.2.property (Real.exp_pos _))
      (oneVariableVisit_pos ⟨hα, p.2.1.property.2⟩ (Real.exp_pos _))
  rw [integral_pos_iff_support_of_nonneg (fun x => (hp x).le)
    (integrable_oneVariableWeight_visit ν hExp p.1.property p.2.1.property p.2.2.property)]
  have hs : Function.support (fun x : ℝ =>
      oneVariableWeight p.1 p.2.1 p.2.2 (Real.exp (β * x)) *
        oneVariableVisit p.2.1 (Real.exp (β * x))) = univ := by
    ext x
    exact iff_true_intro (hp x).ne'
  simp only [hs, measure_univ, zero_lt_one]

end
end LeanPractice.PathOverlap.Internal
