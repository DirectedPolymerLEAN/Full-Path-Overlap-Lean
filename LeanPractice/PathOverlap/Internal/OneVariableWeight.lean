module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The elementary bounds and integrability in the one-variable lemma of Section 4.3. -/

open MeasureTheory Set
open scoped Classical

namespace LeanPractice.PathOverlap.Internal
@[expose] public section

noncomputable def oneVariableWeight (a α c y : ℝ) : ℝ :=
  y / ((1 - α + α * y) ^ (1 - a) * (1 - c + c * y) ^ a)

noncomputable def oneVariableVisit (α y : ℝ) : ℝ :=
  α * y / (1 - α + α * y)

theorem affine_factor_bounds {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (_hy : 0 < y) :
    min 1 y ≤ 1 - t + t * y ∧ 1 - t + t * y ≤ max 1 y := by
  rcases le_total y 1 with h | h
  · rw [min_eq_right h, max_eq_left h]
    have h₁ := mul_nonneg ht.1 (sub_nonneg.mpr h)
    have h₂ := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)
    constructor <;> nlinarith only [h₁, h₂]
  · rw [min_eq_left h, max_eq_right h]
    have h₁ := mul_nonneg ht.1 (sub_nonneg.mpr h)
    have h₂ := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)
    constructor <;> nlinarith only [h₁, h₂]

theorem affine_factor_pos {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : 0 < y) :
    0 < 1 - t + t * y :=
  lt_of_lt_of_le (lt_min zero_lt_one hy) (affine_factor_bounds ht hy).1

theorem oneVariableWeight_pos {a α c y : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (hy : 0 < y) :
    0 < oneVariableWeight a α c y :=
  div_pos hy (mul_pos (Real.rpow_pos_of_pos (affine_factor_pos hα hy) _)
    (Real.rpow_pos_of_pos (affine_factor_pos hc hy) _))

theorem oneVariableWeight_bounds {a α c y : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hα : α ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hy : 0 < y) :
    min 1 y ≤ oneVariableWeight a α c y ∧ oneVariableWeight a α c y ≤ max 1 y := by
  have hlo : 0 < min 1 y := lt_min zero_lt_one hy
  have hhi : 0 < max 1 y := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hαp := affine_factor_pos hα hy
  have hcp := affine_factor_pos hc hy
  have hD : 0 < (1 - α + α * y) ^ (1 - a) * (1 - c + c * y) ^ a :=
    mul_pos (Real.rpow_pos_of_pos hαp _) (Real.rpow_pos_of_pos hcp _)
  have hpow (z : ℝ) (hz : 0 < z) : z ^ (1 - a) * z ^ a = z := by
    rw [← Real.rpow_add hz, sub_add_cancel, Real.rpow_one]
  have hlow : min 1 y ≤ (1 - α + α * y) ^ (1 - a) * (1 - c + c * y) ^ a := by
    rw [← hpow _ hlo]
    exact mul_le_mul
      (Real.rpow_le_rpow hlo.le (affine_factor_bounds hα hy).1 (sub_nonneg.mpr ha.2))
      (Real.rpow_le_rpow hlo.le (affine_factor_bounds hc hy).1 ha.1)
      (Real.rpow_nonneg hlo.le _) (Real.rpow_nonneg hαp.le _)
  have hhigh : (1 - α + α * y) ^ (1 - a) * (1 - c + c * y) ^ a ≤ max 1 y := by
    rw [← hpow _ hhi]
    exact mul_le_mul
      (Real.rpow_le_rpow hαp.le (affine_factor_bounds hα hy).2 (sub_nonneg.mpr ha.2))
      (Real.rpow_le_rpow hcp.le (affine_factor_bounds hc hy).2 ha.1)
      (Real.rpow_nonneg hcp.le _) (Real.rpow_nonneg hhi.le _)
  have hproduct : min 1 y * max 1 y = y := by
    rcases le_total y 1 with h | h
    · rw [min_eq_right h, max_eq_left h, mul_one]
    · rw [min_eq_left h, max_eq_right h, one_mul]
  constructor
  · apply (le_div_iff₀ hD).2
    exact (mul_le_mul_of_nonneg_left hhigh hlo.le).trans_eq hproduct
  · apply (div_le_iff₀ hD).2
    calc
      y = max 1 y * min 1 y := by rw [mul_comm, hproduct]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow hhi.le

theorem oneVariableVisit_bounds {α y : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (hy : 0 < y) :
    0 ≤ oneVariableVisit α y ∧ oneVariableVisit α y ≤ 1 := by
  have hD := affine_factor_pos hα hy
  refine ⟨div_nonneg (mul_nonneg hα.1 hy.le) hD.le, (div_le_one hD).2 ?_⟩
  linarith only [hα.2]

theorem oneVariableVisit_pos {α y : ℝ}
    (hα : α ∈ Ioc (0 : ℝ) 1) (hy : 0 < y) :
    0 < oneVariableVisit α y :=
  div_pos (mul_pos hα.1 hy) (affine_factor_pos ⟨hα.1.le, hα.2⟩ hy)

theorem measurable_oneVariableWeight (β a α c : ℝ) :
    Measurable (fun x : ℝ => oneVariableWeight a α c (Real.exp (β * x))) := by
  unfold oneVariableWeight
  have hY : Measurable (fun x : ℝ => Real.exp (β * x)) :=
    (measurable_const.mul measurable_id).exp
  exact hY.div (((measurable_const.add (measurable_const.mul hY)).pow_const _).mul
    ((measurable_const.add (measurable_const.mul hY)).pow_const _))

theorem measurable_oneVariableVisit (β α : ℝ) :
    Measurable (fun x : ℝ => oneVariableVisit α (Real.exp (β * x))) :=
  (measurable_const.mul ((measurable_const.mul measurable_id).exp)).div
    (measurable_const.add (measurable_const.mul ((measurable_const.mul measurable_id).exp)))

theorem oneVariableWeight_le_one_add {a α c y : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hα : α ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hy : 0 < y) :
    oneVariableWeight a α c y ≤ 1 + y :=
  (oneVariableWeight_bounds ha hα hc hy).2.trans
    (max_le (by linarith only [hy]) (by linarith))

theorem integrable_oneVariableWeight (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {β a α c : ℝ} (hExp : Integrable (fun x : ℝ => Real.exp (β * x)) ν)
    (ha : a ∈ Icc (0 : ℝ) 1) (hα : α ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x : ℝ => oneVariableWeight a α c (Real.exp (β * x))) ν := by
  refine ((integrable_const (1 : ℝ)).add hExp).mono'
    (measurable_oneVariableWeight β a α c).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (oneVariableWeight_pos hα hc (Real.exp_pos _))]
    exact oneVariableWeight_le_one_add ha hα hc (Real.exp_pos _)

theorem integrable_oneVariableWeight_mul (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {β a α c : ℝ} {g : ℝ → ℝ} (hg : Measurable g)
    (hInt : Integrable (fun x : ℝ => (1 + Real.exp (β * x)) * |g x|) ν)
    (ha : a ∈ Icc (0 : ℝ) 1) (hα : α ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x : ℝ => oneVariableWeight a α c (Real.exp (β * x)) * g x) ν := by
  refine hInt.mono' ((measurable_oneVariableWeight β a α c).mul hg).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (oneVariableWeight_pos hα hc (Real.exp_pos _))]
    exact mul_le_mul_of_nonneg_right
      (oneVariableWeight_le_one_add ha hα hc (Real.exp_pos _)) (abs_nonneg _)

theorem integrable_oneVariableWeight_visit (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {β a α c : ℝ} (hExp : Integrable (fun x : ℝ => Real.exp (β * x)) ν)
    (ha : a ∈ Icc (0 : ℝ) 1) (hα : α ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x : ℝ => oneVariableWeight a α c (Real.exp (β * x)) *
      oneVariableVisit α (Real.exp (β * x))) ν := by
  refine (integrable_oneVariableWeight ν hExp ha hα hc).mono'
    ((measurable_oneVariableWeight β a α c).mul
      (measurable_oneVariableVisit β α)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by
    have hV := (oneVariableWeight_pos (a := a) hα hc (Real.exp_pos (β * x))).le
    have hQ := oneVariableVisit_bounds hα (Real.exp_pos (β * x))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hV hQ.1)]
    exact mul_le_of_le_one_right hV hQ.2

end
end LeanPractice.PathOverlap.Internal
