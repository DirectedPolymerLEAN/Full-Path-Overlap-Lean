module

public import LeanPractice.PathOverlap.Internal.FiniteGreenVarianceWindow
public import LeanPractice.PathOverlap.Internal.CenteredUpperTruncation
import Mathlib.Tactic

/-! Finite cutoff parameters and the two bounded centered noises at the strict phase threshold. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace LeanPractice.PathOverlap.Internal
public section

theorem exists_strict_variance_margin (g v : ℝ) (hv : 0 < v) (hgv : 1 < g * v) :
    ∃ ε : ℝ, 0 < ε ∧ (g - ε) * v > 1 + ε := by
  let ε : ℝ := (g * v - 1) / (2 * (v + 1))
  have hden : 0 < 2 * (v + 1) := by linarith only [hv]
  have hε : 0 < ε := div_pos (sub_pos.mpr hgv) hden
  have heq : ε * (2 * (v + 1)) = g * v - 1 := div_mul_cancel₀ _ hden.ne'
  exact ⟨ε, hε, by nlinarith only [hgv, heq]⟩

theorem normalizedWeightDefect_lower
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν) (y : ℝ) :
    -1 ≤ normalizedDisorderWeight ν β hExp y - 1 := by
  have h := (normalizedDisorderWeight_spec ν β hExp).1 y
  linarith only [h]

theorem integrable_normalizedWeightDefect
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν) :
    Integrable (fun y => normalizedDisorderWeight ν β hExp y - 1) ν :=
  (normalizedDisorderWeight_spec ν β hExp).2.1.sub (integrable_const _)

theorem integral_normalizedWeightDefect
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν) :
    (∫ y, normalizedDisorderWeight ν β hExp y - 1 ∂ν) = 0 := by
  rw [integral_sub (f := normalizedDisorderWeight ν β hExp) (g := fun _ => (1 : ℝ))
    (normalizedDisorderWeight_spec ν β hExp).2.1 (integrable_const _),
    (normalizedDisorderWeight_spec ν β hExp).2.2]
  simp only [integral_const, probReal_univ, one_smul, sub_self]

theorem integral_centeredNormalizedWeightDefect
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν) (H : ℕ) :
    (∫ y, centeredUpperTruncation ν (fun z => normalizedDisorderWeight ν β hExp z - 1) H y ∂ν) = 0 :=
  integral_centeredUpperTruncation (integrable_normalizedWeightDefect ν β hExp)
    (measurable_normalizedWeightDefect ν β hExp) (integral_normalizedWeightDefect ν β hExp) H

theorem integrable_centeredNormalizedWeightDefect_sq
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν) (H : ℕ) :
    Integrable (fun y => centeredUpperTruncation ν
      (fun z => normalizedDisorderWeight ν β hExp z - 1) H y ^ 2) ν :=
  integrable_centeredUpperTruncation_sq (measurable_normalizedWeightDefect ν β hExp)
    (normalizedWeightDefect_lower ν β hExp) H

variable {α : Type*} [MeasurableSpace α]

theorem integral_centeredTruncatedSquare (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (K : ℕ) :
    (∫ x, truncatedSquare f K x - (∫ y, truncatedSquare f K y ∂μ) ∂μ) = 0 := by
  rw [integral_sub (f := truncatedSquare f K) (g := fun _ => ∫ y, truncatedSquare f K y ∂μ)
    (integrable_truncatedSquare μ hf K) (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul, sub_self]

theorem abs_centeredTruncatedSquare_le (μ : Measure α) (f : α → ℝ) (K : ℕ) (x : α) :
    |truncatedSquare f K x - (∫ y, truncatedSquare f K y ∂μ)| ≤
      (K : ℝ) ^ 2 + |∫ y, truncatedSquare f K y ∂μ| := by
  have h := abs_add_le (truncatedSquare f K x) (-(∫ y, truncatedSquare f K y ∂μ))
  rw [abs_neg, abs_of_nonneg (truncatedSquare_nonneg f K x)] at h
  have hbound := truncatedSquare_le_bound f K x
  calc
    _ ≤ truncatedSquare f K x + |∫ y, truncatedSquare f K y ∂μ| := h
    _ ≤ _ := by linarith only [hbound]

theorem integrable_centeredTruncatedSquare_sq (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (K : ℕ) :
    Integrable (fun x => (truncatedSquare f K x - (∫ y, truncatedSquare f K y ∂μ)) ^ 2) μ := by
  apply (integrable_const (((K : ℝ) ^ 2 + |∫ y, truncatedSquare f K y ∂μ|) ^ 2)).mono'
    (((measurable_truncatedSquare hf K).sub_const _).pow_const 2).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
    (abs_centeredTruncatedSquare_le μ f K x) 2

omit [MeasurableSpace α] in
theorem exists_strict_phase_cutoffs
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    {d : ℕ} (hd : 0 < d)
    (hχG : 1 < normalizedDisorderWeightVariance ν β hExp * walkCollisionGreenFunction hd) :
    ∃ (K : ℕ) (n₀ : ℕ+) (ε : ℝ) (H : ℕ),
      0 < (∫ y, truncatedSquare (fun z => normalizedDisorderWeight ν β hExp z - 1) K y ∂ν) ∧
      0 < ε ∧
      (finiteCollisionGreen hd n₀ - ε) *
        (∫ y, truncatedSquare (fun z => normalizedDisorderWeight ν β hExp z - 1) K y ∂ν) > 1 + ε ∧
      2 ≤ H ∧
      0 ≤ upperTailMean ν (fun z => normalizedDisorderWeight ν β hExp z - 1) H ∧
      8 * (n₀ : ℝ) * upperTailMean ν (fun z => normalizedDisorderWeight ν β hExp z - 1) H ≤ ε := by
  obtain ⟨K, n₀, hv, hgv⟩ := exists_finite_green_variance_window ν β hExp hd hχG
  obtain ⟨ε, hε, hmargin⟩ := exists_strict_variance_margin (finiteCollisionGreen hd n₀) _ hv hgv
  have hn : 0 < (n₀ : ℝ) := by exact_mod_cast n₀.pos
  have hden : 0 < 8 * (n₀ : ℝ) := mul_pos (by norm_num) hn
  obtain ⟨H, hH, htail⟩ := exists_upperTailMean_lt (integrable_normalizedWeightDefect ν β hExp)
    (measurable_normalizedWeightDefect ν β hExp) (ε / (8 * (n₀ : ℝ))) (div_pos hε hden)
  refine ⟨K, n₀, ε, H, hv, hε, hmargin, hH, upperTailMean_nonneg ν _ H, ?_⟩
  have h := ((lt_div_iff₀ hden).mp htail).le
  simpa only [mul_comm] using h

end
end LeanPractice.PathOverlap.Internal
