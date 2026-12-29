module

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

/-! Bounded square cutoffs increase to the possibly infinite second moment. -/

open MeasureTheory Filter
open scoped BigOperators ENNReal
namespace LeanPractice.PathOverlap.Internal
public section
universe u

@[expose] noncomputable def truncatedSquare {α : Type u} (f : α → ℝ) (K : ℕ) (x : α) : ℝ :=
  if |f x| ≤ (K : ℝ) then f x ^ 2 else 0

theorem truncatedSquare_nonneg {α : Type u} (f : α → ℝ) (K : ℕ) (x : α) :
    0 ≤ truncatedSquare f K x := by
  unfold truncatedSquare
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

theorem truncatedSquare_le_square {α : Type u} (f : α → ℝ) (K : ℕ) (x : α) :
    truncatedSquare f K x ≤ f x ^ 2 := by
  unfold truncatedSquare
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

theorem truncatedSquare_le_bound {α : Type u} (f : α → ℝ) (K : ℕ) (x : α) :
    truncatedSquare f K x ≤ (K : ℝ) ^ 2 := by
  unfold truncatedSquare
  split_ifs with h
  · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (f x)) h 2
  · exact sq_nonneg _

theorem truncatedSquare_mono {α : Type u} (f : α → ℝ) {K L : ℕ} (hKL : K ≤ L) (x : α) :
    truncatedSquare f K x ≤ truncatedSquare f L x := by
  by_cases hK : |f x| ≤ (K : ℝ)
  · have hL : |f x| ≤ (L : ℝ) := hK.trans (by exact_mod_cast hKL)
    simp only [truncatedSquare, hK, hL, ite_true, le_refl]
  · rw [truncatedSquare, ite_eq_right hK]
    exact truncatedSquare_nonneg f L x

theorem iSup_ofReal_truncatedSquare {α : Type u} (f : α → ℝ) (x : α) :
    (⨆ K : ℕ, ENNReal.ofReal (truncatedSquare f K x)) = ENNReal.ofReal (f x ^ 2) := by
  apply le_antisymm
  · exact iSup_le fun K => ENNReal.ofReal_le_ofReal (truncatedSquare_le_square f K x)
  · obtain ⟨K, hK⟩ := exists_nat_ge |f x|
    calc
      ENNReal.ofReal (f x ^ 2) = ENNReal.ofReal (truncatedSquare f K x) := by
        rw [truncatedSquare, ite_eq_left hK]
      _ ≤ _ := le_iSup (fun K : ℕ => ENNReal.ofReal (truncatedSquare f K x)) K

variable {α : Type u} [MeasurableSpace α]

theorem measurable_truncatedSquare {f : α → ℝ} (hf : Measurable f) (K : ℕ) :
    Measurable (truncatedSquare f K) := by
  exact (hf.pow_const 2).piecewise (measurableSet_le hf.abs measurable_const) measurable_const

theorem integrable_truncatedSquare (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (K : ℕ) : Integrable (truncatedSquare f K) μ := by
  apply (integrable_const ((K : ℝ) ^ 2)).mono'
    (measurable_truncatedSquare hf K).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (truncatedSquare_nonneg f K x)]
  exact truncatedSquare_le_bound f K x

theorem integral_truncatedSquare_nonneg (μ : Measure α) (f : α → ℝ) (K : ℕ) :
    0 ≤ ∫ x, truncatedSquare f K x ∂μ :=
  integral_nonneg (fun x => truncatedSquare_nonneg f K x)

theorem integral_truncatedSquare_mono (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {K L : ℕ} (hKL : K ≤ L) :
    (∫ x, truncatedSquare f K x ∂μ) ≤ ∫ x, truncatedSquare f L x ∂μ :=
  integral_mono (integrable_truncatedSquare μ hf K) (integrable_truncatedSquare μ hf L)
    (fun x => truncatedSquare_mono f hKL x)

theorem lintegral_square_eq_iSup_truncated (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) =
      ⨆ K : ℕ, ENNReal.ofReal (∫ x, truncatedSquare f K x ∂μ) := by
  conv_lhs => arg 2; intro x; rw [← iSup_ofReal_truncatedSquare f x]
  rw [lintegral_iSup (fun K => (measurable_truncatedSquare hf K).ennreal_ofReal)
    (fun K L hKL x => ENNReal.ofReal_le_ofReal (truncatedSquare_mono f hKL x))]
  congr 1
  funext K
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_truncatedSquare μ hf K)
    (Eventually.of_forall fun x => truncatedSquare_nonneg f K x)).symm

theorem exists_truncatedSquare_integral_gt (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (a : ℝ)
    (ha : ENNReal.ofReal a < ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) :
    ∃ K : ℕ, a < ∫ x, truncatedSquare f K x ∂μ := by
  rw [lintegral_square_eq_iSup_truncated μ hf, lt_iSup_iff] at ha
  obtain ⟨K, hK⟩ := ha
  refine ⟨K, ?_⟩
  by_contra h
  exact (not_le_of_gt hK) (ENNReal.ofReal_le_ofReal (le_of_not_gt h))

end
end LeanPractice.PathOverlap.Internal
