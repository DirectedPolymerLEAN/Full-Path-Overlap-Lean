module

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! A centered upper cutoff for an integrable random variable bounded below by minus one. -/

open MeasureTheory Filter
open scoped Topology
namespace LeanPractice.PathOverlap.Internal
public section
universe u

@[expose] noncomputable def upperTail {α : Type u} (f : α → ℝ) (H : ℕ) (x : α) : ℝ :=
  if (H : ℝ) < f x then f x else 0

@[expose] noncomputable def upperTailMean {α : Type u} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (H : ℕ) : ℝ := ∫ x, upperTail f H x ∂μ

@[expose] noncomputable def centeredUpperTruncation {α : Type u} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (H : ℕ) (x : α) : ℝ :=
  f x - upperTail f H x + upperTailMean μ f H

theorem upperTail_nonneg {α : Type u} (f : α → ℝ) (H : ℕ) (x : α) :
    0 ≤ upperTail f H x := by
  unfold upperTail
  split_ifs with h
  · exact (Nat.cast_nonneg H).trans h.le
  · exact le_rfl

theorem norm_upperTail_le {α : Type u} (f : α → ℝ) (H : ℕ) (x : α) :
    ‖upperTail f H x‖ ≤ ‖f x‖ := by
  unfold upperTail
  split_ifs
  · exact le_rfl
  · simpa only [norm_zero] using norm_nonneg (f x)

variable {α : Type u} [MeasurableSpace α]

theorem measurable_upperTail {f : α → ℝ} (hf : Measurable f) (H : ℕ) :
    Measurable (upperTail f H) := by
  change Measurable (fun x => if (H : ℝ) < f x then f x else (0 : ℝ))
  exact hf.piecewise (measurableSet_lt measurable_const hf)
    (measurable_const : Measurable (fun _ : α => (0 : ℝ)))

theorem integrable_upperTail {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) (hm : Measurable f) (H : ℕ) : Integrable (upperTail f H) μ :=
  hf.mono (measurable_upperTail hm H).aestronglyMeasurable
    (Eventually.of_forall fun x => norm_upperTail_le f H x)

theorem upperTailMean_nonneg (μ : Measure α) (f : α → ℝ) (H : ℕ) :
    0 ≤ upperTailMean μ f H := integral_nonneg (fun x => upperTail_nonneg f H x)

omit [MeasurableSpace α] in
theorem upperTail_eventually_zero (f : α → ℝ) (x : α) :
    (fun H : ℕ => upperTail f H x) =ᶠ[atTop] (fun _ => (0 : ℝ)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (f x)
  filter_upwards [eventually_ge_atTop N] with H hH
  have h : f x ≤ (H : ℝ) := hN.trans (by exact_mod_cast hH)
  exact ite_eq_right (not_lt.mpr h)

theorem tendsto_upperTailMean_zero {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) (hm : Measurable f) :
    Tendsto (upperTailMean μ f) atTop (𝓝 0) := by
  have hconv := tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun H => (measurable_upperTail hm H).aestronglyMeasurable) hf.norm
    (fun H => Eventually.of_forall fun x => norm_upperTail_le f H x)
    (Eventually.of_forall fun x =>
      (tendsto_congr' (upperTail_eventually_zero f x)).mpr tendsto_const_nhds)
  change Tendsto (fun H => ∫ x, upperTail f H x ∂μ) atTop (𝓝 0)
  simpa only [integral_zero] using hconv

theorem exists_upperTailMean_lt {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) (hm : Measurable f) (ε : ℝ) (hε : 0 < ε) :
    ∃ H : ℕ, 2 ≤ H ∧ upperTailMean μ f H < ε := by
  have he := ((tendsto_order.mp (tendsto_upperTailMean_zero hf hm)).2 ε hε).and
    (eventually_ge_atTop 2)
  obtain ⟨H, hH, hge⟩ := he.exists
  exact ⟨H, hge, hH⟩

theorem centeredUpperTruncation_source_formula (μ : Measure α) (f : α → ℝ)
    (H : ℕ) (x : α) :
    centeredUpperTruncation μ f H x =
      (if f x ≤ (H : ℝ) then f x else 0) + upperTailMean μ f H := by
  unfold centeredUpperTruncation upperTail
  by_cases h : f x ≤ (H : ℝ)
  · simp only [h, not_lt.mpr h, ite_false, ite_true, sub_zero]
  · simp only [h, lt_of_not_ge h, ite_true, ite_false, sub_self, zero_add]

theorem measurable_centeredUpperTruncation (μ : Measure α) {f : α → ℝ}
    (hm : Measurable f) (H : ℕ) : Measurable (centeredUpperTruncation μ f H) :=
  (hm.sub (measurable_upperTail hm H)).add_const _

theorem integrable_centeredUpperTruncation {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Integrable f μ) (hm : Measurable f) (H : ℕ) :
    Integrable (centeredUpperTruncation μ f H) μ :=
  (hf.sub (integrable_upperTail hf hm H)).add (integrable_const _)

theorem integral_centeredUpperTruncation {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Integrable f μ) (hm : Measurable f) (hmean : (∫ x, f x ∂μ) = 0) (H : ℕ) :
    (∫ x, centeredUpperTruncation μ f H x ∂μ) = 0 := by
  change (∫ x, (f x - upperTail f H x) + upperTailMean μ f H ∂μ) = 0
  rw [integral_add (f := fun x => f x - upperTail f H x)
      (g := fun _ => upperTailMean μ f H)
      (hf.sub (integrable_upperTail hf hm H)) (integrable_const _),
    integral_sub (f := f) (g := upperTail f H) hf (integrable_upperTail hf hm H), hmean]
  simp only [integral_const, probReal_univ, one_smul, upperTailMean, zero_sub, neg_add_cancel]

theorem centeredUpperTruncation_le_with_tail (μ : Measure α) (f : α → ℝ) (H : ℕ) (x : α) :
    centeredUpperTruncation μ f H x - upperTailMean μ f H ≤ f x := by
  change f x - upperTail f H x + upperTailMean μ f H - upperTailMean μ f H ≤ f x
  have h := upperTail_nonneg f H x
  linarith only [h]

theorem abs_centeredUpperTruncation_le (μ : Measure α) (f : α → ℝ)
    (hlo : ∀ x, -1 ≤ f x) (H : ℕ) (x : α) :
    |centeredUpperTruncation μ f H x| ≤ (H : ℝ) + 1 + |upperTailMean μ f H| := by
  rw [centeredUpperTruncation_source_formula]
  have h : |(if f x ≤ (H : ℝ) then f x else 0)| ≤ (H : ℝ) + 1 := by
    split_ifs with hH
    · apply abs_le.mpr
      constructor <;> linarith only [hlo x, hH, (show (0 : ℝ) ≤ (H : ℝ) from Nat.cast_nonneg H)]
    · rw [abs_zero]
      positivity
  exact (abs_add_le _ _).trans (by linarith only [h])

theorem integrable_centeredUpperTruncation_sq {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hm : Measurable f) (hlo : ∀ x, -1 ≤ f x) (H : ℕ) :
    Integrable (fun x => centeredUpperTruncation μ f H x ^ 2) μ := by
  apply (integrable_const (((H : ℝ) + 1 + |upperTailMean μ f H|) ^ 2)).mono'
    ((measurable_centeredUpperTruncation μ hm H).pow_const 2).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_centeredUpperTruncation_le μ f hlo H x) 2

end
end LeanPractice.PathOverlap.Internal
