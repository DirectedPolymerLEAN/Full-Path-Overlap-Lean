module

public import LeanPractice.PathOverlap.Internal.LowTemperature.CumulantBounds
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.NormNum

/-! Actual second moments under small scalar tilts, supplied by interior exponential integrability. -/

open MeasureTheory ProbabilityTheory Set
namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

theorem memLp_id_two_of_integrable_exp_abs (ν : Measure ℝ)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν) :
    MemLp (fun x : ℝ => x) 2 ν := by
  have h := integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet ν hexp) 2
  apply (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
  simpa only [id_eq, zero_mul, Real.exp_zero, mul_one] using h

theorem exists_near_zero_tilted_L2_moments (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x : ℝ, x ∂ν) = 0)
    (hsecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 ≤ t → t < r →
      Integrable (fun x : ℝ => Real.exp (t * x)) ν ∧
      MemLp (fun x : ℝ => x) 2 ν ∧
      MemLp (fun x : ℝ => x) 2 (ν.tilted (fun x : ℝ => t * x)) ∧
      t / 2 ≤ (∫ x : ℝ, x ∂(ν.tilted (fun x : ℝ => t * x))) ∧
      (∫ x : ℝ, (x - ∫ y : ℝ, y ∂(ν.tilted (fun y : ℝ => t * y))) ^ 2
        ∂(ν.tilted (fun x : ℝ => t * x))) ≤ 2 := by
  obtain ⟨r, hr, hb⟩ := exists_near_zero_tilted_mean_variance_bounds ν hmean hsecond hexp
  obtain ⟨a, ha, hAbs⟩ := hexp
  refine ⟨min r a, lt_min hr ha, fun t ht htr => ?_⟩
  have hta : |t| < a := by rw [abs_of_nonneg ht]; exact htr.trans_le (min_le_right r a)
  have hint := mem_interior_integrableExpSet_of_integrable_exp_abs ν hAbs hta
  have hExp : Integrable (fun x : ℝ => Real.exp (t * x)) ν := by
    change t ∈ integrableExpSet id ν
    exact interior_subset hint
  have hLpi := memLp_tilted_mul hint (2 : NNReal)
  have hLp : MemLp (fun x : ℝ => x) 2 (ν.tilted (fun x : ℝ => t * x)) := hLpi
  have hBounds := hb t ht (htr.trans_le (min_le_left r a))
  refine ⟨hExp, memLp_id_two_of_integrable_exp_abs ν ⟨a, ha, hAbs⟩, hLp, hBounds.1, ?_⟩
  have hv := variance_eq_integral hLpi.aemeasurable
  simp only [id_eq] at hv
  rw [hv] at hBounds
  exact hBounds.2

end
end LeanPractice.PathOverlap.Internal.LowTemperature
