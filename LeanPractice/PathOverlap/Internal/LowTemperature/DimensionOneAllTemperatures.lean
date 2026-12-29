module

public import LeanPractice.PathOverlap.Internal.LowTemperature.DimensionOneFreeEnergy
public import Drafts.PathOverlap.Frozen.NormalizedFreeEnergyMonotonicity
import Mathlib.Tactic

/-! Monotonicity extends the small inverse temperature result in dimension one.
For the result in dimensions one and two see `normalized_free_energy_neg_of_dimension_le_two`. -/

open MeasureTheory ProbabilityTheory
open scoped Classical
namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

theorem normalized_free_energy_neg_dimension_one
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x : ℝ, x ∂ν) = 0)
    (hsecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (β : AdmissibleTemperature ν) :
    normalizedFreeEnergy Nat.zero_lt_one ν hmean hsecond hexp β < 0 := by
  obtain ⟨β₀, hβ₀, hneg⟩ :=
    normalized_free_energy_neg_for_small_temperature_dimension_one ν hmean hsecond hexp
  have hexpLaw := hexp
  obtain ⟨a, ha, haexp⟩ := hexpLaw
  let t : ℝ := min β.val (min β₀ (a / 2))
  have ht : 0 < t := lt_min β.property.1
    (lt_min hβ₀ (div_pos ha (by norm_num)))
  have hta : |t| ≤ a := by
    rw [abs_of_pos ht]
    have hhalf : t ≤ a / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [hhalf, ha]
  have htexp : Integrable (fun x : ℝ => Real.exp (t * x)) ν :=
    integrable_exp_mul_of_integrable_exp_abs ν haexp hta
  let γ : AdmissibleTemperature ν := ⟨t, ht, htexp⟩
  have hγβ : γ.val ≤ β.val := min_le_left _ _
  have hγsmall : γ.val ≤ β₀ := (min_le_right _ _).trans (min_le_left _ _)
  exact (LeanPractice.PathOverlap.normalized_free_energy_le_of_temperature_le
    ν hmean hsecond hexp 1 Nat.zero_lt_one γ β hγβ).trans_lt (hneg γ hγsmall)

end
end LeanPractice.PathOverlap.Internal.LowTemperature
