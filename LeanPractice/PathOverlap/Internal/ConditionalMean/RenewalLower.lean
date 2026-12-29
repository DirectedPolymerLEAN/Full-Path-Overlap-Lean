module

public import LeanPractice.PathOverlap.Internal.ConditionalMean.CumulativeBounds
public import LeanPractice.PathOverlap.Internal.ConditionalMean.PointwiseLower
import Mathlib.Tactic

/-! Combining the reviewed finite-convolution route with the inclusive dilation. -/

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

/-- All constants are fixed before the time. The recurrence, tail bounds and
monotonicity must be proved for the actual law before applying this lemma. -/
theorem inverse_sqrt_lower_of_unit_convolution (u R : ℕ → ℝ)
    (hu : ∀ n, 0 ≤ u n) (huanti : Antitone u) (hRanti : Antitone R)
    (hconv : ∀ n, (∑ i ∈ Finset.range (n + 1), u i * R (n - i)) = 1)
    (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hlower : ∀ n : ℕ, c / Real.sqrt ((n : ℝ) + 1) ≤ R n)
    (hupper : ∀ n : ℕ, R n ≤ C / Real.sqrt ((n : ℝ) + 1)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ n : ℕ, 0 < n → κ / Real.sqrt (n : ℝ) ≤ u n := by
  apply pointwise_lower_of_cumulative u hu huanti ((2 * C)⁻¹) (Real.sqrt 2 / c)
    (by positivity)
  intro n hn
  have hbound := cumulative_bounds_of_unit_convolution u R hu hRanti hconv c C hc hC
    hlower hupper ⟨n + 1, Nat.succ_pos n⟩
  simp only [PNat.mk_coe, Nat.cast_add, Nat.cast_one] at hbound
  constructor
  · calc
      (2 * C)⁻¹ * Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) / (2 * C) := by ring
      _ ≤ Real.sqrt ((n : ℝ) + 1) / (2 * C) :=
        div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith only)) (by positivity)
      _ ≤ _ := hbound.1
  · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hroot : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) := by
      calc
        _ ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_le_sqrt (by linarith only [hn1])
        _ = _ := Real.sqrt_mul (by norm_num) _
    calc
      (∑ i ∈ Finset.range (n + 1), u i) ≤ Real.sqrt ((n : ℝ) + 1) / c := hbound.2
      _ ≤ (Real.sqrt 2 * Real.sqrt (n : ℝ)) / c :=
        div_le_div_of_nonneg_right hroot hc.le
      _ = _ := by ring

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
