module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar estimates for the weighted logarithmic loss.
The centered product and the two thresholds adapt the project's 15 December
2026 exploratory calculations for part A of the quantitative gap argument. -/

namespace LeanPractice.PathOverlap.Internal.QuantitativeLoss
public section

@[expose] noncomputable def truncated (x : ℝ) := x ^ 2 / (1 + x)

@[expose] noncomputable def g (z : ℝ) := (z - 1) / (1 + z)

@[expose] noncomputable def fluctuation (z : ℝ) := (z - 1) * g z

@[expose] noncomputable def small (a : ℝ) : ℝ := if a < 1/2 then 1 else 0

@[expose] noncomputable def negLog (y : ℝ) := max 0 (-Real.log y)

theorem truncated_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ truncated x := by
  unfold truncated
  positivity

theorem truncated_le {x : ℝ} (hx : 0 ≤ x) : truncated x ≤ x := by
  unfold truncated
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hx]

theorem norm_g_le {z : ℝ} (hz : 0 ≤ z) : ‖g z‖ ≤ 1 := by
  rw [Real.norm_eq_abs, g, abs_div, abs_of_pos (show 0 < 1 + z by positivity),
    div_le_iff₀ (by positivity), one_mul]
  exact abs_le.mpr ⟨by linarith only [hz], by linarith⟩

theorem fluctuation_eq (z : ℝ) : fluctuation z = (z - 1)^2 / (1 + z) := by
  rw [fluctuation, g, ← mul_div_assoc, pow_two]

theorem fluctuation_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ fluctuation z := by
  rw [fluctuation_eq]
  positivity

theorem small_nonneg (a : ℝ) : 0 ≤ small a := by
  unfold small
  split <;> norm_num

theorem small_le_one (a : ℝ) : small a ≤ 1 := by
  unfold small
  split <;> norm_num

theorem centered_product_le (p y a : ℝ)
    (hp : 0 ≤ p) (hy : 0 ≤ y) (ha : 0 ≤ a) :
    p * (y - 1) * ((a + p*y - 1) / (1 + (a + p*y)) - (a - 1) / (1 + a)) ≤
      2 * ((p*y)^2 / (1 + p*y)) := by
  have hdiff : (a + p*y - 1) / (1 + (a + p*y)) - (a - 1) / (1 + a) =
      2 * (p*y) / ((1 + (a + p*y)) * (1 + a)) := by
    field_simp
    ring
  rw [hdiff]
  calc
    _ ≤ p * y * (2 * (p*y) / ((1 + (a + p*y)) * (1 + a))) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_self y zero_le_one) hp)
        (by positivity)
    _ ≤ p * y * (2 * (p*y) / (1 + p*y)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact (show 1 + p*y ≤ 1 + (a + p*y) by linarith only [ha]).trans
        (le_mul_of_one_le_right (by positivity) (by linarith only [ha]))
    _ = _ := by ring

private theorem omitted_small (a x : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hs : a < 1/2) :
    1 ≤ 28 * ((a+x-1)^2 / (1+(a+x))) + 20 * (x^2 / (1+x)) := by
  by_cases hu : 1/4 ≤ x
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith only [hu, sq_nonneg (x-1/4)]
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith only [hs, not_le.mp hu, sq_nonneg (a+x-3/4)]


theorem small_le {a x z : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hz : z = a + x) :
    small a ≤ 28 * fluctuation z + 20 * truncated x := by
  rw [small, hz, fluctuation_eq, truncated]
  split
  · exact omitted_small a x ha hx ‹a < 1/2›
  · positivity

theorem loss_le_of_half_le {z : ℝ} (hz : 1/2 ≤ z) :
    z - 1 - Real.log z ≤ 3 * fluctuation z := by
  have hp : 0 < z := by linarith only [hz]
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hi
  rw [fluctuation_eq]
  calc
    _ ≤ z - 1 + (z⁻¹ - 1) := by linarith only [hi]
    _ = (z - 1)^2 / z := by field_simp; ring
    _ ≤ _ := by
      rw [← mul_div_assoc, div_le_div_iff₀ hp (by positivity)]
      nlinarith only [mul_nonneg (sq_nonneg (z - 1)) (sub_nonneg.mpr hz)]

theorem tangent {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    1 - Real.log z - y / z ≤ negLog y := by
  have hd := Real.log_le_sub_one_of_pos (div_pos hy hz)
  rw [Real.log_div hy.ne' hz.ne'] at hd
  exact le_trans (by linarith only [hd] : 1 - Real.log z - y / z ≤ -Real.log y)
    (le_max_right _ _)

end
end LeanPractice.PathOverlap.Internal.QuantitativeLoss
