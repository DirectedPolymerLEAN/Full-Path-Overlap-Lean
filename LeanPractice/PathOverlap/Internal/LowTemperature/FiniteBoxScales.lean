module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
Ordinary scalar support for the dimension-one finite-box argument. The positive
temperature is fixed while the integer scale grows. The polynomial prefactor
in the finite-block criterion is dominated by the two exponential decays.
No probabilistic model, density, or source-facing definition is introduced.
-/

open Filter
open scoped Topology
namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

private theorem nat_pow_mul_exp_neg_mul_tendsto_zero (m : ℕ) (b : ℝ) (hb : 0 < b) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ m * Real.exp (-b * (k : ℝ))) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.rpow_natCast] using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) b hb).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem finite_box_squared_bound (β x : ℝ) (hx : 1 ≤ x) :
    (2 * x ^ 8 + 1) ^ 2 *
        (Real.exp (-β * x / 4) + 2 * x ^ 8 * Real.exp (-(x ^ 4) / 2)) ≤
      9 * (x ^ 16 * Real.exp (-β * x / 4)) +
        18 * (x ^ 24 * Real.exp (-x / 2)) := by
  have hx0 : 0 ≤ x := (by norm_num : (0 : ℝ) ≤ 1).trans hx
  have h8 : 1 ≤ x ^ 8 := one_le_pow₀ hx
  have h4 : x ≤ x ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hx (by decide : 1 ≤ 4)
  have hc : (2 * x ^ 8 + 1) ^ 2 ≤ 9 * x ^ 16 := by
    have h : 2 * x ^ 8 + 1 ≤ 3 * x ^ 8 := by linarith only [h8]
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * x ^ 8 + 1) h 2
    nlinarith only [hsq, show (x ^ 8) ^ 2 = x ^ 16 by ring]
  have he : Real.exp (-(x ^ 4) / 2) ≤ Real.exp (-x / 2) :=
    Real.exp_le_exp.mpr (by linarith only [h4])
  calc
    _ ≤ (9 * x ^ 16) *
        (Real.exp (-β * x / 4) + 2 * x ^ 8 * Real.exp (-(x ^ 4) / 2)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ (9 * x ^ 16) *
        (Real.exp (-β * x / 4) + 2 * x ^ 8 * Real.exp (-x / 2)) := by
      gcongr
    _ = _ := by ring

theorem finite_box_scaled_sqrt_bound_tendsto_zero (β : ℝ) (hβ : 0 < β) :
    Tendsto (fun k : ℕ =>
      Real.sqrt 2 * (2 * (k : ℝ) ^ 8 + 1) * Real.exp (3 / 4 : ℝ) *
        Real.sqrt (Real.exp (-β * (k : ℝ) / 4) +
          2 * (k : ℝ) ^ 8 * Real.exp (-((k : ℝ) ^ 4) / 2))) atTop (𝓝 0) := by
  have hfirst := nat_pow_mul_exp_neg_mul_tendsto_zero 16 (β / 4)
    (div_pos hβ (by norm_num))
  have hsecond := nat_pow_mul_exp_neg_mul_tendsto_zero 24 (1 / 2) (by norm_num)
  have hmajor : Tendsto (fun k : ℕ =>
      9 * ((k : ℝ) ^ 16 * Real.exp (-β * (k : ℝ) / 4)) +
        18 * ((k : ℝ) ^ 24 * Real.exp (-(k : ℝ) / 2))) atTop (𝓝 0) := by
    have hfirst' : Tendsto (fun k : ℕ => (k : ℝ) ^ 16 *
        Real.exp (-β * (k : ℝ) / 4)) atTop (𝓝 0) := by
      convert hfirst using 1
      funext k
      congr 2
      ring
    have hsecond' : Tendsto (fun k : ℕ => (k : ℝ) ^ 24 *
        Real.exp (-(k : ℝ) / 2)) atTop (𝓝 0) := by
      convert hsecond using 1
      funext k
      congr 2
      ring
    simpa only [mul_zero, add_zero] using (hfirst'.const_mul 9).add (hsecond'.const_mul 18)
  have hsquare : Tendsto (fun k : ℕ => (2 * (k : ℝ) ^ 8 + 1) ^ 2 *
      (Real.exp (-β * (k : ℝ) / 4) +
        2 * (k : ℝ) ^ 8 * Real.exp (-((k : ℝ) ^ 4) / 2))) atTop (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall (fun k => by positivity)) ?_ hmajor
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    exact finite_box_squared_bound β (k : ℝ) (by exact_mod_cast hk)
  have hscaled := hsquare.const_mul ((Real.sqrt 2 * Real.exp (3 / 4 : ℝ)) ^ 2)
  have hroot := hscaled.sqrt
  simp only [mul_zero, Real.sqrt_zero] at hroot
  convert hroot using 1
  funext k
  have heq : (Real.sqrt 2 * Real.exp (3 / 4 : ℝ)) ^ 2 *
      ((2 * (k : ℝ) ^ 8 + 1) ^ 2 *
        (Real.exp (-β * (k : ℝ) / 4) +
          2 * (k : ℝ) ^ 8 * Real.exp (-((k : ℝ) ^ 4) / 2))) =
      (Real.sqrt 2 * (2 * (k : ℝ) ^ 8 + 1) * Real.exp (3 / 4 : ℝ)) ^ 2 *
        (Real.exp (-β * (k : ℝ) / 4) +
          2 * (k : ℝ) ^ 8 * Real.exp (-((k : ℝ) ^ 4) / 2)) := by ring
  rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

theorem exists_finite_box_scale (β : ℝ) (hβ : 0 < β) (r : ℝ) (hr : 0 < r) :
    ∃ k : ℕ+, 1 / (2 * (k : ℝ) ^ 7) < r ∧
      Real.exp (3 / 4 : ℝ) *
        Real.sqrt (Real.exp (-β * (k : ℝ) / 4) +
          2 * (k : ℝ) ^ 8 * Real.exp (-((k : ℝ) ^ 4) / 2)) ≤
          1 / (Real.sqrt 2 * (2 * (k : ℝ) ^ 8 + 1)) := by
  have hden : Tendsto (fun k : ℕ => 2 * (k : ℝ) ^ 7) atTop atTop :=
    ((tendsto_pow_atTop (α := ℝ) (n := 7) (by decide)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop (by norm_num)
  have hδ : Tendsto (fun k : ℕ => 1 / (2 * (k : ℝ) ^ 7)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have ha := hδ.eventually_lt_const hr
  have hb := (finite_box_scaled_sqrt_bound_tendsto_zero β hβ).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨k, hk, hkδ, hkb⟩ := ((eventually_ge_atTop (1 : ℕ)).and (ha.and hb)).exists
  refine ⟨⟨k, by omega⟩, hkδ, ?_⟩
  change Real.exp (3 / 4 : ℝ) *
      Real.sqrt (Real.exp (-β * (k : ℝ) / 4) +
        2 * (k : ℝ) ^ 8 * Real.exp (-((k : ℝ) ^ 4) / 2)) ≤
      1 / (Real.sqrt 2 * (2 * (k : ℝ) ^ 8 + 1))
  apply (le_div_iff₀ (by positivity : 0 < Real.sqrt 2 * (2 * (k : ℝ) ^ 8 + 1))).mpr
  convert hkb.le using 1
  ring

end
end LeanPractice.PathOverlap.Internal.LowTemperature
