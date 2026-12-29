module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-! Elementary estimates used in the finite-scale square-root tilt defect. -/

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

/-- On the unit interval the loss of an exponential is at least half its argument. -/
theorem half_le_one_sub_exp_neg (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have hxpos : 0 < 1 + x := by positivity
  have he : 1 + x ≤ Real.exp x := by
    simpa only [add_comm] using Real.add_one_le_exp x
  have hi : (Real.exp x)⁻¹ ≤ (1 + x)⁻¹ := (inv_le_inv₀ (Real.exp_pos x) hxpos).mpr he
  have hr : (1 + x)⁻¹ ≤ 1 - x / 2 := by
    apply (inv_le_iff_one_le_mul₀ hxpos).mpr
    have hprod := mul_nonneg hx0 (sub_nonneg.mpr hx1)
    nlinarith only [hprod]
  rw [Real.exp_neg]
  linarith only [hi, hr]

/-- Removing the first three harmonic terms leaves a fixed fraction of the
logarithm once that logarithm is at least four. -/
theorem harmonic_tail_ge_half_log (L : ℕ) (hL : 3 ≤ L)
    (hlog : 4 ≤ Real.log (L : ℝ)) :
    Real.log (L : ℝ) / 2 ≤
      ∑ j ∈ Finset.Ico 3 L, ((j : ℝ) + 1)⁻¹ := by
  have hpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hfull : Real.log (L : ℝ) ≤
      ∑ j ∈ Finset.range L, ((j : ℝ) + 1)⁻¹ := by
    have h := log_add_one_le_harmonic L
    have hmono : Real.log (L : ℝ) ≤ Real.log ((L : ℝ) + 1) :=
      Real.log_le_log hpos (by linarith only)
    have hsum : (harmonic L : ℝ) = ∑ j ∈ Finset.range L, ((j : ℝ) + 1)⁻¹ := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      simp only [Nat.cast_add, Nat.cast_one]
    rw [hsum, Nat.cast_add, Nat.cast_one] at h
    exact hmono.trans h
  have hfirst : (∑ j ∈ Finset.range 3, ((j : ℝ) + 1)⁻¹) = 11 / 6 := by
    norm_num [Finset.sum_range_succ]
  have hsplit := Finset.sum_range_add_sum_Ico (fun j : ℕ => ((j : ℝ) + 1)⁻¹) hL
  rw [hfirst] at hsplit
  linarith only [hfull, hsplit, hlog]

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
