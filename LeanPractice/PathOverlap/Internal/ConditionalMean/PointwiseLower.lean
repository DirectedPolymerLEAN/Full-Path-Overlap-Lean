module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# From cumulative renewal mass to a pointwise lower bound

This finite argument uses the inclusive cumulative bounds and monotonicity.
The positive constant is chosen before the time variable.
-/

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

/-- A nonincreasing nonnegative sequence with two-sided square-root cumulative
bounds has an inverse-square-root pointwise lower bound. -/
theorem pointwise_lower_of_cumulative (u : ℕ → ℝ)
    (hu : ∀ n, 0 ≤ u n) (hanti : Antitone u) (c C : ℝ)
    (hc : 0 < c)
    (hU : ∀ n : ℕ, 0 < n →
      c * Real.sqrt (n : ℝ) ≤ ∑ i ∈ Finset.range (n + 1), u i ∧
        (∑ i ∈ Finset.range (n + 1), u i) ≤ C * Real.sqrt (n : ℝ)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ n : ℕ, 0 < n → κ / Real.sqrt (n : ℝ) ≤ u n := by
  obtain ⟨d, hd⟩ := exists_nat_gt (max 1 ((C + 1) / c))
  have hd1 : (1 : ℝ) < d := (le_max_left _ _).trans_lt hd
  have hd0 : 0 < d := Nat.cast_pos.mp (lt_trans (by norm_num) hd1)
  have hdNat : 1 ≤ d := by omega
  have hcd : C + 1 < c * (d : ℝ) := by
    have h := (div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt hd)
    simpa only [mul_comm] using h
  let D : ℕ := d * d
  have hD0 : 0 < D := Nat.mul_pos hd0 hd0
  have hD1 : 1 ≤ D := by dsimp only [D]; nlinarith only [hdNat]
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD0
  refine ⟨(D : ℝ)⁻¹, inv_pos.mpr hDr, ?_⟩
  intro n hn
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnr
  have hDn : n ≤ D * n := by nlinarith only [hD1]
  have hDn0 : 0 < D * n := Nat.mul_pos hD0 hn
  have hroot : Real.sqrt ((D * n : ℕ) : ℝ) = (d : ℝ) * Real.sqrt (n : ℝ) := by
    simp only [D, Nat.cast_mul]
    rw [mul_assoc, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ d)]
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ d)]
    rw [← mul_assoc, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ d)]
  have hblock : (∑ i ∈ Finset.range (D * n + 1), u i) ≤
      (∑ i ∈ Finset.range (n + 1), u i) + ((D * n : ℕ) : ℝ) * u n := by
    have hsplit : D * n + 1 = (n + 1) + (D * n - n) := by omega
    rw [hsplit, Finset.sum_range_add]
    apply add_le_add le_rfl
    calc
      (∑ j ∈ Finset.range (D * n - n), u (n + 1 + j)) ≤
          ∑ _j ∈ Finset.range (D * n - n), u n :=
        Finset.sum_le_sum (fun j _ => hanti (by omega))
      _ = ((D * n - n : ℕ) : ℝ) * u n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((D * n : ℕ) : ℝ) * u n :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (hu n)
  have hlower := (hU (D * n) hDn0).1
  have hupper := (hU n hn).2
  rw [hroot] at hlower
  have hprod : Real.sqrt (n : ℝ) ≤ ((D * n : ℕ) : ℝ) * u n := by
    have hmargin : C * Real.sqrt (n : ℝ) + Real.sqrt (n : ℝ) ≤
        c * ((d : ℝ) * Real.sqrt (n : ℝ)) := by
      have h := mul_le_mul_of_nonneg_right hcd.le (Real.sqrt_nonneg (n : ℝ))
      nlinarith only [h]
    linarith only [hlower, hupper, hblock, hmargin]
  have hpoint : 1 ≤ ((D : ℝ) * u n) * Real.sqrt (n : ℝ) := by
    have hsq := Real.sq_sqrt hnr.le
    have hN : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by
      nlinarith only [hsq]
    apply (mul_le_mul_iff_of_pos_right hsqrt).mp
    calc
      1 * Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) := one_mul _
      _ ≤ ((D * n : ℕ) : ℝ) * u n := hprod
      _ = ((D : ℝ) * u n * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by
        conv_lhs => rw [Nat.cast_mul, hN]
        ring
  apply (div_le_iff₀ hsqrt).mpr
  exact (inv_le_iff_one_le_mul₀ hDr).mpr (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hpoint)

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
