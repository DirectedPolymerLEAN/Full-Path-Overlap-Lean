module

public import LeanPractice.PathOverlap.Internal.FiniteWalkKernels
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinate exponential moments of the actual finite simple walk

Ordinary support for the endpoint estimates in Lacoin, arXiv:0901.0699v3,
(3.14) and (4.23). All averages are the existing finite path sums divided by
the actual number of signed-direction paths. No new walk law is introduced.
-/

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

theorem sum_one_step_coordinate_exp_le {d : ℕ} (i : Fin d) (t : ℝ) :
    (∑ a : Fin d × Bool, Real.exp (t * (stepDisplacement a i : ℝ))) ≤
      (2 * (d : ℝ)) * Real.exp (t ^ 2 / 2) := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _j : Fin d, 2 * Real.exp (t ^ 2 / 2) := by
      apply Finset.sum_le_sum
      intro j _
      rw [Fintype.sum_bool]
      by_cases hji : j = i
      · subst j
        simp only [stepDisplacement, Pi.single_eq_same, Bool.false_eq_true,
          ite_false, ite_true, Int.cast_neg, Int.cast_one, mul_neg, mul_one]
        have h := Real.cosh_le_exp_half_sq t
        rw [Real.cosh_eq] at h
        linarith only [h]
      · have hij : i ≠ j := Ne.symm hji
        simp only [stepDisplacement, Pi.single_eq_of_ne hij, Int.cast_zero, mul_zero,
          Real.exp_zero]
        have h : (1 : ℝ) ≤ Real.exp (t ^ 2 / 2) :=
          Real.one_le_exp_iff.mpr (div_nonneg (sq_nonneg t) (by norm_num))
        linarith only [h]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

theorem finite_walk_coordinate_mgf_le {d N : ℕ} (hd : 0 < d) (i : Fin d) (t : ℝ) :
    (∑ s : WalkSteps d N,
      Real.exp (t * (walkPositionAt hd s N le_rfl i : ℝ))) / (2 * (d : ℝ)) ^ N ≤
      Real.exp ((N : ℝ) * t ^ 2 / 2) := by
  have heq : (∑ s : WalkSteps d N,
      Real.exp (t * (walkPositionAt hd s N le_rfl i : ℝ))) =
      (∑ a : Fin d × Bool, Real.exp (t * (stepDisplacement a i : ℝ))) ^ N := by
    simp only [walkPositionAt_endpoint_sum, Finset.sum_apply, Int.cast_sum,
      Finset.mul_sum, Real.exp_sum]
    exact (Fintype.sum_pow
      (fun a : Fin d × Bool => Real.exp (t * (stepDisplacement a i : ℝ))) N).symm
  have hD : 0 < 2 * (d : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hd)
  apply (div_le_iff₀ (pow_pos hD N)).mpr
  rw [heq]
  calc
    _ ≤ ((2 * (d : ℝ)) * Real.exp (t ^ 2 / 2)) ^ N :=
      pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le))
        (sum_one_step_coordinate_exp_le i t) N
    _ = (2 * (d : ℝ)) ^ N * Real.exp ((N : ℝ) * t ^ 2 / 2) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 1
      congr 1
      ring
    _ = _ := mul_comm _ _

end
end LeanPractice.PathOverlap.Internal.LowTemperature
