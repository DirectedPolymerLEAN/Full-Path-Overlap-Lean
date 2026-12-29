module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A finite signed averaging identity, before taking any expectations. -/

open scoped BigOperators

namespace LeanPractice.PathOverlap.Internal
public section

theorem finite_average_deficit {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ℝ) (X : κ → ι → ℝ) (m : ℝ) (hκ : (Fintype.card κ : ℝ) ≠ 0) :
    (∑ s, f s * (m - (∑ k, X k s) / (Fintype.card κ : ℝ))) =
      (∑ k, ∑ s, f s * (m - X k s)) / (Fintype.card κ : ℝ) := by
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  have hsum : (∑ k, f s * (m - X k s)) =
      (Fintype.card κ : ℝ) * (f s * m) - f s * ∑ k, X k s := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum]
    simp only [Finset.card_univ, nsmul_eq_mul]
  rw [hsum]
  field_simp

end
end LeanPractice.PathOverlap.Internal
