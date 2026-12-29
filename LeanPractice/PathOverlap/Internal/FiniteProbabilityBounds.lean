module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite weighted Markov estimate used in the interval comparison. -/

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal
public section

theorem one_le_two_mul_mass_le_two_mean_bound {ι : Type*} [Fintype ι]
    (p r : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : (∑ i, p i) = 1)
    (hr : ∀ i, 0 ≤ r i) (δ : ℝ) (hδ : 0 < δ)
    (hmean : (∑ i, p i * r i) ≤ δ) :
    1 ≤ 2 * ∑ i, if r i ≤ 2 * δ then p i else 0 := by
  let m := ∑ i, if r i ≤ 2 * δ then p i else 0
  have hcomp : (∑ i, if r i ≤ 2 * δ then 0 else p i) = 1 - m := by
    calc
      _ = ∑ i, (p i - (if r i ≤ 2 * δ then p i else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> ring
      _ = _ := by rw [Finset.sum_sub_distrib, hsum]
  have hlow : 2 * δ * (1 - m) ≤ ∑ i, p i * r i := by
    calc
      _ = ∑ i, (2 * δ) * (if r i ≤ 2 * δ then 0 else p i) := by
        rw [← hcomp, Finset.mul_sum]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs with hi
        · simpa only [mul_zero] using mul_nonneg (hp i) (hr i)
        · exact (mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hi)) (hp i)).trans_eq
            (mul_comm (r i) (p i))
  change 1 ≤ 2 * m
  apply (mul_le_mul_iff_right₀ hδ).mp
  nlinarith only [hlow, hmean]

end
end LeanPractice.PathOverlap.Internal
