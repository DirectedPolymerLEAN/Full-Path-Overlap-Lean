module

public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.Criterion
public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.KernelMass
import Mathlib.Tactic

/-!
# The finite-window summability criterion

The recurrence is a premise of this ordinary analysis lemma. The actual walk
recurrence must be proved before this lemma can be applied to the frozen root.
-/

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal.ConstrainedSummability
public section

/-- A sufficiently small finite window turns the straddling recurrence into a
summable defective convolution. All subtractions in the weights are natural. -/
theorem summable_of_finite_window_recurrence (a : ℕ → ℝ) (L : ℕ+)
    (p C : ℝ) (hp : 1 < p) (hC : 0 ≤ C) (ha : ∀ n, 0 ≤ a n)
    (hmass : C * (1 + (p - 1)⁻¹) *
      (∑ i ∈ Finset.range (L : ℕ),
        a i * Real.rpow (((L : ℕ) - i : ℕ) : ℝ) (1 - p)) < 1)
    (hrec : ∀ n, (L : ℕ) ≤ n →
      a n ≤ ∑ i ∈ Finset.range (L : ℕ),
        a i * ∑ j ∈ Finset.range (n - (L : ℕ) + 1),
          C * Real.rpow ((n - j - i : ℕ) : ℝ) (-p) * a j) : Summable a := by
  let q : ℕ → ℝ := fun k => if (L : ℕ) ≤ k then
    C * ∑ i ∈ Finset.range (L : ℕ),
      a i * Real.rpow ((k - i : ℕ) : ℝ) (-p) else 0
  obtain ⟨hqs, hq0, hqbound⟩ := window_kernel_summable_and_mass a L p C hp hC ha
  have hqmass : (∑' k, q k) < 1 := lt_of_le_of_lt hqbound hmass
  apply summable_of_window_recurrence a q L ha hq0 hqs hqmass
  intro n hn
  apply (hrec n hn).trans_eq
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n - (L : ℕ) := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hnj : (L : ℕ) ≤ n - j := by omega
  dsimp only [q]
  rw [ite_eq_left hnj, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

end
end LeanPractice.PathOverlap.Internal.ConstrainedSummability
