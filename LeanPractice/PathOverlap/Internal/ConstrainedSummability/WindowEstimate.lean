module

public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.WindowEarly
public import LeanPractice.PathOverlap.Internal.ConstrainedSummability.WindowLate

/-! Actual finite-window smallness for each fixed dimension at least four.
This implements the accepted common-dimension adaptation of Birkner--Sun
(2010), equations4.25--4.26. It is an ordinary internal component; the
all-dimensional constrained summability theorem is assembled separately. -/

open scoped BigOperators Classical
open Filter
namespace LeanPractice.PathOverlap.Internal.ConstrainedSummability
public section

theorem finite_window_moment_sum_eventually_lt {d : ℕ} (hd : 0 < d) (hd4 : 4 ≤ d)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ L : ℕ+ in atTop,
      (∑ i ∈ Finset.range L.val,
        ((∑ s : WalkSteps d i,
          Real.rpow (walkPinningRenewalConstrainedPartitionFunction hd
            (Nat.le_trans (Nat.le_succ 3) hd4) (1 + (L : ℝ)⁻¹) s) ((9 : ℝ) / 10)) /
              (2 * (d : ℝ)) ^ i) *
        Real.rpow ((L.val - i : ℕ) : ℝ) (1 - (d : ℝ) * ((9 : ℝ) / 10) / 2)) < η := by
  have hhalf : 0 < η / 2 := div_pos hη zero_lt_two
  have hearly := early_moment_sum_eventually_lt hd hd4 (η / 2) hhalf
  have hlate := late_moment_sum_eventually_lt hd hd4 (η / 2) hhalf
  have hdR : (4 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd4
  have hexponent : 1 - (d : ℝ) * ((9 : ℝ) / 10) / 2 ≤ -(4 / 5 : ℝ) := by
    linarith only [hdR]
  simp only [Real.rpow_eq_pow] at hearly hlate ⊢
  filter_upwards [hearly, hlate] with L hE hJ
  let A : ℕ → ℝ := fun i =>
    (∑ s : WalkSteps d i,
      (walkPinningRenewalConstrainedPartitionFunction hd
        (Nat.le_trans (Nat.le_succ 3) hd4) (1 + (L : ℝ)⁻¹) s) ^ ((9 : ℝ) / 10)) /
          (2 * (d : ℝ)) ^ i
  let m : ℕ := (TimeWindow.lowerEndpoint (3 / 4 : ℝ) L : ℕ)
  have hA (i : ℕ) : 0 ≤ A i := by
    simpa only [A, Real.rpow_eq_pow] using
      moment_average_nonneg (N := i) hd (Nat.le_trans (Nat.le_succ 3) hd4)
        (z := 1 + (L : ℝ)⁻¹) (by positivity) ((9 : ℝ) / 10)
  change (∑ i ∈ Finset.range m,
    A i * ((L.val - i : ℕ) : ℝ) ^ (-(4 / 5 : ℝ))) < η / 2 at hE
  change (∑ i ∈ Finset.Ico m L.val,
    A i * ((L.val - i : ℕ) : ℝ) ^ (-(4 / 5 : ℝ))) < η / 2 at hJ
  change (∑ i ∈ Finset.range L.val,
    A i * ((L.val - i : ℕ) : ℝ) ^ (1 - (d : ℝ) * ((9 : ℝ) / 10) / 2)) < η
  calc
    _ ≤ ∑ i ∈ Finset.range L.val,
        A i * ((L.val - i : ℕ) : ℝ) ^ (-(4 / 5 : ℝ)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hiL : i < L.val := Finset.mem_range.mp hi
      have hbase : (1 : ℝ) ≤ ((L.val - i : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_iff.mpr (Nat.sub_pos_of_lt hiL)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hbase hexponent) (hA i)
    _ = (∑ i ∈ Finset.range m, A i * ((L.val - i : ℕ) : ℝ) ^ (-(4 / 5 : ℝ))) +
        ∑ i ∈ Finset.Ico m L.val,
          A i * ((L.val - i : ℕ) : ℝ) ^ (-(4 / 5 : ℝ)) :=
      (Finset.sum_range_add_sum_Ico _ (lower_endpoint_le_self L)).symm
    _ < η / 2 + η / 2 := add_lt_add hE hJ
    _ = η := by ring

end
end LeanPractice.PathOverlap.Internal.ConstrainedSummability
