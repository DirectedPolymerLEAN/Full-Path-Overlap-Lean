module

public import LeanPractice.PathOverlap.Internal.ConditionalMean.RenewalConvolution
public import LeanPractice.PathOverlap.Internal.DefectiveConvolution
import Mathlib.Tactic

/-!
# Finite bounds for defective renewal masses

No sum of the unknown renewal sequence is assumed to converge. The finite
partial sums are bounded first, and antitonicity then controls a single mass.
As in `RenewalConvolution`, coefficient `q n` denotes gap `n+1`.
-/

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

/-- Nonnegative gap coefficients produce nonnegative renewal masses. -/
theorem renewal_masses_nonneg (q u : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n)
    (hu0 : u 0 = 1)
    (hrec : ∀ n, u (n + 1) =
      ∑ j ∈ Finset.range (n + 1), q j * u (n - j)) : ∀ n, 0 ≤ u n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [hu0]; exact zero_le_one
    | succ n =>
      rw [hrec]
      apply Finset.sum_nonneg
      intro j _
      exact mul_nonneg (hq j) (ih (n - j) (by omega))

/-- Finite renewal partial sums are bounded by the inverse mass defect. -/
theorem renewal_partial_sum_le_defect_inv (q u : ℕ → ℝ)
    (hq : ∀ n, 0 ≤ q n) (hqs : Summable q) (hmass : (∑' n, q n) < 1)
    (hu0 : u 0 = 1)
    (hrec : ∀ n, u (n + 1) =
      ∑ j ∈ Finset.range (n + 1), q j * u (n - j)) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), u n) ≤ 1 / (1 - ∑' n, q n) := by
  have hu := renewal_masses_nonneg q u hq hu0 hrec
  have hρ : 0 ≤ ∑' n, q n := tsum_nonneg hq
  have hqpart : (∑ j ∈ Finset.range N, q j) ≤ ∑' j, q j :=
    hqs.sum_le_tsum _ (fun j _ => hq j)
  have hup : (∑ n ∈ Finset.range N, u n) ≤ ∑ n ∈ Finset.range (N + 1), u n :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_succ N)) (fun n _ _ => hu n)
  have hbound : (∑ n ∈ Finset.range (N + 1), u n) ≤
      1 + (∑' n, q n) * ∑ n ∈ Finset.range (N + 1), u n := by
    calc
      _ = 1 + ∑ n ∈ Finset.range N, u (n + 1) := by
        rw [Finset.sum_range_succ', hu0, add_comm]
      _ = 1 + ∑ n ∈ Finset.range N,
          ∑ j ∈ Finset.range (n + 1), q j * u (n - j) := by
        simp_rw [hrec]
      _ ≤ 1 + (∑ j ∈ Finset.range N, q j) *
          ∑ n ∈ Finset.range N, u n :=
        add_le_add le_rfl (sum_range_convolution_le u q hu hq N)
      _ ≤ 1 + (∑' j, q j) * ∑ n ∈ Finset.range N, u n :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_right hqpart (Finset.sum_nonneg (fun n _ => hu n)))
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hup hρ)
  apply (le_div_iff₀ (sub_pos.mpr hmass)).mpr
  linarith only [hbound]

/-- A strictly positive log-convex defective kernel has a pointwise renewal-mass
bound with its exact defect; all needed monotonicity is produced internally. -/
theorem renewal_mass_le_of_defect (q u : ℕ → ℝ)
    (hq : ∀ n, 0 < q n) (hqs : Summable q) (hmass : (∑' n, q n) < 1)
    (hlog : ∀ n, q (n + 1) ^ 2 ≤ q n * q (n + 2))
    (hu0 : u 0 = 1)
    (hrec : ∀ n, u (n + 1) =
      ∑ j ∈ Finset.range (n + 1), q j * u (n - j)) (N : ℕ) :
    u N ≤ 1 / (((N : ℝ) + 1) * (1 - ∑' n, q n)) := by
  have hanti := renewal_masses_antitone q u hq hqs hmass.le hlog hu0 hrec
  have hpartial := renewal_partial_sum_le_defect_inv q u
    (fun n => (hq n).le) hqs hmass hu0 hrec N
  have hδ : 0 < 1 - ∑' n, q n := sub_pos.mpr hmass
  have hterm : ((N : ℝ) + 1) * u N ≤ ∑ n ∈ Finset.range (N + 1), u n := by
    calc
      _ = ∑ n ∈ Finset.range (N + 1), u N := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
      _ ≤ _ := Finset.sum_le_sum (fun n hn =>
        hanti (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
  have hden : 0 < ((N : ℝ) + 1) * (1 - ∑' n, q n) :=
    mul_pos (by positivity) hδ
  apply (le_div_iff₀ hden).mpr
  calc
    u N * (((N : ℝ) + 1) * (1 - ∑' n, q n)) =
        (((N : ℝ) + 1) * u N) * (1 - ∑' n, q n) := by ring
    _ ≤ (∑ n ∈ Finset.range (N + 1), u n) * (1 - ∑' n, q n) :=
      mul_le_mul_of_nonneg_right hterm hδ.le
    _ ≤ 1 := (le_div_iff₀ hδ).mp hpartial

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
