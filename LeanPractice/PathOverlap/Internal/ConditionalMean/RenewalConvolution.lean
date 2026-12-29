module

public import LeanPractice.PathOverlap.Internal.ConditionalMean.ReciprocalCoefficients
public import LeanPractice.PathOverlap.Internal.ConditionalMean.TailLogConvexity
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Renewal masses and positive-gap tails

Here `q n` is the mass of gap `n+1`; these are ordinary coefficient lemmas.
The manuscript walk times and its approved positive-gap definitions stay fixed.
The actual-law conversion remains a separate proof obligation.
-/

open scoped BigOperators
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

/-- The renewal recurrence and the tail difference give a unit convolution,
using only finite sums of the unknown renewal masses. -/
theorem unit_convolution_of_renewal_recurrence (q u R : ℕ → ℝ)
    (hu0 : u 0 = 1) (hR0 : R 0 = 1)
    (hR : ∀ n, R n = q n + R (n + 1))
    (hrec : ∀ n, u (n + 1) =
      ∑ j ∈ Finset.range (n + 1), q j * u (n - j)) :
    ∀ n, (∑ i ∈ Finset.range (n + 1), u i * R (n - i)) = 1 := by
  intro n
  induction n with
  | zero => simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, hu0, hR0, mul_one]
  | succ n ih =>
    have hrev : u (n + 1) =
        ∑ i ∈ Finset.range (n + 1), u i * q (n - i) := by
      rw [hrec n, ← Finset.sum_range_reflect (fun j => q j * u (n - j)) (n + 1)]
      apply Finset.sum_congr rfl
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      simp only [Nat.add_sub_cancel, Nat.sub_sub_self hin, mul_comm]
    have hshift : (∑ i ∈ Finset.range (n + 1), u i * R (n + 1 - i)) =
        (∑ i ∈ Finset.range (n + 1), u i * R (n - i)) -
          ∑ i ∈ Finset.range (n + 1), u i * q (n - i) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hindex : n + 1 - i = n - i + 1 := by omega
      have hvalue : R (n + 1 - i) = R (n - i) - q (n - i) := by
        rw [hindex]
        linarith only [hR (n - i)]
      rw [hvalue, mul_sub]
    change (∑ i ∈ Finset.range (n + 1 + 1), u i * R (n + 1 - i)) = 1
    rw [Finset.sum_range_succ, Nat.sub_self, hR0, mul_one, hshift, ih, ← hrev]
    ring

/-- A strictly positive log-convex positive-gap subprobability kernel has
nonincreasing renewal masses. The recurrence is supplied by its actual producer. -/
theorem renewal_masses_antitone (q u : ℕ → ℝ)
    (hq : ∀ n, 0 < q n) (hqs : Summable q) (hmass : (∑' n, q n) ≤ 1)
    (hlog : ∀ n, q (n + 1) ^ 2 ≤ q n * q (n + 2))
    (hu0 : u 0 = 1)
    (hrec : ∀ n, u (n + 1) =
      ∑ j ∈ Finset.range (n + 1), q j * u (n - j)) : Antitone u := by
  let δ : ℝ := 1 - ∑' n, q n
  let R : ℕ → ℝ := fun n => δ + ∑' j : ℕ, q (n + j)
  have hδ : 0 ≤ δ := sub_nonneg.mpr hmass
  have hshift (n : ℕ) : Summable (fun j : ℕ => q (n + j)) :=
    ((summable_nat_add_iff n).mpr hqs).congr
      (fun j => congrArg q (Nat.add_comm j n))
  have hR0 : R 0 = 1 := by
    dsimp only [R, δ]
    simp only [Nat.zero_add]
    ring
  have hRpos (n : ℕ) : 0 < R n := by
    have hterm : q n ≤ ∑' j : ℕ, q (n + j) := by
      simpa only [Nat.add_zero] using
        (hshift n).le_tsum 0 (fun j _ => (hq (n + j)).le)
    exact (hq n).trans_le (hterm.trans (le_add_of_nonneg_left hδ))
  have hRlog : ∀ n, R (n + 1) ^ 2 ≤ R n * R (n + 2) :=
    tails_with_defect_log_convex q δ (fun n => (hq n).le) hqs hδ hlog
  have hRdiff (n : ℕ) : R n = q n + R (n + 1) := by
    have htail := (hshift n).tsum_eq_zero_add
    have heq : (∑' j : ℕ, q (n + j)) = q n + ∑' j : ℕ, q (n + 1 + j) := by
      simpa only [Nat.add_zero, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htail
    dsimp only [R]
    rw [heq]
    ring
  apply antitone_of_log_convex_unit_convolution R u hR0 hRpos hRlog
  exact unit_convolution_of_renewal_recurrence q u R hu0 hR0 hRdiff hrec

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
