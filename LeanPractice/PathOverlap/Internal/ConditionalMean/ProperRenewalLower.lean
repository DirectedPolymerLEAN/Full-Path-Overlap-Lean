module

public import LeanPractice.PathOverlap.Internal.ConditionalMean.RenewalLower
public import LeanPractice.PathOverlap.Internal.ConditionalMean.TailBounds
public import LeanPractice.PathOverlap.Internal.ConditionalMean.CollisionLogConvexity
public import LeanPractice.PathOverlap.Internal.ConditionalMean.DefectiveBound
import Mathlib.Tactic

/-!
# Proper renewal estimates for the actual collision gap law

The only sequence-specific inputs are its zero-time value and finite recurrence.
Nonnegativity, monotonicity, the unit convolution, and the lower estimate are
produced here. Application to the literal conditional renewal mass additionally
requires its independently checked pattern/recurrence identification.
-/

open scoped BigOperators
open LeanPractice.PathOverlap.Providers
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

/-- Normalization by the same positive Green function preserves log-convexity. -/
theorem actual_gap_coefficients_log_convex (n : ℕ) :
    threeDimensionalRenewalGap (n + 1 + 1) ^ 2 ≤
      threeDimensionalRenewalGap (n + 1) * threeDimensionalRenewalGap (n + 2 + 1) := by
  let G := (walkCollisionGreenFunction (by decide : 0 < 3)).toReal
  have h := walkCollisionProbability_logConvex (by decide : 0 < 3) (n + 1)
  have hdiv := div_le_div_of_nonneg_right h (sq_nonneg G)
  unfold threeDimensionalRenewalGap
  rw [div_pow, div_mul_div_comm]
  simpa only [pow_two, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hdiv

/-- The recurrence for the actual proper gap law implies the pointwise lower
estimate, with its constant fixed before time and all later tilt parameters.
This ordinary recurrence lemma is applied only after the actual mass producer
supplies both recurrence inputs. -/
theorem proper_renewal_inverse_sqrt_lower (u : ℕ → ℝ) (hu0 : u 0 = 1)
    (hrec : ∀ n, u (n + 1) = ∑ j ∈ Finset.range (n + 1),
      threeDimensionalRenewalGap (j + 1) * u (n - j)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ n : ℕ, 0 < n → κ / Real.sqrt (n : ℝ) ≤ u n := by
  let q : ℕ → ℝ := fun n => threeDimensionalRenewalGap (n + 1)
  let R : ℕ → ℝ := renewalGapTail threeDimensionalRenewalGap
  have hq : ∀ n, 0 < q n := fun n => threeDimensionalRenewalGap_pos _ (Nat.succ_pos n)
  have hqs : Summable q := threeDimensionalRenewalGap_summable
  have hm : (∑' n, q n) = 1 := by
    simpa only [renewalGapTail, Nat.zero_add] using threeDimensionalRenewalGap_tail_zero
  have hlog (n : ℕ) : q (n + 1) ^ 2 ≤ q n * q (n + 2) :=
    actual_gap_coefficients_log_convex n
  have hu : ∀ n, 0 ≤ u n := renewal_masses_nonneg q u (fun n => (hq n).le) hu0 hrec
  have hanti : Antitone u := renewal_masses_antitone q u hq hqs hm.le hlog hu0 hrec
  have hRanti : Antitone R := renewalGapTail_antitone threeDimensionalRenewalGap
    (fun n hn => (threeDimensionalRenewalGap_pos n hn).le) threeDimensionalRenewalGap_summable
  have hR0 : R 0 = 1 := threeDimensionalRenewalGap_tail_zero
  have hRdiff (n : ℕ) : R n = q n + R (n + 1) :=
    renewalGapTail_step threeDimensionalRenewalGap threeDimensionalRenewalGap_summable n
  have hconv := unit_convolution_of_renewal_recurrence q u R hu0 hR0 hRdiff hrec
  obtain ⟨c, C, hc, hC, hbounds⟩ := three_dimensional_gap_tail_bounds
  exact inverse_sqrt_lower_of_unit_convolution u R hu hanti hRanti hconv c C hc hC
    (fun n => (hbounds n).1) (fun n => (hbounds n).2)

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
