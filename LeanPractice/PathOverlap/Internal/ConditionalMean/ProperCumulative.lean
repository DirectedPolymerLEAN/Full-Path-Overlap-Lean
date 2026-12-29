module

public import LeanPractice.PathOverlap.Internal.ConditionalMean.CumulativeBounds
public import LeanPractice.PathOverlap.Internal.ConditionalMean.TailBounds
public import LeanPractice.PathOverlap.Internal.ConditionalMean.DefectiveBound
import Mathlib.Tactic

/-!
# Inclusive cumulative bounds for the actual proper renewal sequence

These are the same finite-convolution bounds used for the mean lower tail,
exported for the later finite block comparison. They require no pointwise
renewal asymptotic and no sum of all renewal masses.
-/

open scoped BigOperators
open LeanPractice.PathOverlap.Providers
namespace LeanPractice.PathOverlap.Internal.ConditionalMean
public section

/-- The constants precede every endpoint and later block or tilt parameter.
The actual mass producer supplies zero time and the finite recurrence. -/
theorem proper_renewal_cumulative_bounds (u : ℕ → ℝ) (hu0 : u 0 = 1)
    (hrec : ∀ n, u (n + 1) = ∑ j ∈ Finset.range (n + 1),
      threeDimensionalRenewalGap (j + 1) * u (n - j)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ,
      c * Real.sqrt ((n : ℝ) + 1) ≤ ∑ i ∈ Finset.range (n + 1), u i ∧
        (∑ i ∈ Finset.range (n + 1), u i) ≤ C * Real.sqrt ((n : ℝ) + 1) := by
  let q : ℕ → ℝ := fun n => threeDimensionalRenewalGap (n + 1)
  let R : ℕ → ℝ := renewalGapTail threeDimensionalRenewalGap
  have hq (n : ℕ) : 0 ≤ q n := (threeDimensionalRenewalGap_pos _ (Nat.succ_pos n)).le
  have hu : ∀ n, 0 ≤ u n := renewal_masses_nonneg q u hq hu0 hrec
  have hRanti : Antitone R := renewalGapTail_antitone threeDimensionalRenewalGap
    (fun n hn => (threeDimensionalRenewalGap_pos n hn).le) threeDimensionalRenewalGap_summable
  have hR0 : R 0 = 1 := threeDimensionalRenewalGap_tail_zero
  have hRdiff (n : ℕ) : R n = q n + R (n + 1) :=
    renewalGapTail_step threeDimensionalRenewalGap threeDimensionalRenewalGap_summable n
  have hconv := unit_convolution_of_renewal_recurrence q u R hu0 hR0 hRdiff hrec
  obtain ⟨c, C, hc, hC, hbounds⟩ := three_dimensional_gap_tail_bounds
  refine ⟨(2 * C)⁻¹, c⁻¹, by positivity, by positivity, ?_⟩
  intro n
  have h := cumulative_bounds_of_unit_convolution u R hu hRanti hconv c C hc hC
    (fun n => (hbounds n).1) (fun n => (hbounds n).2) ⟨n + 1, Nat.succ_pos n⟩
  simpa only [PNat.mk_coe, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_comm] using h

end
end LeanPractice.PathOverlap.Internal.ConditionalMean
