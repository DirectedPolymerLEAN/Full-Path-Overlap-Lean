module

public import LeanPractice.PathOverlap.Internal.RenewalComparison.PowerLaw
public import LeanPractice.PathOverlap.Internal.RenewalComparison.KernelBounds
import Mathlib.Tactic

/-! Apply the generic normalized power tail to the actual tilted gap laws.
Every premise is supplied by the proved walk kernel estimates and normalization.
The same law is chosen before every allowed tilt and departure time. -/

open scoped BigOperators
open Filter
namespace LeanPractice.PathOverlap.Internal.RenewalComparison
public section

theorem two_step_tilt_exists_dominating_gap_law {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d) :
    ∃ (K : PMF ℕ+) (b : ℝ), 0 < b ∧
      Tendsto (fun n : ℕ+ => (K n).toReal * Real.rpow (n : ℝ) ((d : ℝ) / 2))
        atTop (nhds b) ∧
      ∀ (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
        (i : ℕ) (n : ℕ+),
        (∑' r : ℕ+, if n ≤ r then walkPinningTwoStepTiltRenewalKernel hd hd3
          t ht0 htd i (i + (r : ℕ)) (Nat.lt_add_of_pos_right r.pos) else 0) ≤
          ∑' r : ℕ+, if n ≤ r then (K r).toReal else 0 := by
  obtain ⟨B, hB, hbound⟩ := twoStepTilt_renewal_kernel_power_upper hd hd3
  have hp : 1 < (d : ℝ) / 2 := by
    have h : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    linarith only [h]
  obtain ⟨K, b, hb, hlim, htail⟩ := exists_power_law_pmf_survival ((d : ℝ) / 2) B hp hB
  refine ⟨K, b, hb, hlim, ?_⟩
  intro t ht0 htd i n
  exact htail (fun r : ℕ+ => walkPinningTwoStepTiltRenewalKernel hd hd3 t ht0 htd
      i (i + (r : ℕ)) (Nat.lt_add_of_pos_right r.pos))
    (fun r => RenewalPreparation.kernel_nonneg hd hd3 t ht0 htd
      i (i + (r : ℕ)) (Nat.lt_add_of_pos_right r.pos))
    (twoStepTilt_renewal_kernel_hasSum hd hd3 t ht0 htd i)
    (hbound t ht0 htd i) n

end
end LeanPractice.PathOverlap.Internal.RenewalComparison
