module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.FirstLastChains
public import LeanPractice.PathOverlap.Internal.ConditionalMean.PatternWeights
import LeanPractice.PathOverlap.Internal.ConstrainedSummability.StraddlingShift
import Mathlib.Tactic

/-! Summing the internal marks gives the existing homogeneous renewal mass.
The coefficient q n is the positive physical-gap weight at n+1. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Internal.RenewalComparison
open LeanPractice.PathOverlap.Internal.ConstrainedSummability
open LeanPractice.PathOverlap.Internal.ConditionalMean
public section

/-- Equal endpoints give one; strict intervals give the literal finite
composition sum of positive gaps with the same original normalizer. -/
theorem internal_chain_sum_eq_renewal_mass (q : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    (∑ B ∈ (Finset.Ioo a b).powerset,
      if a = b then 1 else finiteChainWeight (fun i j => q (j - i - 1)) a (insert b B)) =
      DirectedPolymer.renewalMassFunction (fun _ g => q (g.val - 1))
        0 (b - a) (Nat.zero_le _) := by
  by_cases heq : a = b
  · subst b
    simp only [Finset.Ioo_self, Finset.powerset_empty, Finset.sum_singleton,
      ite_true, Nat.sub_self, homogeneous_mass_zero]
  · have hab' : a < b := lt_of_le_of_ne hab heq
    simp only [ite_eq_right heq]
    have hinterval : Finset.Ioo a b = Finset.Icc (a + 1) (b - 1) := by
      ext k
      simp only [Finset.mem_Ioo, Finset.mem_Icc]
      omega
    change finiteTerminalChainSum (fun i j => q (j - i - 1)) a (Finset.Ioo a b) b = _
    rw [hinterval, finiteTerminalChainSum_eq_shifted_constrained _ a b hab']
    simp only [Nat.add_sub_add_left]
    exact homogeneous_chain_sum_eq_mass q (b - a)

/-- The scalar weight of all patterns visiting a single physical block is
exactly the entrance/exit sum, with the incoming factor and u0=1 retained. -/
theorem sum_block_chain_eq_endpoint_mass (q : ℕ → ℝ) (p l r : ℕ) (hpl : p ≤ l) :
    (∑ A ∈ (Finset.Icc l r).powerset.filter Finset.Nonempty,
      finiteChainWeight (fun i j => q (j - i - 1)) p A) =
      ∑ a ∈ Finset.Icc l r, ∑ b ∈ Finset.Icc a r,
        q (a - p - 1) * DirectedPolymer.renewalMassFunction
          (fun _ g => q (g.val - 1)) 0 (b - a) (Nat.zero_le _) := by
  have h := sum_interval_chain_by_first_last (fun i j => q (j - i - 1)) p l r hpl
    (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b hb
  rw [internal_chain_sum_eq_renewal_mass q a b (Finset.mem_Icc.mp hb).1]

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
