module

public import LeanPractice.PathOverlap.Internal.TwoStepTilt.RenewalNormalization
public import LeanPractice.PathOverlap.Internal.TwoStepTilt.Gap
public import LeanPractice.PathOverlap.Internal.WalkPinningTiltedMarkedAverage
import Mathlib.Tactic

open scoped BigOperators Classical ENNReal
namespace LeanPractice.PathOverlap.Providers
open LeanPractice.PathOverlap.Internal
public section

theorem walk_pinning_two_step_tilt_renewal_annealed_identity :
    ∀ {d : ℕ}
    (hd : 0 < d) (hd4 : 4 ≤ d)
    (t : ℝ) (ht : 0 < t) (htd : t < (2 * (d : ℝ))⁻¹)
    (z : ℝ) (hz : 1 < z) (N : ℕ) (hN : 0 < N),
    walkPinningTwoStepTiltExpectation hd t ht.le htd
      (fun s : WalkSteps d N =>
        walkPinningRenewalConstrainedPartitionFunction hd (Nat.le_trans (Nat.le_succ 3) hd4) z s) =
      ∑ A : Finset ↥(Finset.Icc (1 : ℕ) N),
        if A.sup (fun k => k.val) = N then
          ∏ k ∈ A,
            (z / (walkCollisionGreenFunction hd).toReal) *
              (if Even (walkPinningPreviousMarkedTime A k).val then
                (walkPinningTwoStepTiltEvenStartGreenFunction hd t ht.le htd).toReal
              else
                (walkPinningTwoStepTiltOddStartGreenFunction hd t ht.le htd).toReal) *
              walkPinningTwoStepTiltRenewalKernel hd (Nat.le_trans (Nat.le_succ 3) hd4) t ht.le htd
                (walkPinningPreviousMarkedTime A k).val k.val
                (Internal.walkPinningPreviousMarkedTime_lt A k)
        else 0 := by
  intro d hd hd4 t ht htd z hz N hN
  clear hz hN
  have hd3 : 3 ≤ d := Nat.le_trans (Nat.le_succ 3) hd4
  unfold walkPinningRenewalConstrainedPartitionFunction walkPinningTwoStepTiltExpectation
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hA : A.sup (fun k => k.val) = N
  · simp only [hA, ite_true]
    change walkPinningTwoStepTiltExpectation hd t ht.le htd
      (fun s : WalkSteps d N => walkPinningMarkedWeight hd hd3 z s A) = _
    rw [twoStepTiltExpectation_markedWeight_of_prefix_transition hd hd3 t ht.le htd
      (fun hMN F => twoStepTiltExpectation_prefix_le hd t ht.le htd hMN F)
      (fun hMK hKN F => twoStepTiltExpectation_prefix_transition_le hd t ht.le htd hMK hKN F)]
    exact (RenewalPreparation.normalized_marked_product hd hd3 t ht.le htd z A).symm
  · simp only [hA, ite_false, mul_zero, Finset.sum_const_zero, zero_div]

end
end LeanPractice.PathOverlap.Providers
