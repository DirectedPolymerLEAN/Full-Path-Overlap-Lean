module

public import LeanPractice.PathOverlap.Internal.ChangeMeasure.IntervalPatterns
public import LeanPractice.PathOverlap.Internal.ConditionalMean.PatternWeights
import LeanPractice.PathOverlap.WalkPinningConditionalLaws

/-! Literal finite normalization of the local constrained marked sum. Both
actual laws keep the full environment path, including its free prefix/suffix. -/
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.ChangeMeasure
open LeanPractice.PathOverlap.Internal.ConditionalMean
open LeanPractice.PathOverlap.Providers
public section

/-- Averaging the original transition product and then its actual renewal
patterns gives exactly mass times conditional expectation, including a=b. -/
theorem average_local_pattern_sum_eq_conditional {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (a b : Fin (N + 1)) (hab : a ≤ b) (F : WalkSteps d N → ℝ) :
    (∑ s : WalkSteps d N, F s *
      ∑ A : {A : Finset ↥(Finset.Icc (1 : ℕ) N) //
        (∀ k ∈ A, a.val < k.val ∧ k.val ≤ b.val) ∧
          max a.val (A.sup (fun k => k.val)) = b.val},
        ∏ k ∈ A.val,
          simpleWalkTransitionProbability hd
            (k.val - (max a (walkPinningPreviousMarkedTime A.val k)).val)
            (walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 -
              walkPositionAt hd s (max a (walkPinningPreviousMarkedTime A.val k)).val
                (Nat.le_of_lt_succ (max a (walkPinningPreviousMarkedTime A.val k)).isLt)) /
            (walkCollisionGreenFunction hd).toReal) / (2 * (d : ℝ)) ^ N =
      DirectedPolymer.renewalMassFunction
        (fun _ g => walkCollisionProbability hd ((g.val - 1) + 1) /
          (walkCollisionGreenFunction hd).toReal)
        0 (b.val - a.val) (Nat.zero_le _) *
      walkPinningConditionalRenewalExpectation hd hd3 a b hab
        (fun A hA => walkPinningTiltedExpectation hd a A hA F) := by
  rw [← actual_pattern_normalizer_eq_mass hd a b hab]
  unfold walkPinningConditionalRenewalExpectation
  dsimp only
  rw [← mul_div_assoc, mul_div_cancel_left₀ _
    (conditional_renewal_normalizing_sum_pos hd hd3 a b hab).ne']
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro A _
  exact average_interval_weighted_eq_tilted_expectation hd hd3 a A.val
    (fun k hk => (A.property.1 k hk).1) F

end
end LeanPractice.PathOverlap.Internal.ChangeMeasure
