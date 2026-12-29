module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.CoarsePartitionFunction
public import LeanPractice.PathOverlap.Frozen.WalkPinning.TiltedExpectation
import LeanPractice.PathOverlap.WalkPinningConditionalLaws

/-!
# The weighted coarse average as a sum over actual marked patterns

This finite-sum identity uses the existing coarse partition function and fixed-mark
tilted expectation. It retains both the terminal-mark and exact visited-block
conditions from Berger–Toninelli (2010), (16)–(20). The density conversion is the
finite-law identity underlying (45) and (47); no block-independence assertion or
asymptotic estimate is used here.
-/

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal.ChangeMeasure

public section

/-- Weighting the actual coarse partition function by any signed finite observable
gives the exact sum of its fixed-mark tilted expectations. -/
theorem average_coarse_weighted_eq_pattern_tilted_sum {d N : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) (z : ℝ) (L : ℕ+) (I : Finset ℕ+)
    (F : WalkSteps d N → ℝ) :
    (∑ s : WalkSteps d N, F s * walkPinningCoarsePartitionFunction hd hd3 z L s I) /
        (2 * (d : ℝ)) ^ N =
      ∑ A : Finset ↥(Finset.Icc (1 : ℕ) N),
        if A.sup (fun k => k.val) = N ∧ walkPinningVisitedBlocks L A = I then
          z ^ A.card *
            (∏ k ∈ A,
              walkCollisionProbability hd (k.val - (walkPinningPreviousMarkedTime A k).val) /
                (walkCollisionGreenFunction hd).toReal) *
            walkPinningTiltedExpectation hd (0 : Fin (N + 1)) A
              (fun k _ => Nat.lt_of_lt_of_le Nat.zero_lt_one
                (Finset.mem_Icc.mp k.property).1) F
        else 0 := by
  unfold walkPinningCoarsePartitionFunction
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hA : A.sup (fun k => k.val) = N ∧ walkPinningVisitedBlocks L A = I
  · simp only [ite_eq_left hA]
    calc
      (∑ s : WalkSteps d N, F s * walkPinningMarkedWeight hd hd3 z s A) /
          (2 * (d : ℝ)) ^ N =
        z ^ A.card *
          ((∑ s : WalkSteps d N, walkPinningMarkedWeight hd hd3 1 s A * F s) /
            (2 * (d : ℝ)) ^ N) := by
          rw [← mul_div_assoc, Finset.mul_sum]
          apply congrArg (fun t : ℝ => t / (2 * (d : ℝ)) ^ N)
          apply Finset.sum_congr rfl
          intro s _
          rw [Providers.marked_weight_parameter_factor hd hd3 z]
          ring
      _ = _ := by
        rw [← Providers.tilted_expectation_marked_average hd hd3 A
          (fun k _ => Nat.lt_of_lt_of_le Nat.zero_lt_one
            (Finset.mem_Icc.mp k.property).1) F]
        unfold Providers.renewalChainWeight
        ring
  · simp only [ite_eq_right hA, mul_zero, Finset.sum_const_zero, zero_div]

end

end LeanPractice.PathOverlap.Internal.ChangeMeasure
