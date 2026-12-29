module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.TiltedExpectation
public import LeanPractice.PathOverlap.Frozen.Revised.WalkCollisionGreenFunction
import LeanPractice.PathOverlap.WalkPinningConditionalLaws

/-!
# The actual interval-start marked density

The conversion underlying Berger–Toninelli (2010), (45) and (47), is finite
algebra for the existing full-horizon walk law. The start may be positive, and
the prefix, suffix and empty marked pattern remain in the original carrier.
-/

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap.Internal.ChangeMeasure

public section

/-- The actual interval-start transition product is the tilted walk mass times
the actual collision-gap product, at the original full-path normalization. -/
theorem interval_transition_product_eq_tilted_mass {d N : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) (a : Fin (N + 1))
    (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) (s : WalkSteps d N) :
    (∏ k ∈ A,
      simpleWalkTransitionProbability hd
        (k.val - (max a (walkPinningPreviousMarkedTime A k)).val)
        (walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 -
          walkPositionAt hd s (max a (walkPinningPreviousMarkedTime A k)).val
            (Nat.le_of_lt_succ (max a (walkPinningPreviousMarkedTime A k)).isLt)) /
        (walkCollisionGreenFunction hd).toReal) / (2 * (d : ℝ)) ^ N =
      (∏ k ∈ A,
        walkCollisionProbability hd
          (k.val - (max a (walkPinningPreviousMarkedTime A k)).val) /
            (walkCollisionGreenFunction hd).toReal) *
        walkPinningTiltedWalkMass hd a A hA s := by
  unfold walkPinningTiltedWalkMass
  dsimp only
  rw [← mul_div_assoc]
  apply congrArg (fun t : ℝ => t / (2 * (d : ℝ)) ^ N)
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k hk
  have hgap : 0 < k.val - (max a (walkPinningPreviousMarkedTime A k)).val := by
    change 0 < k.val - max a.val (walkPinningPreviousMarkedTime A k).val
    exact Nat.sub_pos_of_lt
      (max_lt (hA k hk) (walkPinningPreviousMarkedTime_lt A k))
  have hq := (walkCollisionProbability_pos hd
    (⟨k.val - (max a (walkPinningPreviousMarkedTime A k)).val, hgap⟩ : ℕ+)).ne'
  have hG := (walkCollisionGreenFunction_toReal_pos hd hd3).ne'
  field_simp [hq, hG]

/-- Any signed observable can be averaged with the actual interval-start marked
weight by taking its existing fixed-mark tilted expectation. -/
theorem average_interval_weighted_eq_tilted_expectation {d N : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) (a : Fin (N + 1))
    (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) (F : WalkSteps d N → ℝ) :
    (∑ s : WalkSteps d N, F s *
      ∏ k ∈ A,
        simpleWalkTransitionProbability hd
          (k.val - (max a (walkPinningPreviousMarkedTime A k)).val)
          (walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 -
            walkPositionAt hd s (max a (walkPinningPreviousMarkedTime A k)).val
              (Nat.le_of_lt_succ (max a (walkPinningPreviousMarkedTime A k)).isLt)) /
          (walkCollisionGreenFunction hd).toReal) / (2 * (d : ℝ)) ^ N =
      (∏ k ∈ A,
        walkCollisionProbability hd
          (k.val - (max a (walkPinningPreviousMarkedTime A k)).val) /
            (walkCollisionGreenFunction hd).toReal) *
        walkPinningTiltedExpectation hd a A hA F := by
  unfold walkPinningTiltedExpectation
  rw [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_div_assoc, interval_transition_product_eq_tilted_mass hd hd3 a A hA s]
  ring

end

end LeanPractice.PathOverlap.Internal.ChangeMeasure
