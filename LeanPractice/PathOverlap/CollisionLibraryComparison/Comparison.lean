module

public import DirectedPolymer.ReferenceWalk.CollisionGreenFunction
public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import DirectedPolymer.RandomEnvironment.NormalizedDisorderWeightVariance
public import LeanPractice.PathOverlap.WalkCollisionDefinitions
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedDisorderWeightVariance
public import LeanPractice.PathOverlap.LibraryComparison.SimpleSymmetricPartitionFunctions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace LeanPractice.PathOverlap.Internal.CollisionLibraryComparison
public section
open LeanPractice.PathOverlap.Internal.LibraryComparison

theorem collision_probability_comparison (d : ℕ+) (n : ℕ) :
    DirectedPolymer.referenceWalkCollisionProbability
      (DirectedPolymer.simpleSymmetricStepDistribution d) n =
      ENNReal.ofReal (walkCollisionProbability d.property n) := by
  classical
  have hbase : 0 < 2 * ((d : ℕ) : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.2 d.property)
  have hcast : ENNReal.ofReal (2 * ((d : ℕ) : ℝ)) = ((2 * (d : ℕ) : ℕ) : ℝ≥0∞) := by
    have heq : 2 * ((d : ℕ) : ℝ) = ((2 * (d : ℕ) : ℕ) : ℝ) := by push_cast; rfl
    rw [heq, ENNReal.ofReal_natCast]
  let R (s t : WalkSteps (d : ℕ) n) : ℝ :=
    (if walkPositionAt d.property s n le_rfl = walkPositionAt d.property t n le_rfl
      then 1 else 0) / (2 * ((d : ℕ) : ℝ)) ^ (2 * n)
  have hR (s t : WalkSteps (d : ℕ) n) : 0 ≤ R s t := by
    dsimp only [R]
    apply div_nonneg
    · split_ifs <;> norm_num
    · exact pow_nonneg hbase.le _
  have hterm (s t : WalkSteps (d : ℕ) n) :
      DirectedPolymer.referencePathProbability (DirectedPolymer.simpleSymmetricStepDistribution d)
          (encodedWalk s) *
        DirectedPolymer.referencePathProbability (DirectedPolymer.simpleSymmetricStepDistribution d)
          (encodedWalk t) *
        (if DirectedPolymer.pathPosition 0 n 0 (encodedWalk s) ⟨n, Nat.zero_le n, le_rfl⟩ =
          DirectedPolymer.pathPosition 0 n 0 (encodedWalk t) ⟨n, Nat.zero_le n, le_rfl⟩
        then 1 else 0) = ENNReal.ofReal (R s t) := by
    rw [encoded_referenceProbability, encoded_referenceProbability,
      encoded_position s n le_rfl, encoded_position t n le_rfl]
    dsimp only [R]
    by_cases h : walkPositionAt d.property s n le_rfl = walkPositionAt d.property t n le_rfl
    · simp only [ite_eq_left h, mul_one]
      rw [ENNReal.ofReal_div_of_pos (pow_pos hbase _), ENNReal.ofReal_one,
        ENNReal.ofReal_pow hbase.le, hcast, one_div, ENNReal.inv_pow,
        ← pow_add, ← two_mul]
    · simp only [ite_eq_right h, mul_zero, zero_div, ENNReal.ofReal_zero]
  calc
    _ = ∑ s : WalkSteps (d : ℕ) n, ∑ t : WalkSteps (d : ℕ) n,
        DirectedPolymer.referencePathProbability (DirectedPolymer.simpleSymmetricStepDistribution d)
          (encodedWalk s) *
        DirectedPolymer.referencePathProbability (DirectedPolymer.simpleSymmetricStepDistribution d)
          (encodedWalk t) *
        (if DirectedPolymer.pathPosition 0 n 0 (encodedWalk s) ⟨n, Nat.zero_le n, le_rfl⟩ =
          DirectedPolymer.pathPosition 0 n 0 (encodedWalk t) ⟨n, Nat.zero_le n, le_rfl⟩
        then 1 else 0) := by
      unfold DirectedPolymer.referenceWalkCollisionProbability
      rw [sum_encoded]
      · apply Finset.sum_congr rfl
        intro s _
        apply sum_encoded
        intro b hb
        simp only [hb, mul_zero, zero_mul]
      · intro a ha
        simp only [ha, zero_mul, tsum_zero]
    _ = ∑ s : WalkSteps (d : ℕ) n, ∑ t : WalkSteps (d : ℕ) n,
        ENNReal.ofReal (R s t) := by simp_rw [hterm]
    _ = ENNReal.ofReal (∑ s : WalkSteps (d : ℕ) n, ∑ t : WalkSteps (d : ℕ) n,
        R s t) := by
      simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => hR _ t)]
      exact (ENNReal.ofReal_sum_of_nonneg (fun s _ => Finset.sum_nonneg
        (fun t _ => hR s t))).symm
    _ = ENNReal.ofReal (walkCollisionProbability d.property n) := by
      congr 1
      dsimp only [R]
      simp_rw [← Finset.sum_div]
      rfl

theorem collision_probability_and_green_comparison : (
∀ (d : ℕ+),
  (∀ n : ℕ,
    DirectedPolymer.referenceWalkCollisionProbability
      (DirectedPolymer.simpleSymmetricStepDistribution d) n =
      ENNReal.ofReal (walkCollisionProbability d.property n)) ∧
  DirectedPolymer.referenceWalkCollisionGreenFunction
    (DirectedPolymer.simpleSymmetricStepDistribution d) =
    walkCollisionGreenFunction d.property
) := by
  intro d
  refine ⟨collision_probability_comparison d, ?_⟩
  unfold DirectedPolymer.referenceWalkCollisionGreenFunction walkCollisionGreenFunction
  apply tsum_congr
  intro j
  exact collision_probability_comparison d j.val

theorem variance_comparison : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun r : ℝ => Real.exp ((β : ℝ) * r)) ν),
  DirectedPolymer.normalizedDisorderWeightVariance ν (β : ℝ) hExp =
    normalizedDisorderWeightVariance ν β hExp
) := by
  intro ν _ β hExp
  rfl

end
end LeanPractice.PathOverlap.Internal.CollisionLibraryComparison
