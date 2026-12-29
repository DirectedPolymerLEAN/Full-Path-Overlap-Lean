module

public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedPointToPointPartitionFunction
import LeanPractice.PathOverlap.Internal.FinitePartition
import Mathlib.Tactic.Positivity

/-! Point-to-point partition functions are nonnegative and vanish at every
endpoint which no finite walk can reach. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
namespace LeanPractice.PathOverlap.Internal
public section

theorem pointToPointPartitionFunction_nonneg {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) (x : LatticeSite d) :
    0 ≤ pointToPointPartitionFunction hd β ω N x := by
  unfold pointToPointPartitionFunction
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro s _
    split_ifs
    · exact (polymerPathWeight_pos hd β ω s).le
    · exact le_rfl
  · positivity

theorem normalizedPointToPointPartitionFunction_nonneg {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) (x : LatticeSite d) :
    0 ≤ normalizedPointToPointPartitionFunction hd ν β hExp ω N x := by
  exact mul_nonneg (Real.exp_pos _).le
    (pointToPointPartitionFunction_nonneg hd β ω N x)

theorem pointToPointPartitionFunction_eq_zero_of_unreachable {d : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) (x : LatticeSite d)
    (hx : ∀ s : WalkSteps d N, walkPositionAt hd s N (le_refl N) ≠ x) :
    pointToPointPartitionFunction hd β ω N x = 0 := by
  unfold pointToPointPartitionFunction
  have hsum : (∑ s : WalkSteps d N,
      if walkPositionAt hd s N (le_refl N) = x then polymerPathWeight hd β ω s else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    exact ite_eq_right (hx s)
  rw [hsum, zero_div]

theorem normalizedPointToPointPartitionFunction_eq_zero_of_unreachable {d : ℕ}
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) (x : LatticeSite d)
    (hx : ∀ s : WalkSteps d N, walkPositionAt hd s N (le_refl N) ≠ x) :
    normalizedPointToPointPartitionFunction hd ν β hExp ω N x = 0 := by
  unfold normalizedPointToPointPartitionFunction
  rw [pointToPointPartitionFunction_eq_zero_of_unreachable hd β ω N x hx, mul_zero]

end
end LeanPractice.PathOverlap.Internal
