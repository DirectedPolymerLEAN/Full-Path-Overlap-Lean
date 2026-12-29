module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.TransitionProbability
public import LeanPractice.PathOverlap.Frozen.Revised.WalkCollisionGreenFunction
public import LeanPractice.PathOverlap.Frozen.WalkPinning.PreviousMarkedTime

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def walkPinningMarkedWeight {d N : ℕ}
    (hd : 0 < d) (_hd3 : 3 ≤ d) (z : ℝ) (s : WalkSteps d N)
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) : ℝ :=
  ∏ k ∈ A,
    (z / (walkCollisionGreenFunction hd).toReal) *
      simpleWalkTransitionProbability hd
        (k.val - (walkPinningPreviousMarkedTime A k).val)
        (walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 -
          walkPositionAt hd s (walkPinningPreviousMarkedTime A k).val
            (Nat.le_of_lt_succ (walkPinningPreviousMarkedTime A k).isLt))
end
end LeanPractice.PathOverlap
