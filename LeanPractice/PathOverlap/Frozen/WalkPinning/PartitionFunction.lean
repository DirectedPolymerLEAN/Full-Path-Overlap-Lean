module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.CollisionCount
public import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def walkPinningPartitionFunction {d N : ℕ}
    (hd : 0 < d) (h : ℝ) (s : WalkSteps d N) : ℝ :=
  (∑ t : WalkSteps d N, Real.exp (h * (walkCollisionCount hd s t : ℝ))) /
    (2 * (d : ℝ)) ^ N

end
end LeanPractice.PathOverlap
