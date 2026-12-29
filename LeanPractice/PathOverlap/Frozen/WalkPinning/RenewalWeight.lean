module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.TransitionProbability
public import LeanPractice.PathOverlap.Frozen.Revised.WalkCollisionProbability

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def walkPinningRenewalWeight {d : ℕ}
    (hd : 0 < d) (z : ℝ) (N : ℕ) (x : LatticeSite d) : ℝ :=
  z * simpleWalkTransitionProbability hd N x / walkCollisionProbability hd N

end
end LeanPractice.PathOverlap
