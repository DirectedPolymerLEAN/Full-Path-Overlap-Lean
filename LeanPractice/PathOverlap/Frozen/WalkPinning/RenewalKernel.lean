module

public import LeanPractice.PathOverlap.Frozen.Revised.WalkCollisionProbability
public import LeanPractice.PathOverlap.Frozen.Revised.WalkCollisionGreenFunction

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def walkPinningRenewalKernel {d : ℕ}
    (hd : 0 < d) (_hd3 : 3 ≤ d) (n : ℕ+) : ℝ :=
  walkCollisionProbability hd (n : ℕ) / (walkCollisionGreenFunction hd).toReal

end
end LeanPractice.PathOverlap
