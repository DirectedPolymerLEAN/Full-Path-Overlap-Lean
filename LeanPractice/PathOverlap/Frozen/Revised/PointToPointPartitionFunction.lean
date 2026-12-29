module

public import LeanPractice.PathOverlap.RevisedDefinitions
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedPartitionFunction

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def pointToPointPartitionFunction {d : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) (x : LatticeSite d) : ℝ :=
  (∑ s : WalkSteps d N,
    if walkPositionAt hd s N (le_refl N) = x then polymerPathWeight hd β ω s else 0) /
      (2 * (d : ℝ)) ^ N

end
end LeanPractice.PathOverlap
