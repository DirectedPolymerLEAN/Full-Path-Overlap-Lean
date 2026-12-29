module

public import LeanPractice.PathOverlap.Frozen.Revised.WalkPositionAt

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def simpleWalkTransitionProbability {d : ℕ}
    (hd : 0 < d) (N : ℕ) (x : LatticeSite d) : ℝ :=
  (∑ s : WalkSteps d N,
    if walkPositionAt hd s N (le_refl N) = x then (1 : ℝ) else 0) /
      (2 * (d : ℝ)) ^ N

end
end LeanPractice.PathOverlap
