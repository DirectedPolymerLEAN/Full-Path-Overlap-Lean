module

public import LeanPractice.PathOverlap.Frozen.Revised.WalkPositionAt
public import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def walkCollisionProbability {d : ℕ} (hd : 0 < d)
    (N : ℕ) : ℝ :=
  (∑ s : WalkSteps d N, ∑ t : WalkSteps d N,
    if walkPositionAt hd s N (le_refl N) = walkPositionAt hd t N (le_refl N)
      then (1 : ℝ) else 0) / (2 * (d : ℝ)) ^ (2 * N)

end
end LeanPractice.PathOverlap
