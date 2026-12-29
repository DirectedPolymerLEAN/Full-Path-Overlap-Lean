module

public import LeanPractice.PathOverlap.Frozen.Revised.WalkPositionAt
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import LeanPractice.PathOverlap.Frozen.Revised.WalkCollisionProbability

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def walkCollisionGreenFunction {d : ℕ} (hd : 0 < d) : ℝ≥0∞ :=
  ∑' j : ℕ+, ENNReal.ofReal (walkCollisionProbability hd (j : ℕ))

end
end LeanPractice.PathOverlap
