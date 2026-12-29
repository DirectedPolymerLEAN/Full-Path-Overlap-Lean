module

public import LeanPractice.PathOverlap.RevisedDefinitions
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedPartitionFunction
public import LeanPractice.PathOverlap.Frozen.Revised.PointToPointPartitionFunction

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def normalizedPointToPointPartitionFunction {d : ℕ}
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (_hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) (x : LatticeSite d) : ℝ :=
  Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) *
    pointToPointPartitionFunction hd β ω N x

end
end LeanPractice.PathOverlap
