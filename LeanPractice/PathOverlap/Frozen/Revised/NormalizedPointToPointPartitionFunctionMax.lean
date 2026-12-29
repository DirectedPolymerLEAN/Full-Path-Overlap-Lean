module

public import Drafts.PathOverlap.Frozen.NormalizedPartitionFunctionMaxima

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def normalizedPointToPointPartitionFunctionMax {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) : ℝ :=
  (Classical.choose
    (exists_unique_normalized_partition_function_maxima d hd ν β hExp ω N)).2

end
end LeanPractice.PathOverlap
