-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.RevisedDefinitions
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedPartitionFunction
public import LeanPractice.PathOverlap.Frozen.Revised.PointToPointPartitionFunction
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedPointToPointPartitionFunction
import Drafts.PathOverlap.Providers.NormalizedPartitionFunctionMaxima

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap
public section

theorem exists_unique_normalized_partition_function_maxima : (
∀ (d : ℕ) (hd : 0 < d)
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
  (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ),
  ∃! m : ℝ × ℝ,
    (∀ n : ℕ, n ≤ N → normalizedPartitionFunction hd ν β hExp ω n ≤ m.1) ∧
    (∃ n : ℕ, n ≤ N ∧ normalizedPartitionFunction hd ν β hExp ω n = m.1) ∧
    (∀ n : ℕ, n ≤ N → ∀ x : LatticeSite d,
      normalizedPointToPointPartitionFunction hd ν β hExp ω n x ≤ m.2) ∧
    (∃ n : ℕ, n ≤ N ∧ ∃ x : LatticeSite d,
      normalizedPointToPointPartitionFunction hd ν β hExp ω n x = m.2)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.exists_unique_normalized_partition_function_maxima
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
