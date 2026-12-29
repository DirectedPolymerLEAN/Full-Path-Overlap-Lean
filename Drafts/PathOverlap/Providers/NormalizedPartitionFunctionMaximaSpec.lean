module

public import Drafts.PathOverlap.Frozen.NormalizedPartitionFunctionMaxima
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedPartitionFunctionMax
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedPointToPointPartitionFunctionMax

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem normalizedPartitionFunctionMaxima_spec : (
∀ (d : ℕ) (hd : 0 < d)
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
  (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ),
  let m : ℝ × ℝ :=
    (normalizedPartitionFunctionMax hd ν β hExp ω N,
      normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N)
  ((∀ n : ℕ, n ≤ N → normalizedPartitionFunction hd ν β hExp ω n ≤ m.1) ∧
      (∃ n : ℕ, n ≤ N ∧ normalizedPartitionFunction hd ν β hExp ω n = m.1) ∧
      (∀ n : ℕ, n ≤ N → ∀ x : LatticeSite d,
        normalizedPointToPointPartitionFunction hd ν β hExp ω n x ≤ m.2) ∧
      (∃ n : ℕ, n ≤ N ∧ ∃ x : LatticeSite d,
        normalizedPointToPointPartitionFunction hd ν β hExp ω n x = m.2)) ∧
    ∀ y : ℝ × ℝ,
      ((∀ n : ℕ, n ≤ N → normalizedPartitionFunction hd ν β hExp ω n ≤ y.1) ∧
      (∃ n : ℕ, n ≤ N ∧ normalizedPartitionFunction hd ν β hExp ω n = y.1) ∧
      (∀ n : ℕ, n ≤ N → ∀ x : LatticeSite d,
        normalizedPointToPointPartitionFunction hd ν β hExp ω n x ≤ y.2) ∧
      (∃ n : ℕ, n ≤ N ∧ ∃ x : LatticeSite d,
        normalizedPointToPointPartitionFunction hd ν β hExp ω n x = y.2)) → y = m
) := by
  intro d hd ν _ β hExp ω N
  exact Classical.choose_spec
    (exists_unique_normalized_partition_function_maxima d hd ν β hExp ω N)

end
end LeanPractice.PathOverlap.Internal
