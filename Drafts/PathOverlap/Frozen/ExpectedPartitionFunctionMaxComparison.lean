-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.PartitionMaxima
public import LeanPractice.PathOverlap.NormalizedDisorder
public import LeanPractice.PathOverlap.WalkCollisionDefinitions
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
import Drafts.PathOverlap.Providers.ExpectedPartitionFunctionMaxComparison

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
universe u
namespace LeanPractice.PathOverlap
public section

theorem expected_normalized_partition_function_max_le_point_to_point_max : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
  (d : ℕ) (hd : 0 < d) (_hd3 : 3 ≤ d)
  (_hχG : 1 < normalizedDisorderWeightVariance ν β hExp * walkCollisionGreenFunction hd),
  ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (_hIndep : iIndepFun ω P)
      (_hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ+),
      Integrable (fun z => normalizedPartitionFunctionMax hd ν β hExp
        (fun j => ω j z) (N : ℕ)) P ∧
      Integrable (fun z => normalizedPointToPointPartitionFunctionMax hd ν β hExp
        (fun j => ω j z) (N : ℕ)) P ∧
      (∫ z, normalizedPartitionFunctionMax hd ν β hExp
        (fun j => ω j z) (N : ℕ) ∂P) ≤
        C * (∫ z, normalizedPointToPointPartitionFunctionMax hd ν β hExp
          (fun j => ω j z) (N : ℕ) ∂P)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.expected_normalized_partition_function_max_le_point_to_point_max
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
