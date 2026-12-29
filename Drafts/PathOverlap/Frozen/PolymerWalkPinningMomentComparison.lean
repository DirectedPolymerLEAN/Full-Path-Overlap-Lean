-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedDisorderWeightVariance
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedPartitionFunction
public import LeanPractice.PathOverlap.Frozen.WalkPinning.PartitionFunction
import Drafts.PathOverlap.Providers.PolymerWalkPinningMomentComparison

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
universe u
namespace LeanPractice.PathOverlap
public section

theorem normalized_partition_one_add_moment_le_walk_pinning_moment : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (d : ℕ) (hd : 0 < d) (β : AdmissibleTemperature ν),
  let β₀ : ℝ≥0 := ⟨β.val, β.property.1.le⟩
  let χ := normalizedDisorderWeightVariance ν β₀ β.property.2
  χ ≠ ∞ →
    ∀ (γ : ℝ) (_hγ : 0 < γ) (_hγ1 : γ < 1)
      (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (_hIndep : iIndepFun ω P)
      (_hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ),
      Integrable (fun z => Real.rpow
        (normalizedPartitionFunction hd ν β₀ β.property.2 (fun j => ω j z) N)
        (1 + γ)) P ∧
      (∫ z, Real.rpow
        (normalizedPartitionFunction hd ν β₀ β.property.2 (fun j => ω j z) N)
        (1 + γ) ∂P) ≤
      (∑ s : WalkSteps d N, Real.rpow
        (walkPinningPartitionFunction hd (Real.log (1 + χ.toReal)) s) γ) /
          (2 * (d : ℝ)) ^ N
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Providers.normalized_partition_one_add_moment_le_walk_pinning_moment
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
