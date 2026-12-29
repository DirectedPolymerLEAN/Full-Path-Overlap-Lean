-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.InfiniteFreeEnergies
public import LeanPractice.PathOverlap.RevisedDefinitions
public import LeanPractice.PathOverlap.NormalizedDisorder
public import LeanPractice.PathOverlap.WalkCollisionDefinitions
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedPartitionFunction
import Drafts.PathOverlap.Providers.FiniteBlockFreeEnergyCriterion

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
universe u
namespace LeanPractice.PathOverlap
public section

theorem normalized_free_energy_le_of_small_sqrt_moment : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d) (β : AdmissibleTemperature ν)
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P)
  (_hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ+),
  let β₀ : ℝ≥0 := ⟨β.val, β.property.1.le⟩
  (∫ z, Real.sqrt (normalizedPartitionFunction hd ν β₀ β.property.2
    (fun j => ω j z) (N : ℕ)) ∂P) ≤
      1 / (Real.sqrt 2 * (2 * (N : ℝ) + 1) ^ d) →
  normalizedFreeEnergy hd ν hmean hsecond hexp β ≤ -Real.log 2 / (N : ℝ)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.normalized_free_energy_le_of_small_sqrt_moment
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
