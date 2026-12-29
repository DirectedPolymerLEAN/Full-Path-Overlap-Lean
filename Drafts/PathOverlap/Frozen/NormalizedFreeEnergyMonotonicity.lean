-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.InfiniteFreeEnergies
import Drafts.PathOverlap.Providers.NormalizedFreeEnergyMonotonicity

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace LeanPractice.PathOverlap
public section

theorem normalized_free_energy_le_of_temperature_le : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d) (β₁ β₂ : AdmissibleTemperature ν),
  β₁.val ≤ β₂.val →
    normalizedFreeEnergy hd ν hmean hsecond hexp β₂ ≤
      normalizedFreeEnergy hd ν hmean hsecond hexp β₁
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Providers.normalized_free_energy_le_of_temperature_le
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
