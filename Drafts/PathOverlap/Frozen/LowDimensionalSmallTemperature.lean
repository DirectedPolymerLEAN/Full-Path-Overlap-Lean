-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.InfiniteFreeEnergies
import Drafts.PathOverlap.Providers.LowDimensionalSmallTemperature

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace LeanPractice.PathOverlap
public section

theorem normalized_free_energy_neg_for_small_temperature_of_dimension_le_two : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d) (_hd2 : d ≤ 2),
  ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ β : AdmissibleTemperature ν, β.val ≤ β₀ →
      normalizedFreeEnergy hd ν hmean hsecond hexp β < 0
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Providers.normalized_free_energy_neg_for_small_temperature_of_dimension_le_two
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
