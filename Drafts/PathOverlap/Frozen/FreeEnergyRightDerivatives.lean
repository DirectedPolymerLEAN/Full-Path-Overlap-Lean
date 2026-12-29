-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import LeanPractice.PathOverlap.InfiniteFreeEnergies
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Topology.Order.LeftRightNhds
import Drafts.PathOverlap.Providers.FreeEnergyRightDerivatives
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
set_option linter.unusedVariables false
universe u
namespace LeanPractice.PathOverlap

public theorem exists_unique_free_energy_right_derivatives : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d)
  (β : AdmissibleTemperature ν)
  (hβ : β.val ∈ interior (integrableExpSet id ν)),
  let f : AdmissibleTemperature ν → ℝ :=
    originalFreeEnergy hd ν hmean hsecond hexp
  let F : AdmissibleTemperature ν → ℝ :=
    normalizedFreeEnergy hd ν hmean hsecond hexp
  HasDerivAt (cgf id ν) (deriv (cgf id ν) β.val) β.val ∧
  ∃! slopes : ℝ × ℝ,
    Tendsto
      (fun t : AdmissibleTemperature ν =>
        (f t - f β) / (t.val - β.val))
      (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] β.val))
      (𝓝 slopes.1) ∧
    Tendsto
      (fun t : AdmissibleTemperature ν =>
        (F t - F β) / (t.val - β.val))
      (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] β.val))
      (𝓝 slopes.2) ∧
    deriv (cgf id ν) β.val - slopes.1 = -slopes.2
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.exists_unique_free_energy_right_derivatives
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
