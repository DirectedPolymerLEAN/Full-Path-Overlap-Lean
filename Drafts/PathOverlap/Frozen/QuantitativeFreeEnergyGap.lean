-- FROZEN_ANCHOR_PREFIX_BEGIN
module
import Drafts.PathOverlap.Providers.QuantitativeFreeEnergyGap
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Order.LeftRightNhds
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFreeEnergy
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u v
namespace LeanPractice.PathOverlap
public section

theorem quantitative_free_energy_derivative_gap_and_comparison : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (βmin βmax : ℝ) (_hmin : 0 < βmin) (_hmax : βmin ≤ βmax)
  (_hfin : βmax ∈ integrableExpSet id ν),
  ∃ c : ℝ, 0 < c ∧
    ∀ (d : ℕ) (hd : 0 < d),
    let f := originalFreeEnergy hd ν hmean hsecond hexp
    let F := normalizedFreeEnergy hd ν hmean hsecond hexp
    (∀ β : AdmissibleTemperature ν,
      β.val ∈ Icc βmin βmax → β.val ∈ interior (integrableExpSet id ν) →
      ∃! slopes : ℝ × ℝ,
        Tendsto
          (fun t : AdmissibleTemperature ν => (f t - f β) / (t.val - β.val))
          (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] β.val))
          (𝓝 slopes.1) ∧
        Tendsto
          (fun t : AdmissibleTemperature ν => (F t - F β) / (t.val - β.val))
          (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] β.val))
          (𝓝 slopes.2) ∧
        deriv (cgf id ν) β.val - slopes.1 = -slopes.2 ∧
        c * (-F β) ≤ -slopes.2) ∧
    (∀ β β' : AdmissibleTemperature ν,
      β.val ∈ Icc βmin βmax → β'.val ∈ Icc βmin βmax → β.val < β'.val →
      Real.exp (-c * (β'.val - β.val)) * F β' ≤ F β)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.quantitative_free_energy_derivative_gap_and_comparison
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
