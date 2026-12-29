-- FROZEN_ANCHOR_PREFIX_BEGIN
module
import Drafts.PathOverlap.Providers.BoundedDisorderFreeEnergyComparison

public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFiniteFreeEnergy
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFreeEnergy
public import Mathlib.Topology.Order.LeftRightNhds

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap
public section

theorem bounded_disorder_free_energy_comparison_and_right_derivative : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (_hbdd : ∃ B : ℝ, ∀ᵐ x ∂ν, |x| ≤ B)
  (βmin βmax : ℝ) (_hmin : 0 < βmin) (_hmax : βmin ≤ βmax),
  ∃ c r : ℝ, 0 < c ∧ 0 < r ∧
    ∀ (d : ℕ) (hd : 0 < d),
    let F := normalizedFreeEnergy hd ν hmean hsecond hexp
    (∀ β β' : AdmissibleTemperature ν,
      β.val ∈ Icc βmin βmax → β'.val ∈ Icc βmin βmax →
      0 < β'.val - β.val → β'.val - β.val ≤ r →
      1 - c * (β'.val - β.val) ∈ Ioo (0 : ℝ) 1 ∧
      (1 - c * (β'.val - β.val)) * F β' ≤ F β) ∧
    (∀ β : AdmissibleTemperature ν, β.val ∈ Icc βmin βmax → F β < 0 →
      ∃! m : ℝ, Tendsto
        (fun t : AdmissibleTemperature ν => (F t - F β) / (t.val - β.val))
        (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] β.val)) (𝓝 m) ∧
        m ≤ c * F β ∧ c * F β < 0)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.bounded_disorder_free_energy_comparison_and_right_derivative
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
