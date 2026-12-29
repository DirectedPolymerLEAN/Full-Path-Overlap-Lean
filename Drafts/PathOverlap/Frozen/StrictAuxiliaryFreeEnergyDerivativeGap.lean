-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.AuxiliaryFreeEnergies
public import LeanPractice.PathOverlap.RevisedDefinitions
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.LeftRightNhds
import Drafts.PathOverlap.Providers.StrictAuxiliaryFreeEnergyDerivativeGap

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

universe u
namespace LeanPractice.PathOverlap
public section

theorem strict_auxiliary_free_energy_right_derivative_gap : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0)
    (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧
      Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (d : ℕ) (hd : 0 < d) (β : AdmissibleTemperature ν),
    let f : ℝ → ℝ := auxiliaryFreeEnergy hd ν hmean hsecond hexp β
    let F : ℝ → ℝ := auxiliaryNormalizedFreeEnergy hd ν hmean hsecond hexp β
    normalizedFreeEnergy hd ν hmean hsecond hexp β < 0 →
    ∃! slopes : ℝ × ℝ,
      Tendsto (fun t : ℝ => (f t - f 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 slopes.1) ∧
      Tendsto (fun t : ℝ => (F t - F 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 slopes.2) ∧
      deriv (auxiliaryAnnealedFreeEnergy ν β) 0 - slopes.1 = -slopes.2 ∧
      |slopes.2| = deriv (auxiliaryAnnealedFreeEnergy ν β) 0 - slopes.1 ∧
      0 < deriv (auxiliaryAnnealedFreeEnergy ν β) 0 - slopes.1
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.strict_auxiliary_free_energy_right_derivative_gap
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
