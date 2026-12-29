-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.AuxiliaryFreeEnergies
public import LeanPractice.PathOverlap.RevisedDefinitions
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.LeftRightNhds
import Drafts.PathOverlap.Providers.AuxiliaryFreeEnergyGapBound

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

universe u
namespace LeanPractice.PathOverlap
public section

theorem auxiliary_normalized_free_energy_gap_bound : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0)
    (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧
      Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (β : AdmissibleTemperature ν) (τ : ℝ)
    (_hτ : 0 < τ) (_hτβ : τ < β.val),
    ∃ c : ℝ, 0 < c ∧
    ∀ (ε : ℝ) (_hε : 0 < ε), ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (hd : 0 < d),
    let f : ℝ → ℝ := auxiliaryFreeEnergy hd ν hmean hsecond hexp β
    let F : ℝ → ℝ := auxiliaryNormalizedFreeEnergy hd ν hmean hsecond hexp β
    ∀ (t : ℝ), t ∈ Set.Icc (-τ) τ → DifferentiableAt ℝ f t →
      -F t ≤ ε + (C / c) *
        (deriv (auxiliaryAnnealedFreeEnergy ν β) t - deriv f t)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.auxiliary_normalized_free_energy_gap_bound
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
