-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.AuxiliaryFiniteVolumeDefinitions
public import LeanPractice.PathOverlap.Internal.FinitePartition
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Drafts.PathOverlap.Providers.AuxiliaryFreeEnergyDerivativeOverlap

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

universe u
namespace LeanPractice.PathOverlap
public section

theorem expected_auxiliary_overlap_le_neg_normalized_finite_free_energy_deriv : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (_hmean : (∫ x, x ∂ν) = 0)
    (_hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧
      Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (β : AdmissibleTemperature ν) (τ : ℝ)
    (_hτ : 0 < τ) (_hτβ : τ < β.val),
    ∃ c : ℝ, 0 < c ∧
    ∀ (d : ℕ) (hd : 0 < d)
      (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (_hIndep : iIndepFun ω P)
      (hLaw : ∀ j, IdentDistrib (ω j) id P ν),
    let hν : Integrable id ν := Internal.integrable_disorder_id hexp
    let b : ℝ≥0 := ⟨β.val, β.property.1.le⟩
    ∀ (N : ℕ+) (t : ℝ), t ∈ Set.Icc (-τ) τ →
      Integrable (fun z => auxiliaryOverlap hd b (fun j => ω j z) N t) P ∧
      DifferentiableAt ℝ
        (auxiliaryNormalizedFiniteFreeEnergy hd ν P ω hν hLaw N β) t ∧
      c * (∫ z, auxiliaryOverlap hd b (fun j => ω j z) N t ∂P) ≤
        -deriv (auxiliaryNormalizedFiniteFreeEnergy hd ν P ω hν hLaw N β) t
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.expected_auxiliary_overlap_le_neg_normalized_finite_free_energy_deriv
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
