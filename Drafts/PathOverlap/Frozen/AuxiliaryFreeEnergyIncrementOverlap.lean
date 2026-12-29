-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.AuxiliaryFiniteVolumeDefinitions
public import LeanPractice.PathOverlap.Internal.FinitePartition
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Drafts.PathOverlap.Providers.AuxiliaryFreeEnergyIncrementOverlap

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

universe u
namespace LeanPractice.PathOverlap
public section

theorem auxiliary_normalized_free_energy_increment_le_expected_overlap : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (_hmean : (∫ x, x ∂ν) = 0)
    (_hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧
      Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (β : AdmissibleTemperature ν) (τ : ℝ)
    (_hτ : 0 < τ) (_hτβ : τ < β.val)
    (ε : ℝ) (_hε : 0 < ε),
    ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (hd : 0 < d)
      (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (_hIndep : iIndepFun ω P)
      (hLaw : ∀ j, IdentDistrib (ω j) id P ν),
    let hν : Integrable id ν := Internal.integrable_disorder_id hexp
    let b : ℝ≥0 := ⟨β.val, β.property.1.le⟩
    let F : ℕ → ℝ → ℝ := fun n t =>
      if hn : 0 < n then
        auxiliaryNormalizedFiniteFreeEnergy hd ν P ω hν hLaw ⟨n, hn⟩ β t
      else 0
    ∀ (N : ℕ+) (t : ℝ), t ∈ Set.Icc (-τ) τ →
      Integrable (fun z => auxiliaryOverlap hd b (fun j => ω j z) N t) P ∧
      ((N.val : ℝ) - 1) * F (N.val - 1) t - (N.val : ℝ) * F N.val t ≤
        ε + C * (∫ z, auxiliaryOverlap hd b (fun j => ω j z) N t ∂P)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.auxiliary_normalized_free_energy_increment_le_expected_overlap
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
