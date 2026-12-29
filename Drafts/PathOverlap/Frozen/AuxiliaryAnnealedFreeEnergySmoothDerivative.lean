-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.AuxiliaryFiniteVolumeDefinitions
public import LeanPractice.PathOverlap.InfiniteFreeEnergies
public import LeanPractice.PathOverlap.Internal.FinitePartition
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Drafts.PathOverlap.Providers.AuxiliaryAnnealedFreeEnergySmoothDerivative

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

universe u
namespace LeanPractice.PathOverlap
public section

public theorem auxiliary_annealed_free_energy_smooth_derivative : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (auxiliaryAnnealedFreeEnergy ν β) ∧
      ∀ t : ℝ,
        HasDerivAt (auxiliaryAnnealedFreeEnergy ν β)
          (∫ x, boundedDisorderObservable x * auxiliaryNormalizedWeight ν β t x ∂ν) t ∧
        |∫ x, boundedDisorderObservable x * auxiliaryNormalizedWeight ν β t x ∂ν| ≤ 1
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.auxiliary_annealed_free_energy_smooth_derivative
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
