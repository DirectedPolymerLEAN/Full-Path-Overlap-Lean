module

public import LeanPractice.PathOverlap.AuxiliaryFiniteVolumeDefinitions
public import LeanPractice.PathOverlap.InfiniteFreeEnergies
public import LeanPractice.PathOverlap.Internal.FinitePartition
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import LeanPractice.PathOverlap.Internal.AuxiliaryAnnealedCalculus

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

universe u
namespace LeanPractice.PathOverlap.Internal
public section

public theorem auxiliary_annealed_free_energy_smooth_derivative : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (auxiliaryAnnealedFreeEnergy ν β) ∧
      ∀ t : ℝ,
        HasDerivAt (auxiliaryAnnealedFreeEnergy ν β)
          (∫ x, boundedDisorderObservable x * auxiliaryNormalizedWeight ν β t x ∂ν) t ∧
        |∫ x, boundedDisorderObservable x * auxiliaryNormalizedWeight ν β t x ∂ν| ≤ 1
) := by
  intro ν _ β
  refine ⟨contDiff_auxiliaryAnnealedFreeEnergy ν β, ?_⟩
  intro t
  exact ⟨hasDerivAt_auxiliaryAnnealedFreeEnergy ν β t,
    abs_integral_boundedDisorderObservable_mul_auxiliaryNormalizedWeight_le_one ν β t⟩

end
end LeanPractice.PathOverlap.Internal
