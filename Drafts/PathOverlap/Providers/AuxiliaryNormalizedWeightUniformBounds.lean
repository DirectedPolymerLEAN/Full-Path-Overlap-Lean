module

public import LeanPractice.PathOverlap.AuxiliaryFiniteVolumeDefinitions
public import LeanPractice.PathOverlap.InfiniteFreeEnergies
public import LeanPractice.PathOverlap.Internal.FinitePartition
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import LeanPractice.PathOverlap.Internal.AuxiliaryWeightBounds

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

universe u
namespace LeanPractice.PathOverlap.Internal
public section

public theorem auxiliary_normalized_weight_uniform_bounds : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν)
    (τ : ℝ) (_hτ : 0 < τ) (_hτβ : τ < β.val)
    (t : ℝ) (_ht : t ∈ Set.Icc (-τ) τ) (x : ℝ),
    Real.exp (-2 * τ) * auxiliaryNormalizedWeight ν β 0 x ≤
        auxiliaryNormalizedWeight ν β t x ∧
    auxiliaryNormalizedWeight ν β t x ≤
        Real.exp (2 * τ) * auxiliaryNormalizedWeight ν β 0 x ∧
    max (-Real.log (auxiliaryNormalizedWeight ν β t x)) 0 ≤
        β.val * |x| + |auxiliaryAnnealedFreeEnergy ν β 0| + 2 * τ
) := by
  intro ν _ β τ hτ _ t ht x
  exact ⟨auxiliaryNormalizedWeight_lower ν β τ t x ht,
    auxiliaryNormalizedWeight_upper ν β τ t x ht,
    negative_log_auxiliaryNormalizedWeight_le ν β τ hτ.le t x ht⟩

end
end LeanPractice.PathOverlap.Internal
