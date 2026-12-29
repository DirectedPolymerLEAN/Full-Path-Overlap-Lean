-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.AuxiliaryFiniteVolumeDefinitions
public import LeanPractice.PathOverlap.InfiniteFreeEnergies
public import LeanPractice.PathOverlap.Internal.FinitePartition
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Drafts.PathOverlap.Providers.AuxiliaryNormalizedWeightUniformBounds

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

universe u
namespace LeanPractice.PathOverlap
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
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.auxiliary_normalized_weight_uniform_bounds
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
