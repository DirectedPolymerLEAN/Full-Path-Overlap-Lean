-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.ReferenceWalk.CollisionGreenFunction
public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import DirectedPolymer.RandomEnvironment.NormalizedDisorderWeightVariance
public import LeanPractice.PathOverlap.WalkCollisionDefinitions
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedDisorderWeightVariance
import LeanPractice.PathOverlap.CollisionLibraryComparison.Providers.LibraryNormalizedDisorderWeightVarianceComparison

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace LeanPractice.PathOverlap
public section

theorem library_normalizedDisorderWeightVariance_eq : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun r : ℝ => Real.exp ((β : ℝ) * r)) ν),
  DirectedPolymer.normalizedDisorderWeightVariance ν (β : ℝ) hExp =
    normalizedDisorderWeightVariance ν β hExp
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.CollisionLibraryComparison.library_normalizedDisorderWeightVariance_eq
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
