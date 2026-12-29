-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.ReferenceWalk.CollisionGreenFunction
public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import DirectedPolymer.RandomEnvironment.NormalizedDisorderWeightVariance
public import LeanPractice.PathOverlap.WalkCollisionDefinitions
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedDisorderWeightVariance
import LeanPractice.PathOverlap.CollisionLibraryComparison.Providers.LibraryCollisionGreenFunctionComparison

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace LeanPractice.PathOverlap
public section

theorem library_collisionProbability_and_collisionGreenFunction_eq : (
∀ (d : ℕ+),
  (∀ n : ℕ,
    DirectedPolymer.referenceWalkCollisionProbability
      (DirectedPolymer.simpleSymmetricStepDistribution d) n =
      ENNReal.ofReal (walkCollisionProbability d.property n)) ∧
  DirectedPolymer.referenceWalkCollisionGreenFunction
    (DirectedPolymer.simpleSymmetricStepDistribution d) =
    walkCollisionGreenFunction d.property
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.CollisionLibraryComparison.library_collisionProbability_and_collisionGreenFunction_eq
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
