module

public import LeanPractice.PathOverlap.CollisionLibraryComparison.Comparison

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace LeanPractice.PathOverlap.Internal.CollisionLibraryComparison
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
) := by
  exact LeanPractice.PathOverlap.Internal.CollisionLibraryComparison.collision_probability_and_green_comparison

end
end LeanPractice.PathOverlap.Internal.CollisionLibraryComparison
