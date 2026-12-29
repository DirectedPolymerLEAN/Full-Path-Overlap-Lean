-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.Revised.WalkPositionAt
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import LeanPractice.PathOverlap.Frozen.Revised.WalkCollisionProbability
public import LeanPractice.PathOverlap.Frozen.Revised.WalkCollisionGreenFunction
import Drafts.PathOverlap.Providers.WalkCollisionGreenFunctionSpec

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace LeanPractice.PathOverlap
public section

theorem walkCollisionGreenFunction_spec : (
∀ (d : ℕ) (hd : 0 < d),
  (walkCollisionGreenFunction hd =
    ∑' j : ℕ+, ENNReal.ofReal
      ((∑ s : WalkSteps d (2 * (j : ℕ)),
        if walkPositionAt hd s (2 * (j : ℕ)) (le_refl (2 * (j : ℕ))) = 0
          then (1 : ℝ) else 0) / (2 * (d : ℝ)) ^ (2 * (j : ℕ)))) ∧
    (3 ≤ d → walkCollisionGreenFunction hd < ⊤)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.walkCollisionGreenFunction_spec
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
