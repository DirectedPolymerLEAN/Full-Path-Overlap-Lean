-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.Frozen.Revised.WalkPositionAt

import Drafts.PathOverlap.Providers.WalkMaximalDisplacement

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap
public section

theorem walk_maximal_displacement_le : (
∀ (d : ℕ) (hd : 0 < d) (n : ℕ+) (R : ℝ) (_hR : 0 < R),
  (∑ s : WalkSteps d n.val,
    if ∃ (i : ℕ) (hi : i ≤ n.val) (j : Fin d),
      R ≤ |(walkPositionAt hd s i hi j : ℝ)|
    then (1 : ℝ) else 0) / (2 * (d : ℝ)) ^ n.val ≤
      (n.val : ℝ) / R ^ 2
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.walk_maximal_displacement_le
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
