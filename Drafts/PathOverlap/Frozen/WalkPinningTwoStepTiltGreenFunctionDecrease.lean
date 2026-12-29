-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Drafts.PathOverlap.Providers.WalkPinningTwoStepTiltGreenFunctionDecrease
public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltEvenStartGreenFunction
public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltOddStartGreenFunction
public import LeanPractice.PathOverlap.Frozen.Revised.WalkCollisionGreenFunction

open scoped BigOperators Classical ENNReal
namespace LeanPractice.PathOverlap
public section

theorem walk_pinning_two_step_tilt_green_functions_decrease :
    ∀ {d : ℕ} (hd : 0 < d) (_hd4 : 4 ≤ d),
    ∃ c : ℝ, 0 < c ∧
      ∃ δ : ℝ, 0 < δ ∧
        ∀ (t : ℝ) (ht : 0 < t) (htd : t < (2 * (d : ℝ))⁻¹),
          t < δ →
            (walkPinningTwoStepTiltEvenStartGreenFunction hd t ht.le htd).toReal <
                (walkPinningTwoStepTiltOddStartGreenFunction hd t ht.le htd).toReal ∧
              (walkPinningTwoStepTiltOddStartGreenFunction hd t ht.le htd).toReal ≤
                (1 - c * t) * (walkCollisionGreenFunction hd).toReal :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Providers.walk_pinning_two_step_tilt_green_functions_decrease
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
