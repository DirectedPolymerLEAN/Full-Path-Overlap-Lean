-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Drafts.PathOverlap.Providers.WalkPinningTwoStepTiltGreenFunctionSpec
public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltEvenStartGreenFunction
public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltOddStartGreenFunction

open scoped BigOperators Classical ENNReal
namespace LeanPractice.PathOverlap
public section

theorem walk_pinning_two_step_tilt_green_functions_pos_finite {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    0 < walkPinningTwoStepTiltEvenStartGreenFunction hd t ht0 htd ∧
      walkPinningTwoStepTiltEvenStartGreenFunction hd t ht0 htd ≠ ∞ ∧
      0 < walkPinningTwoStepTiltOddStartGreenFunction hd t ht0 htd ∧
      walkPinningTwoStepTiltOddStartGreenFunction hd t ht0 htd ≠ ∞ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Providers.walk_pinning_two_step_tilt_green_functions_pos_finite hd hd3 t ht0 htd
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
