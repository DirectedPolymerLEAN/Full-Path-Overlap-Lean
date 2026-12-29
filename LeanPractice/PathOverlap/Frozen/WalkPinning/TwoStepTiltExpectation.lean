module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltDensity

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def walkPinningTwoStepTiltExpectation {d N : ℕ}
    (hd : 0 < d) (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (F : WalkSteps d N → ℝ) : ℝ :=
  (∑ s : WalkSteps d N, walkPinningTwoStepTiltDensity hd t ht0 htd s * F s) /
    (2 * (d : ℝ)) ^ N

end
end LeanPractice.PathOverlap
