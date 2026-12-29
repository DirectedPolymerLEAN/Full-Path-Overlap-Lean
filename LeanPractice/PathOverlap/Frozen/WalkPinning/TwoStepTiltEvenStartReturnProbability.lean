module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltExpectation

open scoped BigOperators Classical ENNReal
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def walkPinningTwoStepTiltEvenStartReturnProbability {d : ℕ}
    (hd : 0 < d) (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (n : ℕ) : ℝ :=
  walkPinningTwoStepTiltExpectation hd t ht0 htd
    (fun s : WalkSteps d n =>
      simpleWalkTransitionProbability hd n (walkPositionAt hd s n le_rfl))

end
end LeanPractice.PathOverlap
