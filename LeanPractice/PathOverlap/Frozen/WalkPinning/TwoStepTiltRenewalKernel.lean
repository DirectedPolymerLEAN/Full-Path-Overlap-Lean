module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltEvenStartGreenFunction
public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltOddStartGreenFunction

open scoped BigOperators Classical ENNReal
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def walkPinningTwoStepTiltRenewalKernel {d : ℕ}
    (hd : 0 < d) (_hd3 : 3 ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (i j : ℕ) (_hij : i < j) : ℝ :=
  if Even i then
    walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd (j - i) /
      (walkPinningTwoStepTiltEvenStartGreenFunction hd t ht0 htd).toReal
  else
    walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd (j - i) /
      (walkPinningTwoStepTiltOddStartGreenFunction hd t ht0 htd).toReal

end
end LeanPractice.PathOverlap
