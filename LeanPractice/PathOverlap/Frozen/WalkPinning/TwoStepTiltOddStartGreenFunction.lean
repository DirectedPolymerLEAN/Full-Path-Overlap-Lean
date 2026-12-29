module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltOddStartReturnProbability
public import Mathlib.Topology.Instances.ENNReal.Lemmas

open scoped BigOperators Classical ENNReal
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def walkPinningTwoStepTiltOddStartGreenFunction {d : ℕ}
    (hd : 0 < d) (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) : ℝ≥0∞ :=
  ∑' n : ℕ+, ENNReal.ofReal
    (walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd (n : ℕ))

end
end LeanPractice.PathOverlap
