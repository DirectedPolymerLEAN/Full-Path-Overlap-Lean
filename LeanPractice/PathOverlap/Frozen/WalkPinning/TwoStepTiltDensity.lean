module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltPairFactor
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def walkPinningTwoStepTiltDensity {d N : ℕ}
    (_hd : 0 < d) (t : ℝ) (_ht0 : 0 ≤ t) (_htd : t < (2 * (d : ℝ))⁻¹)
    (s : WalkSteps d N) : ℝ :=
  ∏ k : Fin (N / 2),
    walkPinningTwoStepTiltPairFactor t
      (s ⟨2 * k.val, by omega⟩) (s ⟨2 * k.val + 1, by omega⟩)

end
end LeanPractice.PathOverlap
