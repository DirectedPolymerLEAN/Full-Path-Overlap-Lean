module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltExpectation
import Mathlib.Tactic

open scoped BigOperators Classical ENNReal
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def walkPinningTwoStepTiltOddStartReturnProbability {d : ℕ}
    (hd : 0 < d) (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (n : ℕ) : ℝ :=
  walkPinningTwoStepTiltExpectation hd t ht0 htd
    (fun s : WalkSteps d (n + 1) =>
      if walkPositionAt hd s 1 (by omega) =
          (fun i : Fin d => if i = (⟨0, hd⟩ : Fin d) then (1 : ℤ) else 0) then
        simpleWalkTransitionProbability hd n
          (walkPositionAt hd s (n + 1) le_rfl - walkPositionAt hd s 1 (by omega))
      else 0) /
    walkPinningTwoStepTiltExpectation hd t ht0 htd
      (fun s : WalkSteps d (n + 1) =>
        if walkPositionAt hd s 1 (by omega) =
            (fun i : Fin d => if i = (⟨0, hd⟩ : Fin d) then (1 : ℤ) else 0) then
          1
        else 0)

end
end LeanPractice.PathOverlap
