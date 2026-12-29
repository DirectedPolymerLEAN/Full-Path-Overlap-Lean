module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.TransitionProbability

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def walkPinningTwoStepTiltPairFactor {d : ℕ}
    (t : ℝ) (a b : Fin d × Bool) : ℝ :=
  if b = a then 1 + t else if b = (a.1, !a.2) then 1 - t else 1

end
end LeanPractice.PathOverlap
