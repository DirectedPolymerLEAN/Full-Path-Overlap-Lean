module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.BlockQuadraticForm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def walkPinningChangeEpsilon {d : ℕ}
    (hd : 0 < d) (L : ℕ+) (K γ : ℝ) (_hγ : 0 < γ) (_hγ1 : γ < 1) : ℝ :=
  Real.rpow
    ((∑ s : WalkSteps d (L : ℕ),
      if K < walkPinningBlockQuadraticForm hd L s 1 (by simp) then (1 : ℝ) else 0) /
        (2 * (d : ℝ)) ^ (L : ℕ))
    ((1 - γ) / γ)
end
end LeanPractice.PathOverlap
