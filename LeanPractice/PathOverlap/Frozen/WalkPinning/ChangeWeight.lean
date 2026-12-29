module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.ChangeEpsilon

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def walkPinningChangeWeight {d N : ℕ}
    (hd : 0 < d) (L : ℕ+) (K γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1)
    (s : WalkSteps d N) (I : Finset ℕ+)
    (hI : ∀ k ∈ I, (k : ℕ) * (L : ℕ) ≤ N) : ℝ :=
  ∏ k : I,
    if K < walkPinningBlockQuadraticForm hd L s k.val (hI k.val k.property)
      then walkPinningChangeEpsilon hd L K γ hγ hγ1 else 1
end
end LeanPractice.PathOverlap
