module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.TiltedWalkMass

open scoped BigOperators Classical Topology
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def walkPinningTiltedExpectation {d N : ℕ}
    (hd : 0 < d) (a : Fin (N + 1))
    (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) (F : WalkSteps d N → ℝ) : ℝ :=
  ∑ s : WalkSteps d N, walkPinningTiltedWalkMass hd a A hA s * F s
end
end LeanPractice.PathOverlap
