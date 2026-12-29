module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.TransitionProbability
public import LeanPractice.PathOverlap.Frozen.WalkPinning.PreviousMarkedTime
public import LeanPractice.PathOverlap.Frozen.Revised.WalkCollisionProbability

open scoped BigOperators Classical Topology
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def walkPinningTiltedWalkMass {d N : ℕ}
    (hd : 0 < d) (a : Fin (N + 1))
    (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (_hA : ∀ k ∈ A, a.val < k.val) (s : WalkSteps d N) : ℝ :=
  let previous (k : ↥(Finset.Icc (1 : ℕ) N)) : Fin (N + 1) :=
    max a (walkPinningPreviousMarkedTime A k)
  (∏ k ∈ A,
    simpleWalkTransitionProbability hd (k.val - (previous k).val)
      (walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 -
        walkPositionAt hd s (previous k).val
          (Nat.le_of_lt_succ (previous k).isLt)) /
      walkCollisionProbability hd (k.val - (previous k).val)) /
    (2 * (d : ℝ)) ^ N
end
end LeanPractice.PathOverlap
