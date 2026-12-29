module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.PreviousMarkedTime
public import LeanPractice.PathOverlap.Frozen.WalkPinning.VisitedBlocks
public import LeanPractice.PathOverlap.Frozen.Revised.WalkCollisionProbability
public import LeanPractice.PathOverlap.Frozen.Revised.WalkCollisionGreenFunction

open scoped BigOperators Classical Topology
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def walkPinningRenewalBlockProbability {d : ℕ}
    (hd : 0 < d) (_hd3 : 3 ≤ d) (N : ℕ) (L : ℕ+)
    (I : Finset ℕ+) : ℝ :=
  ∑ A : Finset ↥(Finset.Icc (1 : ℕ) N),
    if A.sup (fun k => k.val) = N ∧ walkPinningVisitedBlocks L A = I then
      ∏ k ∈ A,
        walkCollisionProbability hd (k.val - (walkPinningPreviousMarkedTime A k).val) /
          (walkCollisionGreenFunction hd).toReal
    else 0
end
end LeanPractice.PathOverlap
