module

public import LeanPractice.PathOverlap.Frozen.Revised.WalkPositionAt

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace LeanPractice.PathOverlap
public section

@[expose] def walkPinningVisitedBlocks {N : ℕ} (L : ℕ+)
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) : Finset ℕ+ :=
  A.image (fun k => (⟨(k.val - 1) / (L : ℕ) + 1, Nat.succ_pos _⟩ : ℕ+))
end
end LeanPractice.PathOverlap
