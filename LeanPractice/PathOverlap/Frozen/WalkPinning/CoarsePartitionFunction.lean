module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.MarkedWeight
public import LeanPractice.PathOverlap.Frozen.WalkPinning.VisitedBlocks

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def walkPinningCoarsePartitionFunction {d N : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) (z : ℝ) (L : ℕ+)
    (s : WalkSteps d N) (I : Finset ℕ+) : ℝ :=
  ∑ A : Finset ↥(Finset.Icc (1 : ℕ) N),
    if A.sup (fun k => k.val) = N ∧ walkPinningVisitedBlocks L A = I
      then walkPinningMarkedWeight hd hd3 z s A else 0
end
end LeanPractice.PathOverlap
