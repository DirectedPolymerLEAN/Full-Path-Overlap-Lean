module

public import LeanPractice.PathOverlap.Frozen.WalkPinning.MarkedWeight

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def walkPinningRenewalConstrainedPartitionFunction {d N : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) (z : ℝ) (s : WalkSteps d N) : ℝ :=
  ∑ A : Finset ↥(Finset.Icc (1 : ℕ) N),
    if A.sup (fun k => k.val) = N then walkPinningMarkedWeight hd hd3 z s A else 0
end
end LeanPractice.PathOverlap
