module

public import LeanPractice.PathOverlap.Frozen.Revised.WalkPositionAt

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def walkCollisionCount {d N : ℕ} (hd : 0 < d)
    (s t : WalkSteps d N) : ℕ :=
  ∑ k : ↥(Finset.Icc (1 : ℕ) N),
    if walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 =
        walkPositionAt hd t k.val (Finset.mem_Icc.mp k.property).2
      then 1 else 0

end
end LeanPractice.PathOverlap
