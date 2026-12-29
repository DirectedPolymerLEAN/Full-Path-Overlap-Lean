module

public import LeanPractice.PathOverlap.Frozen.Revised.WalkPositionAt

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace LeanPractice.PathOverlap
public section

@[expose] def walkPinningPreviousMarkedTime {N : ℕ}
    (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (k : ↥(Finset.Icc (1 : ℕ) N)) : Fin (N + 1) :=
  ⟨(A.filter (fun j => j.val < k.val)).sup (fun j => j.val),
    Nat.lt_succ_of_le (Finset.sup_le (fun j _ => (Finset.mem_Icc.mp j.property).2))⟩
end
end LeanPractice.PathOverlap
