module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseSpaceTimeBlock
public import Mathlib.Data.Finset.Filter

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap
public section

/-- The sites of block k visited by the trajectory S, indexed by local arrival times. -/
@[expose] noncomputable def coarseVisitedBlockSites {d : ℕ} (n k : ℕ+)
    (a : LatticeSite d) (r : ℕ)
    (S : ↥(Finset.Icc (1 : ℕ+) n) → LatticeSite d) :
    Finset ↥(coarseSpaceTimeBlock n k a r) :=
  Finset.univ.filter (fun p : ↥(coarseSpaceTimeBlock n k a r) =>
    ∃ i : ↥(Finset.Icc (1 : ℕ+) n),
      p.val.1.val = (k.val - 1) * n.val + i.val.val ∧ p.val.2 = S i)

end
end LeanPractice.PathOverlap
