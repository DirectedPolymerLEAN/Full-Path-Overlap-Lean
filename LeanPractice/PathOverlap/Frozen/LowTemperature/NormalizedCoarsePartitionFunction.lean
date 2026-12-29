module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.CoarseLatticeCell
public import LeanPractice.PathOverlap.Frozen.Revised.PolymerPathWeight
public import Mathlib.Data.Int.Interval

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap
public section

/-- The normalized contribution of paths with prescribed block-endpoint cells. -/
@[expose] noncomputable def normalizedCoarsePartitionFunction {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (_hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (n l : ℕ+) (m : ℕ)
    (Y : ↥(Finset.Icc (1 : ℕ) m) → LatticeSite d) : ℝ :=
  Real.exp (-((n.val * m : ℕ) : ℝ) * cgf id ν (β : ℝ)) *
    (∑ s : WalkSteps d (n.val * m),
      if ∀ k : ↥(Finset.Icc (1 : ℕ) m),
          walkPositionAt hd s (n.val * k.val)
            (Nat.mul_le_mul_left n.val (Finset.mem_Icc.mp k.property).2) ∈
            coarseLatticeCell l (Y k)
      then polymerPathWeight hd β ω s else 0) /
    (2 * (d : ℝ)) ^ (n.val * m)

end
end LeanPractice.PathOverlap
