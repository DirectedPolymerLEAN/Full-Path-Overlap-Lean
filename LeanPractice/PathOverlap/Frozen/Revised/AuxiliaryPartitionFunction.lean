module

public import LeanPractice.PathOverlap.RevisedDefinitions
public import LeanPractice.PathOverlap.Frozen.Revised.BoundedDisorderObservable

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap
@[expose] public section

noncomputable def auxiliaryPartitionFunction {d : ℕ}
    (hd : 0 < d) (β : ℝ≥0) (ω : ℕ+ × LatticeSite d → ℝ)
    (N : ℕ) (t : ℝ) : ℝ :=
  partitionFunction hd 1
    (fun j => (β : ℝ) * ω j + t * boundedDisorderObservable (ω j)) N

end
end LeanPractice.PathOverlap
