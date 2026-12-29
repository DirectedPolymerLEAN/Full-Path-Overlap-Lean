module

public import LeanPractice.PathOverlap.RevisedDefinitions
public import LeanPractice.PathOverlap.Frozen.Revised.BoundedDisorderObservable

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap
@[expose] public section

noncomputable def auxiliaryPartitionFunctionSegment {d : ℕ}
    (hd : 0 < d) (β : ℝ≥0) (ω : ℕ+ × LatticeSite d → ℝ)
    (m n : ℕ) (_hmn : m ≤ n) (x : LatticeSite d) (t : ℝ) : ℝ :=
  partitionFunction hd 1
    (fun j =>
      let u := ω ((⟨m + j.1.val, Nat.add_pos_right m j.1.property⟩ : ℕ+), x + j.2)
      (β : ℝ) * u + t * boundedDisorderObservable u)
    (n - m)

end
end LeanPractice.PathOverlap
