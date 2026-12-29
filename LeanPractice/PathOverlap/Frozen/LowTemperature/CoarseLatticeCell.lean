module

public import LeanPractice.PathOverlap.PolymerModel
public import Mathlib.Data.PNat.Defs

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap
public section

/-- The half-open lattice cell with side length l and integer label y. -/
@[expose] def coarseLatticeCell {d : ℕ} (l : ℕ+) (y : LatticeSite d) :
    Set (LatticeSite d) :=
  {x | ∀ j : Fin d, (l.val : ℤ) * y j ≤ x j ∧
    x j < (l.val : ℤ) * (y j + 1)}

end
end LeanPractice.PathOverlap
