module

public import LeanPractice.PathOverlap.AuxiliaryDefinitions
public import Mathlib.Data.PNat.Basic

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal

universe u

namespace LeanPractice.PathOverlap
@[expose] public section

noncomputable def auxiliaryOverlap {d : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (ω : ℕ+ × LatticeSite d → ℝ)
    (N : ℕ+) (t : ℝ) : ℝ :=
  expectedIntervalOverlap (N := N.val) hd 1
    (fun j => (β : ℝ) * ω j + t * boundedDisorderObservable (ω j))
    1 N.val le_rfl (Nat.succ_le_of_lt N.property) le_rfl

end
end LeanPractice.PathOverlap
