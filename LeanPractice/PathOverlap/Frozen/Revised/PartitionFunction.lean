module

public import LeanPractice.PathOverlap.PolymerModel
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.PNat.Defs

public import LeanPractice.PathOverlap.Frozen.Revised.PolymerPathWeight

open MeasureTheory
open scoped BigOperators Classical ENNReal NNReal

namespace LeanPractice.PathOverlap

@[expose] public section

/-- The point-to-plane partition function from the origin. -/
noncomputable def partitionFunction {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) : ℝ :=
  (∑ s : WalkSteps d N, polymerPathWeight hd β ω s) / (2 * (d : ℝ)) ^ N

end

end LeanPractice.PathOverlap
