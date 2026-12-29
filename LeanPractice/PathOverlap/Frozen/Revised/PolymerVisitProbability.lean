module

public import LeanPractice.PathOverlap.PolymerModel
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.PNat.Defs

public import LeanPractice.PathOverlap.Frozen.Revised.PolymerPathProbability
public import LeanPractice.PathOverlap.Frozen.Revised.WalkPositionAt

open MeasureTheory
open scoped BigOperators Classical ENNReal NNReal

namespace LeanPractice.PathOverlap

@[expose] public section

/-- The visit probability at manuscript time k, under the horizon-N law. -/
noncomputable def polymerVisitProbability {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (ω : ℕ+ × LatticeSite d → ℝ) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N)
    (x : LatticeSite d) : ℝ :=
  ∑ s : WalkSteps d N,
    if walkPositionAt hd s k hk.2 = x then polymerPathProbability hd β ω N s else 0

end

end LeanPractice.PathOverlap
