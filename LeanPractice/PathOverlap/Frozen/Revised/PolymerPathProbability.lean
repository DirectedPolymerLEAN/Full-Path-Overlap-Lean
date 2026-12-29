module

public import LeanPractice.PathOverlap.PolymerModel
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.PNat.Defs

public import LeanPractice.PathOverlap.Frozen.Revised.PolymerPathWeight

open MeasureTheory
open scoped BigOperators Classical ENNReal NNReal

namespace LeanPractice.PathOverlap

@[expose] public section

/-- The Gibbs probability of one finite path. -/
noncomputable def polymerPathProbability {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) (s : WalkSteps d N) : ℝ :=
  polymerPathWeight hd β ω s / ∑ t : WalkSteps d N, polymerPathWeight hd β ω t

end

end LeanPractice.PathOverlap
