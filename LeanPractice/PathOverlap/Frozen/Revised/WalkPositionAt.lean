module

public import LeanPractice.PathOverlap.PolymerModel
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.PNat.Defs


open MeasureTheory
open scoped BigOperators Classical ENNReal NNReal

namespace LeanPractice.PathOverlap

@[expose] public section

/-- The walk position S_k at actual manuscript time k, including S_0 = 0. -/
def walkPositionAt {d N : ℕ} (_hd : 0 < d) (s : WalkSteps d N)
    (k : ℕ) (_hk : k ≤ N) : LatticeSite d :=
  fun i => ∑ j : Fin N,
    if j.val < k ∧ (s j).1 = i then (if (s j).2 then (1 : ℤ) else -1) else 0

end

end LeanPractice.PathOverlap
