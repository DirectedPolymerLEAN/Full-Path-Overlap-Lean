module

public import LeanPractice.PathOverlap.PolymerModel
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.PNat.Defs

public import LeanPractice.PathOverlap.Frozen.Revised.WalkPositionAt

open MeasureTheory
open scoped BigOperators Classical ENNReal NNReal

namespace LeanPractice.PathOverlap

@[expose] public section

/-- Two-path overlap on the manuscript interval [a,b], with 1 ≤ a ≤ b ≤ N. -/
noncomputable def pathIntervalOverlap {d N : ℕ} (hd : 0 < d)
    (s t : WalkSteps d N) (a b : ℕ) (_ha : 1 ≤ a) (_hab : a ≤ b)
    (hb : b ≤ N) : ℝ :=
  (∑ k : ↥(Finset.Icc a b),
    if walkPositionAt hd s k.val ((Finset.mem_Icc.mp k.property).2.trans hb) =
        walkPositionAt hd t k.val ((Finset.mem_Icc.mp k.property).2.trans hb)
    then (1 : ℝ) else 0) / ((Finset.Icc a b).card : ℝ)

end

end LeanPractice.PathOverlap
