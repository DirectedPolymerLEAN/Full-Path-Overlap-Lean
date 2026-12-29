module

public import Mathlib.Data.PNat.Interval
public import Mathlib.Data.Nat.Dist
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap
public section

/-- Lacoin's D(n), summed over ordered pairs of distinct physical times. -/
@[expose] noncomputable def coarseTimePairSum (n : ℕ+) (_hn : 1 < n.val) : ℝ :=
  ∑ i : ↥(Finset.Icc (1 : ℕ+) n), ∑ j : ↥(Finset.Icc (1 : ℕ+) n),
    let h : ℝ := Nat.dist i.val.val j.val.val
    if i = j then 0
    else 1 / ((n.val : ℝ) * Real.sqrt (Real.log (n.val : ℝ)) * h)

end
end LeanPractice.PathOverlap
