module

public import LeanPractice.PathOverlap.PolymerModel
public import Mathlib.Data.PNat.Interval
public import Mathlib.Data.Nat.Dist
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap
public section

/-- Lacoin's X, retaining the pairs within the prescribed maximum-norm distance. -/
@[expose] noncomputable def coarseWalkPairSum {d : ℕ} (n : ℕ+) (_hn : 1 < n.val)
    (C₇ : ℝ) (_h₇ : 0 ≤ C₇) (S : ↥(Finset.Icc (1 : ℕ+) n) → LatticeSite d) : ℝ :=
  ∑ i : ↥(Finset.Icc (1 : ℕ+) n), ∑ j : ↥(Finset.Icc (1 : ℕ+) n),
    let h : ℝ := Nat.dist i.val.val j.val.val
    if i = j then 0
    else if ∀ k : Fin d, |(S i k : ℝ) - (S j k : ℝ)| ≤ C₇ * Real.sqrt h then
      1 / ((n.val : ℝ) * Real.sqrt (Real.log (n.val : ℝ)) * h)
    else 0

end
end LeanPractice.PathOverlap
