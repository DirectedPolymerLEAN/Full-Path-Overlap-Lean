module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.PNat.Interval

open scoped BigOperators Classical
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def walkPinningChangeMatrixEntry (L : ℕ+)
    (i j : ↥(Finset.Icc (1 : ℕ) (L : ℕ))) : ℝ :=
  if i = j then 0 else
    (Real.sqrt (((L : ℕ) : ℝ) * Real.log ((L : ℕ) : ℝ)))⁻¹ *
      (Real.sqrt (|((j.val : ℕ) : ℝ) - ((i.val : ℕ) : ℝ)|))⁻¹
end
end LeanPractice.PathOverlap
