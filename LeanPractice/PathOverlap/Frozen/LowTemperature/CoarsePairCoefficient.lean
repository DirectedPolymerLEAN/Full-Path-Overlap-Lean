module

public import LeanPractice.PathOverlap.PolymerModel
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.Nat.Dist
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators Classical

namespace LeanPractice.PathOverlap
public section

/-- The pair coefficient in the quadratic penalty, zero at equal times. -/
@[expose] noncomputable def coarsePairCoefficient {d : ℕ}
    (n : ℕ+) (_hn : 1 < n.val) (C₆ C₇ : ℝ) (_h₆ : 0 < C₆) (_h₇ : 0 < C₇)
    (p q : ℕ+ × LatticeSite d) : ℝ :=
  let h : ℝ := Nat.dist p.1.val q.1.val
  if p.1 = q.1 then 0
  else if ∀ j : Fin d, |(p.2 j : ℝ) - (q.2 j : ℝ)| ≤ C₇ * Real.sqrt h then
    1 / (100 * C₆ * C₇ * (n.val : ℝ) * Real.sqrt (Real.log (n.val : ℝ)) * h)
  else 0

end
end LeanPractice.PathOverlap
