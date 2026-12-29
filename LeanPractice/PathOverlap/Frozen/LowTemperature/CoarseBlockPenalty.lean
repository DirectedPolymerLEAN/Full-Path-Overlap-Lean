module

public import Mathlib.Analysis.SpecialFunctions.Exp

open scoped Classical

namespace LeanPractice.PathOverlap
public section

/-- Lacoin's logarithmic penalty for a block statistic strictly above the threshold. -/
@[expose] noncomputable def coarseBlockPenalty (K x : ℝ) : ℝ :=
  if Real.exp (K ^ 2) < x then -K else 0

end
end LeanPractice.PathOverlap
