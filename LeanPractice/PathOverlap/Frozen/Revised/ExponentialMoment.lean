module

public import LeanPractice.PathOverlap.PolymerModel
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.PNat.Defs


open MeasureTheory
open scoped BigOperators Classical ENNReal NNReal

namespace LeanPractice.PathOverlap

@[expose] public section

/-- The exponential moment, including a possible infinite value. -/
noncomputable def exponentialMoment (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp ((β : ℝ) * x)) ∂ν

end

end LeanPractice.PathOverlap
