module

public import LeanPractice.PathOverlap.PolymerModel
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.PNat.Defs

public import LeanPractice.PathOverlap.Frozen.Revised.ExponentialMoment

open MeasureTheory
open scoped BigOperators Classical ENNReal NNReal

namespace LeanPractice.PathOverlap

@[expose] public section

/-- The annealed free energy, including a possible infinite value. -/
noncomputable def annealedFreeEnergy (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ≥0) : EReal :=
  ENNReal.log (exponentialMoment ν β)

end

end LeanPractice.PathOverlap
