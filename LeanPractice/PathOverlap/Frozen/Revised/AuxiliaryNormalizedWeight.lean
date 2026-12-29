module

public import LeanPractice.PathOverlap.RevisedDefinitions
public import LeanPractice.PathOverlap.Frozen.Revised.AuxiliaryAnnealedFreeEnergy
public import LeanPractice.PathOverlap.Frozen.Revised.BoundedDisorderObservable

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap
@[expose] public section

noncomputable def auxiliaryNormalizedWeight
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) (t x : ℝ) : ℝ :=
  Real.exp (β.val * x + t * boundedDisorderObservable x -
    auxiliaryAnnealedFreeEnergy ν β t)

end
end LeanPractice.PathOverlap
