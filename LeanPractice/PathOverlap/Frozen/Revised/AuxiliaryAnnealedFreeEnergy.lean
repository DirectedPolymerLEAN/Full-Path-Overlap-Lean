module

public import LeanPractice.PathOverlap.RevisedDefinitions
public import LeanPractice.PathOverlap.Frozen.Revised.BoundedDisorderObservable

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap
@[expose] public section

noncomputable def auxiliaryAnnealedFreeEnergy
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) (t : ℝ) : ℝ :=
  Real.log (∫ x, Real.exp (β.val * x + t * boundedDisorderObservable x) ∂ν)

end
end LeanPractice.PathOverlap
