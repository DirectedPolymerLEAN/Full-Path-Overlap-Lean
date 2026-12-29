module

public import LeanPractice.PathOverlap.RevisedDefinitions

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap
@[expose] public section

noncomputable def boundedDisorderObservable (x : ℝ) : ℝ :=
  x / (1 + |x|)

end
end LeanPractice.PathOverlap
