module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def normalizedDisorderWeight
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (_hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν) (y : ℝ) : ℝ :=
  Real.exp ((β : ℝ) * y - cgf id ν (β : ℝ))

end
end LeanPractice.PathOverlap
