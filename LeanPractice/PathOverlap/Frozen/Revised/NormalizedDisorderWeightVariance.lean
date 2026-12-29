module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedDisorderWeight

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def normalizedDisorderWeightVariance
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal ((normalizedDisorderWeight ν β hExp y - 1) ^ 2) ∂ν

end
end LeanPractice.PathOverlap
