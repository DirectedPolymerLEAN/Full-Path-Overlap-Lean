module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedDisorderWeight

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace LeanPractice.PathOverlap.Internal
public section

theorem normalizedDisorderWeight_spec : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν),
  (∀ y : ℝ, 0 < normalizedDisorderWeight ν β hExp y) ∧
    Integrable (normalizedDisorderWeight ν β hExp) ν ∧
    (∫ y, normalizedDisorderWeight ν β hExp y ∂ν) = 1
) := by
  intro ν _ β hExp
  refine ⟨fun y => Real.exp_pos _, ?_, ?_⟩
  · change Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y - cgf id ν (β : ℝ))) ν
    simpa only [Real.exp_sub] using hExp.div_const (Real.exp (cgf id ν (β : ℝ)))
  · simp only [normalizedDisorderWeight, Real.exp_sub, exp_cgf (X := id) hExp]
    rw [integral_div]
    exact div_self (mgf_pos (X := id) hExp).ne'

end
end LeanPractice.PathOverlap.Internal
