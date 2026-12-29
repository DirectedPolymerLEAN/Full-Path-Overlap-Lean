-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedDisorderWeight
import Drafts.PathOverlap.Providers.NormalizedDisorderWeightSpec

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace LeanPractice.PathOverlap
public section

theorem normalizedDisorderWeight_spec : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν),
  (∀ y : ℝ, 0 < normalizedDisorderWeight ν β hExp y) ∧
    Integrable (normalizedDisorderWeight ν β hExp) ν ∧
    (∫ y, normalizedDisorderWeight ν β hExp y ∂ν) = 1
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.normalizedDisorderWeight_spec
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
