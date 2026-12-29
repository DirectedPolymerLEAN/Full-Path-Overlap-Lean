-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Drafts.PathOverlap.Providers.OneVariableWeightedDisorder
open MeasureTheory Set
open scoped Classical
namespace LeanPractice.PathOverlap

/-- Lemma 4.4. A weighted estimate for a single disorder variable and an integrable observable
under the original and tilted laws. -/
public theorem one_variable_weighted_disorder_bound : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hβ : 0 < β)
  (hExp : Integrable (fun x : ℝ => Real.exp (β * x)) ν),
  let Y : ℝ → ℝ := fun x => Real.exp (β * x)
  ∀ (g : ℝ → ℝ) (hg : Measurable g)
    (hInt : Integrable (fun x : ℝ => (1 + Y x) * |g x|) ν),
  let m : ℝ := (∫ x, Y x * g x ∂ν) / (∫ x, Y x ∂ν)
  ∀ (ε : ℝ) (hε : 0 < ε),
  ∃ a₀ ∈ Ioo (0 : ℝ) 1, ∃ K : ℝ,
  ∀ (a : ℝ) (ha : a ∈ Icc (0 : ℝ) a₀)
    (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
    (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1),
  let V : ℝ → ℝ := fun x =>
    Y x / ((1 - α + α * Y x) ^ (1 - a) * (1 - c + c * Y x) ^ a)
  let Q : ℝ → ℝ := fun x => α * Y x / (1 - α + α * Y x)
  (∫ x, V x * (m - g x) ∂ν) ≤
    ε * (∫ x, V x ∂ν) + K * (∫ x, V x * Q x ∂ν)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.one_variable_weighted_disorder_bound
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
