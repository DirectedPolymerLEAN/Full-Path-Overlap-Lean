module

public import LeanPractice.PathOverlap.Internal.OneVariableWeightedDisorder

open MeasureTheory Set
open scoped Classical

namespace LeanPractice.PathOverlap.Internal
public section

theorem one_variable_weighted_disorder_bound : (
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
) := by
  exact oneVariable_weighted_disorder_bound

end
end LeanPractice.PathOverlap.Internal
