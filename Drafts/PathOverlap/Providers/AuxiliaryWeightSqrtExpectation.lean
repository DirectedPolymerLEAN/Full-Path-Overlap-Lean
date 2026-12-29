module

public import LeanPractice.PathOverlap.AuxiliaryDefinitions
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import LeanPractice.PathOverlap.Internal.AuxiliaryWeightUniformity

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem iInf_integral_sqrt_auxiliaryNormalizedWeight_pos : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) (τ : ℝ)
    (_hτ : 0 < τ) (_hτβ : τ < β.val),
    (∀ t : ℝ, t ∈ Set.Icc (-τ) τ →
      Integrable (fun x : ℝ => Real.sqrt (auxiliaryNormalizedWeight ν β t x)) ν) ∧
    0 < (⨅ t : Set.Icc (-τ) τ,
      ∫ x, Real.sqrt (auxiliaryNormalizedWeight ν β (t : ℝ) x) ∂ν)
) := by
  intro ν _ β τ hτ hτβ
  refine ⟨fun t _ => integrable_sqrt_auxiliaryNormalizedWeight ν β t, ?_⟩
  let : Nonempty (Set.Icc (-τ) τ) := ⟨⟨0, neg_nonpos.2 hτ.le, hτ.le⟩⟩
  have hpos : 0 < Real.exp (-τ) *
      (∫ x, Real.sqrt (auxiliaryNormalizedWeight ν β 0 x) ∂ν) :=
    mul_pos (Real.exp_pos _) (integral_sqrt_auxiliaryNormalizedWeight_pos ν β 0)
  exact hpos.trans_le (le_ciInf fun t =>
    sqrt_auxiliaryNormalizedWeight_uniform_lower_bound ν β τ hτ hτβ t t.property)

end
end LeanPractice.PathOverlap.Internal
