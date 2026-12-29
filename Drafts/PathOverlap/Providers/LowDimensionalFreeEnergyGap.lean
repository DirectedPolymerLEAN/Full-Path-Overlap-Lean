module

public import LeanPractice.PathOverlap.InfiniteFreeEnergies
public import LeanPractice.PathOverlap.RevisedDefinitions
public import LeanPractice.PathOverlap.NormalizedDisorder
public import LeanPractice.PathOverlap.WalkCollisionDefinitions
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedPartitionFunction

import Drafts.PathOverlap.Frozen.LowDimensionalSmallTemperature
import Drafts.PathOverlap.Frozen.NormalizedFreeEnergyMonotonicity
import LeanPractice.PathOverlap.Internal.LowTemperature.NearZeroCumulants

/-!
The low-dimensional branch of the Path Overlap appendix.
Adapt the dimension-one comparison to both dimensions, using the absolute
exponential moment to produce an admissible temperature below both bounds.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem normalized_free_energy_neg_of_dimension_le_two : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d) (_hd2 : d ≤ 2) (β : AdmissibleTemperature ν),
  normalizedFreeEnergy hd ν hmean hsecond hexp β < 0
) := by
  intro ν _ hmean hsecond hexp d hd hd₂ β
  obtain ⟨b, hb, hneg⟩ :=
    LeanPractice.PathOverlap.normalized_free_energy_neg_for_small_temperature_of_dimension_le_two
      ν hmean hsecond hexp d hd hd₂
  have hexpLaw := hexp
  obtain ⟨a, ha, haexp⟩ := hexpLaw
  let t := min β.val (min b a)
  have ht : 0 < t := lt_min β.property.1 (lt_min hb ha)
  have hta : |t| ≤ a := by
    rw [abs_of_pos ht]
    exact (min_le_right _ _).trans (min_le_right _ _)
  let γ : AdmissibleTemperature ν := ⟨t, ht,
    LowTemperature.integrable_exp_mul_of_integrable_exp_abs ν haexp hta⟩
  have hγβ : γ.val ≤ β.val := min_le_left _ _
  have hγsmall : γ.val ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  exact (LeanPractice.PathOverlap.normalized_free_energy_le_of_temperature_le
    ν hmean hsecond hexp d hd γ β hγβ).trans_lt (hneg γ hγsmall)

end
end LeanPractice.PathOverlap.Internal
