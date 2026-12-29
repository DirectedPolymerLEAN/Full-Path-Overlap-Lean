module

public import LeanPractice.PathOverlap.InfiniteFreeEnergies
public import LeanPractice.PathOverlap.RevisedDefinitions
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Order.Basic
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedPartitionFunction
public import LeanPractice.PathOverlap.Frozen.Revised.StrongDisorder

import Drafts.PathOverlap.Frozen.LowDimensionalFreeEnergyGap
import LeanPractice.PathOverlap.Internal.StrongDisorderThreshold.HighDimension
import LeanPractice.PathOverlap.Internal.NegativeFreeEnergyStrongDisorder

/-!
The equivalence in the Path Overlap proposition prop:supercritical-gap.
The low-dimensional branch uses the consequence of Lacoin's argument.
In dimensions at least three the proved short-block argument applies.
The almost-sure free-energy limit gives the converse in every dimension.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem strong_disorder_iff_normalized_free_energy_neg : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d) (β : AdmissibleTemperature ν)
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P)
  (_hLaw : ∀ j, IdentDistrib (ω j) id P ν),
  let β₀ : ℝ≥0 := ⟨β.val, β.property.1.le⟩
  StrongDisorder hd ν β₀ β.property.2 P ω ↔
    normalizedFreeEnergy hd ν hmean hsecond hexp β < 0
) := by
  intro ν _ hmean hsecond hexp d hd β Ω _ P _ ω hi hl
  refine ⟨?_, strong_disorder_of_normalized_free_energy_neg
    ν hmean hsecond hexp d hd β Ω P ω hi hl⟩
  intro hS
  by_cases hd₂ : d ≤ 2
  · exact LeanPractice.PathOverlap.normalized_free_energy_neg_of_dimension_le_two
      ν hmean hsecond hexp d hd hd₂ β
  · exact normalized_free_energy_neg_of_strong_disorder_of_three_le
      ν hmean hsecond hexp d hd (Nat.lt_of_not_ge hd₂) β Ω P ω hi hl hS

end
end LeanPractice.PathOverlap.Internal
