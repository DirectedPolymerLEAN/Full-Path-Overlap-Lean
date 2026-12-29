module

public import LeanPractice.PathOverlap.InfiniteFreeEnergies
public import Drafts.PathOverlap.Frozen.FreeEnergyRightDerivatives
public import Mathlib.Topology.Order.LeftRightNhds
import LeanPractice.PathOverlap.Internal.TemperatureInterval

public import LeanPractice.PathOverlap.Frozen.Revised.OriginalFreeEnergyRightDerivative

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal

@[expose] public section

theorem originalFreeEnergyRightDerivative_spec_proof : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d)
  (β : AdmissibleTemperature ν)
  (hβ : β.val ∈ interior (integrableExpSet id ν)) (r : ℝ),
  let f : AdmissibleTemperature ν → ℝ :=
    originalFreeEnergy hd ν hmean hsecond hexp
  Tendsto
      (fun t : AdmissibleTemperature ν =>
        (f t - f β) / (t.val - β.val))
      (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] β.val))
      (𝓝 r) ↔
    r = originalFreeEnergyRightDerivative hd ν hmean hsecond hexp β hβ
) := by
  intro ν _ hmean hsecond hexp d hd β hβ r
  have hf := (Classical.choose_spec
    (LeanPractice.PathOverlap.exists_unique_free_energy_right_derivatives
      ν hmean hsecond hexp d hd β hβ).2).1.1
  change Tendsto
      (fun t : AdmissibleTemperature ν =>
        (originalFreeEnergy hd ν hmean hsecond hexp t -
          originalFreeEnergy hd ν hmean hsecond hexp β) / (t.val - β.val))
      (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] β.val))
      (𝓝 (originalFreeEnergyRightDerivative hd ν hmean hsecond hexp β hβ)) at hf
  have := Internal.admissible_filter_neBot β hβ
    (𝓝[>] β.val) nhdsWithin_le_nhds
  constructor
  · intro hr
    exact tendsto_nhds_unique hr hf
  · intro hr
    simpa only [hr] using hf
end

end LeanPractice.PathOverlap.Internal
