module

public import LeanPractice.PathOverlap.Internal.TemperatureMonotonicity.FiniteVolumeOrder

/-! The exact approved positive-temperature order, obtained from finite-volume order.
Finite upper moment endpoints use the continuous finite-volume coordinate first;
the horizon limit is taken only at the two fixed admissible temperatures. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace LeanPractice.PathOverlap.Providers
public section

theorem normalized_free_energy_le_of_temperature_le : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d) (β₁ β₂ : AdmissibleTemperature ν),
  β₁.val ≤ β₂.val →
    normalizedFreeEnergy hd ν hmean hsecond hexp β₂ ≤
      normalizedFreeEnergy hd ν hmean hsecond hexp β₁
) :=
by
  intro ν hν hmean hsecond hexp d hd β₁ β₂ hle
  have hfinite (N : ℕ+) :
      Internal.canonicalFiniteCoordinate hd ν hexp N β₂.val - cgf id ν β₂.val ≤
        Internal.canonicalFiniteCoordinate hd ν hexp N β₁.val - cgf id ν β₁.val := by
    have hanti := Internal.canonical_normalized_finite_coordinate_antitoneOn
      ν hmean hsecond hexp d hd N β₁.val β₂.val β₁.property.1 β₂.property.2
    exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  have hlim (β : AdmissibleTemperature ν) :
      Tendsto (fun N : ℕ+ => Internal.canonicalFiniteCoordinate hd ν hexp N β.val - cgf id ν β.val)
        atTop (𝓝 (normalizedFreeEnergy hd ν hmean hsecond hexp β)) := by
    exact (Internal.canonicalFiniteCoordinate_tendsto hd ν hmean hsecond hexp β).sub_const _
  exact le_of_tendsto_of_tendsto (hlim β₂) (hlim β₁) (Eventually.of_forall hfinite)

end
end LeanPractice.PathOverlap.Providers
