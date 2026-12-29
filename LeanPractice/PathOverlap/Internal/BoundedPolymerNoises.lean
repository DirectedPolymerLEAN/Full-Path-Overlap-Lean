module

public import LeanPractice.PathOverlap.Internal.FinitePhaseCutoffs
public import LeanPractice.PathOverlap.Internal.TerminalNoiseMoment
import Mathlib.Tactic

/-! The two source cutoff noises have finite law bounds and centered means. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace LeanPractice.PathOverlap.Internal
public section

theorem bounded_centered_polymer_noise_inputs
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν) (K H : ℕ) :
    let ξ := fun y => normalizedDisorderWeight ν β hExp y - 1
    let ζ := centeredUpperTruncation ν ξ H
    let ψ := fun y => truncatedSquare ξ K y - ∫ t, truncatedSquare ξ K t ∂ν
    ∃ Hζ Hψ : ℝ≥0,
      Measurable ζ ∧ Measurable ψ ∧
      (∀ y, |ζ y| ≤ Hζ) ∧ (∀ y, |ψ y| ≤ Hψ) ∧
      (∫ y, ζ y ∂ν) = 0 ∧ (∫ y, ψ y ∂ν) = 0 ∧
      Integrable (fun y => ζ y ^ 2) ν ∧ Integrable (fun y => ψ y ^ 2) ν := by
  intro ξ ζ ψ
  let Hζ : ℝ≥0 := ⟨(H : ℝ) + 1 + |upperTailMean ν ξ H|, by positivity⟩
  let Hψ : ℝ≥0 := ⟨(K : ℝ) ^ 2 + |∫ t, truncatedSquare ξ K t ∂ν|, by positivity⟩
  have hmξ := measurable_normalizedWeightDefect ν β hExp
  exact ⟨Hζ, Hψ, measurable_centeredUpperTruncation ν hmξ H,
    (measurable_truncatedSquare hmξ K).sub_const _,
    abs_centeredUpperTruncation_le ν ξ (normalizedWeightDefect_lower ν β hExp) H,
    abs_centeredTruncatedSquare_le ν ξ K,
    integral_centeredNormalizedWeightDefect ν β hExp H,
    integral_centeredTruncatedSquare ν hmξ K,
    integrable_centeredNormalizedWeightDefect_sq ν β hExp H,
    integrable_centeredTruncatedSquare_sq ν hmξ K⟩

end
end LeanPractice.PathOverlap.Internal
