module

public import DirectedPolymer.FractionalMoments
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Jensen under a probability law with an explicit nonnegative density.
The pinned library's probability-moment bound supplies integrability as well
as the inequality; the density and mixed first moment are produced by the
actual path calculation in the model application. -/

open MeasureTheory
open scoped ENNReal
namespace LeanPractice.PathOverlap.Internal.PolymerMomentComparison
public section

theorem integrable_weighted_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D W : Ω → ℝ)
    (hD : ∀ z, 0 ≤ D z) (hDi : Integrable D P) (hDm : (∫ z, D z ∂P) = 1)
    (hW : ∀ z, 0 ≤ W z) (hDW : Integrable (fun z => D z * W z) P)
    (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    Integrable (fun z => D z * Real.rpow (W z) γ) P ∧
      (∫ z, D z * Real.rpow (W z) γ ∂P) ≤
        Real.rpow (∫ z, D z * W z ∂P) γ := by
  let f : Ω → ℝ≥0∞ := fun z => ENNReal.ofReal (D z)
  let Q : Measure Ω := P.withDensity f
  have hf : AEMeasurable f P := hDi.aemeasurable.ennreal_ofReal
  have hft : ∀ᵐ z ∂P, f z < ∞ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have hQ : IsProbabilityMeasure Q := by
    constructor
    change (P.withDensity f) Set.univ = 1
    rw [withDensity_apply f MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ z, ENNReal.ofReal (D z) ∂P) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal hDi (.of_forall hD), hDm,
      ENNReal.ofReal_one]
  let _ : IsProbabilityMeasure Q := hQ
  have hWQ : Integrable W Q := by
    apply (integrable_withDensity_iff_integrable_smul₀' hf hft).mpr
    simpa only [f, ENNReal.toReal_ofReal (hD _), smul_eq_mul] using hDW
  obtain ⟨hint, hbound⟩ := DirectedPolymer.integrable_rpow_and_integral_rpow_le
    Q W γ hγ hγ1 (.of_forall hW) hWQ
  have hconvert (g : Ω → ℝ) :
      (∫ z, g z ∂Q) = ∫ z, D z * g z ∂P := by
    simpa only [Q, f, ENNReal.toReal_ofReal (hD _), smul_eq_mul] using
      integral_withDensity_eq_integral_toReal_smul₀ hf hft g
  constructor
  · have h := (integrable_withDensity_iff_integrable_smul₀' hf hft).mp hint
    simpa only [f, ENNReal.toReal_ofReal (hD _), smul_eq_mul] using h
  · calc
      (∫ z, D z * Real.rpow (W z) γ ∂P) = ∫ z, Real.rpow (W z) γ ∂Q :=
        (hconvert _).symm
      _ ≤ Real.rpow (∫ z, W z ∂Q) γ := hbound
      _ = Real.rpow (∫ z, D z * W z ∂P) γ :=
        congrArg (fun r : ℝ => Real.rpow r γ) (hconvert W)

end
end LeanPractice.PathOverlap.Internal.PolymerMomentComparison
