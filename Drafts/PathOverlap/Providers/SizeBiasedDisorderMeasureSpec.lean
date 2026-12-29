module

public import LeanPractice.PathOverlap.Frozen.StrongDisorder.SizeBiasedDisorderMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
import LeanPractice.PathOverlap.Internal.FinitePartitionMaxima

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem sizeBiasedDisorderMeasure_spec : (
∀ (d : ℕ) (hd : 0 < d)
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ),
  let Q : Measure Ω := sizeBiasedDisorderMeasure hd ν β hExp P ω
    (fun j => (hLaw j).aemeasurable_fst) N
  IsProbabilityMeasure Q ∧
    ∀ A : Set Ω, MeasurableSet A →
      Q A = ENNReal.ofReal
        (∫ z in A, normalizedPartitionFunction hd ν β hExp
          (fun j => ω j z) N ∂P)
) :=
by
  intro d hd ν _ β hExp Ω _ P _ ω hIndep hLaw N
  let W : Ω → ℝ := fun z =>
    normalizedPartitionFunction hd ν β hExp (fun j => ω j z) N
  have hW : Integrable W P :=
    integrable_normalizedPartitionFunction hd ν β hExp P ω hIndep hLaw N
  have hmean : (∫ z, W z ∂P) = 1 :=
    integral_normalizedPartitionFunction hd ν β hExp P ω hIndep hLaw N
  have hevent : ∀ A : Set Ω, MeasurableSet A →
      sizeBiasedDisorderMeasure hd ν β hExp P ω
        (fun j => (hLaw j).aemeasurable_fst) N A =
      ENNReal.ofReal (∫ z in A, W z ∂P) := by
    intro A hA
    change (P.withDensity (fun z => ENNReal.ofReal (W z))) A = _
    rw [withDensity_apply _ hA]
    exact (ofReal_integral_eq_lintegral_ofReal hW.integrableOn
      (ae_of_all _ fun z =>
        (normalizedPartitionFunction_pos hd ν β hExp (fun j => ω j z) N).le)).symm
  refine ⟨⟨?_⟩, hevent⟩
  simpa only [Measure.restrict_univ, hmean, ENNReal.ofReal_one]
    using hevent Set.univ MeasurableSet.univ

end
end LeanPractice.PathOverlap.Internal
