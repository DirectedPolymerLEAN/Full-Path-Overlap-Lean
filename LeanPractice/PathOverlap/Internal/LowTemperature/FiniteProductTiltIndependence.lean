module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.FiniteEnvironmentTiltDensity
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Tilted
import DirectedPolymer.Frozen.EnvironmentTilts.TiltedMeasure
import DirectedPolymer.Frozen.EnvironmentTilts.CoordinateLaws

/-!
# Coordinate laws under the approved finite environment tilt

Ordinary implementation support for the fixed-path change of law in Lacoin,
arXiv:0901.0699v3, (4.42)--(4.43). The paper density is definitionally the
constant-law, constant-parameter instance of the fixed directed-polymer
library's density. Its established finite-cylinder argument supplies both
independence and the coordinate laws. No new measure is defined here.

The index type is arbitrary. Only one exponential moment is required;
coordinate AE measurability is supplied by the equal-law hypotheses.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
universe u v
namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

theorem withDensity_finiteEnvironmentTiltDensity_eq_tilted
    {ι : Type u} {Ω : Type v} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ)
    (ht : Integrable (fun x : ℝ => Real.exp (t * x)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ι → Ω → ℝ)
    (hi : iIndepFun X P) (hLaw : ∀ j, IdentDistrib (X j) id P ν)
    (A : Finset ι) :
    P.withDensity (fun z => ENNReal.ofReal
      (finiteEnvironmentTiltDensity ν t ht A (fun j => X j z))) =
      P.tilted (fun z => ∑ j ∈ A, t * X j z) := by
  exact (DirectedPolymer.finite_environment_tilt_eq_withDensity_and_isProbabilityMeasure
    (fun _ : ι => ν) A (fun _ => t) (fun _ _ => ht) P X hi hLaw).2.2.symm

theorem withDensity_finiteEnvironmentTiltDensity_absolutelyContinuous
    {ι : Type u} {Ω : Type v} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ)
    (ht : Integrable (fun x : ℝ => Real.exp (t * x)) ν)
    (P : Measure Ω) (X : ι → Ω → ℝ) (A : Finset ι) :
    P.withDensity (fun z => ENNReal.ofReal
      (finiteEnvironmentTiltDensity ν t ht A (fun j => X j z))) ≪ P := by
  exact withDensity_absolutelyContinuous _ _

theorem isProbabilityMeasure_iIndepFun_identDistrib_withDensity_finiteEnvironmentTiltDensity
    {ι : Type u} {Ω : Type v} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ)
    (ht : Integrable (fun x : ℝ => Real.exp (t * x)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ι → Ω → ℝ)
    (hi : iIndepFun X P) (hLaw : ∀ j, IdentDistrib (X j) id P ν)
    (A : Finset ι) :
    let Q := P.withDensity (fun z => ENNReal.ofReal
      (finiteEnvironmentTiltDensity ν t ht A (fun j => X j z)))
    IsProbabilityMeasure Q ∧ iIndepFun X Q ∧
      ∀ j, IdentDistrib (X j) id Q
        (if j ∈ A then ν.tilted (fun x : ℝ => t * x) else ν) := by
  classical
  dsimp only
  rw [withDensity_finiteEnvironmentTiltDensity_eq_tilted ν t ht P X hi hLaw A]
  exact ⟨(DirectedPolymer.finite_environment_tilt_eq_withDensity_and_isProbabilityMeasure
    (fun _ : ι => ν) A (fun _ => t) (fun _ _ => ht) P X hi hLaw).2.1,
    DirectedPolymer.iIndepFun_and_identDistrib_finite_environment_tilt
      (fun _ : ι => ν) A (fun _ => t) (fun _ _ => ht) P X hi hLaw⟩

end
end LeanPractice.PathOverlap.Internal.LowTemperature
