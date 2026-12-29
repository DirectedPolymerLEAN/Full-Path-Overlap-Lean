module

public import LeanPractice.PathOverlap.Frozen.LowTemperature.FiniteEnvironmentTiltDensity
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Measure.WithDensity
import LeanPractice.PathOverlap.Internal.LowTemperature.SingleSiteTilt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalization of the approved finite environment tilt

Ordinary implementation support for Lacoin, arXiv:0901.0699v3, (3.19) and
(4.42), on the approved broader signed-parameter and finite-index carriers.
The law and independence hypotheses refer to the actual disorder coordinates.
Product integrability and normalization are proved here, not assumed.
No new density or probability-law definition is introduced.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators
universe u v
namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

theorem finiteEnvironmentTiltDensity_pos {ι : Type u}
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ)
    (ht : Integrable (fun x : ℝ => Real.exp (t * x)) ν)
    (A : Finset ι) (η : ι → ℝ) :
    0 < finiteEnvironmentTiltDensity ν t ht A η := by
  exact Finset.prod_pos fun _ _ => Real.exp_pos _

theorem finiteEnvironmentTiltDensity_eq_exp_sum {ι : Type u}
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ)
    (ht : Integrable (fun x : ℝ => Real.exp (t * x)) ν)
    (A : Finset ι) (η : ι → ℝ) :
    finiteEnvironmentTiltDensity ν t ht A η =
      Real.exp (t * (∑ j ∈ A, η j) - (A.card : ℝ) * cgf id ν t) := by
  simp only [finiteEnvironmentTiltDensity, ← Real.exp_sum, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]

theorem aemeasurable_finiteEnvironmentTiltDensity {ι : Type u} {Ω : Type v}
    [MeasurableSpace Ω] (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ)
    (ht : Integrable (fun x : ℝ => Real.exp (t * x)) ν)
    (P : Measure Ω) (X : ι → Ω → ℝ) (hX : ∀ j, AEMeasurable (X j) P)
    (A : Finset ι) :
    AEMeasurable (fun z => finiteEnvironmentTiltDensity ν t ht A (fun j => X j z)) P := by
  simp only [finiteEnvironmentTiltDensity_eq_exp_sum]
  simpa only [Finset.sum_apply] using
    (((Finset.aemeasurable_sum A (fun j _ => hX j)).const_mul t).sub_const
      ((A.card : ℝ) * cgf id ν t)).exp

private theorem mgf_sum_iid {ι : Type u} {Ω : Type v} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hi : iIndepFun X P)
    (hLaw : ∀ j, IdentDistrib (X j) id P ν) (A : Finset ι) (t : ℝ) :
    mgf (fun z => ∑ j ∈ A, X j z) P t = (mgf id ν t) ^ A.card := by
  have h := hi.mgf_sum₀ (fun j => (hLaw j).aemeasurable_fst) A (t := t)
  have hsum : (∑ j ∈ A, X j) = (fun z => ∑ j ∈ A, X j z) := by
    funext z
    exact Finset.sum_apply z A X
  rw [hsum] at h
  rw [h]
  calc
    (∏ j ∈ A, mgf (X j) P t) = ∏ _j ∈ A, mgf id ν t :=
      Finset.prod_congr rfl (fun j _ => mgf_congr_of_identDistrib _ _ (hLaw j) t)
    _ = _ := by rw [Finset.prod_const]

theorem integrable_finiteEnvironmentTiltDensity {ι : Type u} {Ω : Type v}
    [MeasurableSpace Ω] (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ)
    (ht : Integrable (fun x : ℝ => Real.exp (t * x)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ι → Ω → ℝ)
    (hi : iIndepFun X P) (hLaw : ∀ j, IdentDistrib (X j) id P ν)
    (A : Finset ι) :
    Integrable (fun z => finiteEnvironmentTiltDensity ν t ht A (fun j => X j z)) P := by
  have hp : 0 < mgf (fun z => ∑ j ∈ A, X j z) P t := by
    rw [mgf_sum_iid ν P X hi hLaw A t]
    exact pow_pos (mgf_pos (X := id) ht) _
  have hs := mgf_pos_iff.mp hp
  simpa only [finiteEnvironmentTiltDensity_eq_exp_sum, Real.exp_sub] using
    hs.div_const (Real.exp ((A.card : ℝ) * cgf id ν t))

theorem integral_finiteEnvironmentTiltDensity {ι : Type u} {Ω : Type v}
    [MeasurableSpace Ω] (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ)
    (ht : Integrable (fun x : ℝ => Real.exp (t * x)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ι → Ω → ℝ)
    (hi : iIndepFun X P) (hLaw : ∀ j, IdentDistrib (X j) id P ν)
    (A : Finset ι) :
    (∫ z, finiteEnvironmentTiltDensity ν t ht A (fun j => X j z) ∂P) = 1 := by
  simp only [finiteEnvironmentTiltDensity_eq_exp_sum, Real.exp_sub, integral_div]
  change mgf (fun z => ∑ j ∈ A, X j z) P t /
    Real.exp ((A.card : ℝ) * cgf id ν t) = 1
  rw [mgf_sum_iid ν P X hi hLaw A t, Real.exp_nat_mul, ← div_pow]
  have hone : mgf id ν t / Real.exp (cgf id ν t) = 1 := by
    simpa only [mgf, id_eq, Real.exp_sub, integral_div] using integral_normalized_exponential ν ht
  rw [hone, one_pow]

theorem isProbabilityMeasure_withDensity_finiteEnvironmentTiltDensity
    {ι : Type u} {Ω : Type v} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ)
    (ht : Integrable (fun x : ℝ => Real.exp (t * x)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ι → Ω → ℝ)
    (hi : iIndepFun X P) (hLaw : ∀ j, IdentDistrib (X j) id P ν)
    (A : Finset ι) :
    IsProbabilityMeasure (P.withDensity (fun z =>
      ENNReal.ofReal (finiteEnvironmentTiltDensity ν t ht A (fun j => X j z)))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_finiteEnvironmentTiltDensity ν t ht P X hi hLaw A)
      (Eventually.of_forall fun z => (finiteEnvironmentTiltDensity_pos ν t ht A _).le),
    integral_finiteEnvironmentTiltDensity ν t ht P X hi hLaw A, ENNReal.ofReal_one]

end
end LeanPractice.PathOverlap.Internal.LowTemperature
