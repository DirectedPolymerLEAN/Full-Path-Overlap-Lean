module

public import LeanPractice.PathOverlap.Internal.AuxiliaryOneSite
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! Calculus in the bounded perturbation coefficient, with physical temperature fixed. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem integrable_exp_boundedDisorderObservable
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    Integrable (fun x => Real.exp (t * boundedDisorderObservable x)) μ := by
  apply (integrable_const (Real.exp |t|)).mono'
    (Real.continuous_exp.comp (continuous_const.mul
      continuous_boundedDisorderObservable)).measurable.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    change ‖Real.exp (t * boundedDisorderObservable x)‖ ≤ Real.exp |t|
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_boundedDisorderObservable_le_abs t x)

theorem integrableExpSet_boundedDisorderObservable
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    integrableExpSet boundedDisorderObservable μ = Set.univ := by
  apply Set.eq_univ_of_forall
  intro t
  exact integrable_exp_boundedDisorderObservable μ t

theorem mgf_boundedDisorderObservable_tilted
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (t : ℝ) :
    mgf boundedDisorderObservable (ν.tilted (fun x => β.val * x)) t =
      (∫ x, Real.exp (β.val * x + t * boundedDisorderObservable x) ∂ν) /
        mgf id ν β.val := by
  change (∫ x, Real.exp (t * boundedDisorderObservable x)
      ∂(ν.tilted (fun x => β.val * x))) =
    (∫ x, Real.exp (β.val * x + t * boundedDisorderObservable x) ∂ν) /
      (∫ x, Real.exp (β.val * x) ∂ν)
  rw [integral_tilted, ← integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [smul_eq_mul, Real.exp_add]
    ring

theorem integral_boundedDisorderObservable_exp_tilted
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (t : ℝ) :
    (∫ x, boundedDisorderObservable x * Real.exp (t * boundedDisorderObservable x)
      ∂(ν.tilted (fun x => β.val * x))) =
      (∫ x, boundedDisorderObservable x *
        Real.exp (β.val * x + t * boundedDisorderObservable x) ∂ν) /
        mgf id ν β.val := by
  change (∫ x, boundedDisorderObservable x * Real.exp (t * boundedDisorderObservable x)
      ∂(ν.tilted (fun x => β.val * x))) =
    (∫ x, boundedDisorderObservable x *
      Real.exp (β.val * x + t * boundedDisorderObservable x) ∂ν) /
      (∫ x, Real.exp (β.val * x) ∂ν)
  rw [integral_tilted, ← integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [smul_eq_mul, Real.exp_add]
    ring

theorem auxiliaryAnnealedFreeEnergy_eq_cgf_tilted
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (t : ℝ) :
    auxiliaryAnnealedFreeEnergy ν β t =
      cgf id ν β.val + cgf boundedDisorderObservable (ν.tilted (fun x => β.val * x)) t := by
  change Real.log (∫ x, Real.exp (β.val * x + t * boundedDisorderObservable x) ∂ν) =
    Real.log (mgf id ν β.val) +
      Real.log (mgf boundedDisorderObservable (ν.tilted (fun x => β.val * x)) t)
  rw [mgf_boundedDisorderObservable_tilted,
    Real.log_div (integral_auxiliary_exponential_pos ν β t).ne'
      (mgf_pos β.property.2).ne']
  ring

theorem contDiff_auxiliaryAnnealedFreeEnergy
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (auxiliaryAnnealedFreeEnergy ν β) := by
  let μ : Measure ℝ := ν.tilted (fun x => β.val * x)
  let : IsProbabilityMeasure μ := isProbabilityMeasure_tilted β.property.2
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cgf boundedDisorderObservable μ) := by
    apply contDiff_iff_contDiffAt.2
    intro t
    have ht : t ∈ interior (integrableExpSet boundedDisorderObservable μ) := by
      rw [integrableExpSet_boundedDisorderObservable, interior_univ]
      exact mem_univ t
    exact (analyticAt_cgf ht).contDiffAt
  have heq : auxiliaryAnnealedFreeEnergy ν β =
      fun t => cgf id ν β.val + cgf boundedDisorderObservable μ t :=
    funext (auxiliaryAnnealedFreeEnergy_eq_cgf_tilted ν β)
  rw [heq]
  exact contDiff_const.add h

theorem integral_boundedDisorderObservable_normalizedWeight
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (t : ℝ) :
    (∫ x, boundedDisorderObservable x * auxiliaryNormalizedWeight ν β t x ∂ν) =
      (∫ x, boundedDisorderObservable x *
        Real.exp (β.val * x + t * boundedDisorderObservable x) ∂ν) /
        (∫ x, Real.exp (β.val * x + t * boundedDisorderObservable x) ∂ν) := by
  calc
    _ = ∫ x, (boundedDisorderObservable x *
        Real.exp (β.val * x + t * boundedDisorderObservable x)) /
          Real.exp (auxiliaryAnnealedFreeEnergy ν β t) ∂ν := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [auxiliaryNormalizedWeight, Real.exp_sub]
        ring
    _ = _ := by rw [integral_div, exp_auxiliaryAnnealedFreeEnergy]

theorem hasDerivAt_auxiliaryAnnealedFreeEnergy
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν) (t : ℝ) :
    HasDerivAt (auxiliaryAnnealedFreeEnergy ν β)
      (∫ x, boundedDisorderObservable x * auxiliaryNormalizedWeight ν β t x ∂ν) t := by
  let μ : Measure ℝ := ν.tilted (fun x => β.val * x)
  let : IsProbabilityMeasure μ := isProbabilityMeasure_tilted β.property.2
  have ht : t ∈ interior (integrableExpSet boundedDisorderObservable μ) := by
    rw [integrableExpSet_boundedDisorderObservable, interior_univ]
    exact mem_univ t
  have hD : HasDerivAt (cgf boundedDisorderObservable μ)
      ((∫ x, boundedDisorderObservable x *
        Real.exp (t * boundedDisorderObservable x) ∂μ) /
        mgf boundedDisorderObservable μ t) t :=
    (hasDerivAt_mgf ht).log
      (mgf_pos (X := boundedDisorderObservable) (μ := μ)
        (interior_subset (s := integrableExpSet boundedDisorderObservable μ) ht)).ne'
  have heq : auxiliaryAnnealedFreeEnergy ν β =
      fun u => cgf id ν β.val + cgf boundedDisorderObservable μ u :=
    funext (auxiliaryAnnealedFreeEnergy_eq_cgf_tilted ν β)
  have hA : HasDerivAt (auxiliaryAnnealedFreeEnergy ν β)
      ((∫ x, boundedDisorderObservable x *
        Real.exp (t * boundedDisorderObservable x) ∂μ) /
        mgf boundedDisorderObservable μ t) t := by
    rw [heq]
    exact hD.const_add (cgf id ν β.val)
  have hv : ((∫ x, boundedDisorderObservable x *
        Real.exp (t * boundedDisorderObservable x) ∂μ) /
        mgf boundedDisorderObservable μ t) =
      (∫ x, boundedDisorderObservable x * auxiliaryNormalizedWeight ν β t x ∂ν) := by
    dsimp only [μ]
    rw [integral_boundedDisorderObservable_exp_tilted,
      mgf_boundedDisorderObservable_tilted,
      integral_boundedDisorderObservable_normalizedWeight]
    have h0 : mgf id ν β.val ≠ 0 := (mgf_pos β.property.2).ne'
    exact div_div_div_cancel_right₀ h0 _ _
  rw [hv] at hA
  exact hA

end
end LeanPractice.PathOverlap.Internal
