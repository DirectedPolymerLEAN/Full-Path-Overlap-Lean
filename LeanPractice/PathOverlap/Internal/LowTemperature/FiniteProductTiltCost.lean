module

public import LeanPractice.PathOverlap.Internal.LowTemperature.FiniteProductTiltBasic
public import LeanPractice.PathOverlap.Internal.LowTemperature.CumulantBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inverse moment of the finite iid tilt

Ordinary implementation support for Lacoin, arXiv:0901.0699v3, (3.19)--(3.20),
at the square-root exponent. The density is the exact approved finite product.
Both selected one-site moments are used for the general inverse identity.
The small-negative-tilt result derives these moments and a uniform radius from
only the original law's absolute exponential moment, mean and second moment.
No new tilted-law or geometric definition is introduced.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
universe u v
namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

theorem inv_finiteEnvironmentTiltDensity_eq {ι : Type u}
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ)
    (ht : Integrable (fun x : ℝ => Real.exp (t * x)) ν)
    (hneg : Integrable (fun x : ℝ => Real.exp (-t * x)) ν)
    (A : Finset ι) (η : ι → ℝ) :
    (finiteEnvironmentTiltDensity ν t ht A η)⁻¹ =
      Real.exp ((A.card : ℝ) * (cgf id ν t + cgf id ν (-t))) *
        finiteEnvironmentTiltDensity ν (-t) hneg A η := by
  rw [finiteEnvironmentTiltDensity_eq_exp_sum, finiteEnvironmentTiltDensity_eq_exp_sum,
    ← Real.exp_neg, ← Real.exp_add]
  congr 1
  ring

theorem integrable_inv_finiteEnvironmentTiltDensity {ι : Type u} {Ω : Type v}
    [MeasurableSpace Ω] (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ)
    (ht : Integrable (fun x : ℝ => Real.exp (t * x)) ν)
    (hneg : Integrable (fun x : ℝ => Real.exp (-t * x)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ι → Ω → ℝ)
    (hi : iIndepFun X P) (hLaw : ∀ j, IdentDistrib (X j) id P ν)
    (A : Finset ι) :
    Integrable (fun z => (finiteEnvironmentTiltDensity ν t ht A (fun j => X j z))⁻¹) P := by
  simp only [inv_finiteEnvironmentTiltDensity_eq ν t ht hneg]
  exact (integrable_finiteEnvironmentTiltDensity ν (-t) hneg P X hi hLaw A).const_mul _

theorem integral_inv_finiteEnvironmentTiltDensity {ι : Type u} {Ω : Type v}
    [MeasurableSpace Ω] (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ)
    (ht : Integrable (fun x : ℝ => Real.exp (t * x)) ν)
    (hneg : Integrable (fun x : ℝ => Real.exp (-t * x)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ι → Ω → ℝ)
    (hi : iIndepFun X P) (hLaw : ∀ j, IdentDistrib (X j) id P ν)
    (A : Finset ι) :
    (∫ z, (finiteEnvironmentTiltDensity ν t ht A (fun j => X j z))⁻¹ ∂P) =
      Real.exp ((A.card : ℝ) * (cgf id ν t + cgf id ν (-t))) := by
  simp only [inv_finiteEnvironmentTiltDensity_eq ν t ht hneg, integral_const_mul,
    integral_finiteEnvironmentTiltDensity ν (-t) hneg P X hi hLaw A, mul_one]

theorem exists_small_negative_tilt_cost_bound (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x : ℝ, x ∂ν) = 0)
    (hsecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ r →
      ∃ hneg : Integrable (fun x : ℝ => Real.exp (-δ * x)) ν,
        ∀ {ι : Type u} {Ω : Type v} [MeasurableSpace Ω]
          (P : Measure Ω) [IsProbabilityMeasure P] (X : ι → Ω → ℝ)
          (_hi : iIndepFun X P) (_hLaw : ∀ j, IdentDistrib (X j) id P ν) (A : Finset ι),
          Integrable (fun z =>
            (finiteEnvironmentTiltDensity ν (-δ) hneg A (fun j => X j z))⁻¹) P ∧
          (∫ z, (finiteEnvironmentTiltDensity ν (-δ) hneg A (fun j => X j z))⁻¹ ∂P) ≤
            Real.exp (2 * (A.card : ℝ) * δ ^ 2) ∧
          Real.sqrt (∫ z,
            (finiteEnvironmentTiltDensity ν (-δ) hneg A (fun j => X j z))⁻¹ ∂P) ≤
            Real.exp ((A.card : ℝ) * δ ^ 2) := by
  obtain ⟨rc, hrc, hcost⟩ := exists_near_zero_cgf_cost_bound ν hmean hsecond hexp
  obtain ⟨a, ha, haexp⟩ := hexp
  refine ⟨min (rc / 2) (a / 2), lt_min (by linarith only [hrc])
    (by linarith only [ha]), fun δ hδ hδr => ?_⟩
  have hδrc : |δ| < rc := by
    rw [abs_of_nonneg hδ]
    have hle := hδr.trans (min_le_left (rc / 2) (a / 2))
    linarith only [hle, hrc]
  have hδa : |δ| ≤ a := by
    rw [abs_of_nonneg hδ]
    have hle := hδr.trans (min_le_right (rc / 2) (a / 2))
    linarith only [hle, ha]
  have hpos := integrable_exp_mul_of_integrable_exp_abs ν haexp hδa
  have hneg := integrable_exp_mul_of_integrable_exp_abs ν haexp
    (by simpa only [abs_neg] using hδa : |-δ| ≤ a)
  have hopp : Integrable (fun x : ℝ => Real.exp (- -δ * x)) ν := by
    simpa only [neg_neg] using hpos
  refine ⟨hneg, ?_⟩
  intro ι Ω instΩ P instP X hi hLaw A
  have hupper :
      (∫ z, (finiteEnvironmentTiltDensity ν (-δ) hneg A (fun j => X j z))⁻¹ ∂P) ≤
        Real.exp (2 * (A.card : ℝ) * δ ^ 2) := by
    rw [integral_inv_finiteEnvironmentTiltDensity ν (-δ) hneg hopp P X hi hLaw A]
    apply Real.exp_le_exp.mpr
    calc
      (A.card : ℝ) * (cgf id ν (-δ) + cgf id ν (- -δ)) ≤
          (A.card : ℝ) * (2 * δ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        simpa only [neg_neg, add_comm] using hcost δ hδrc
      _ = 2 * (A.card : ℝ) * δ ^ 2 := by ring
  refine ⟨integrable_inv_finiteEnvironmentTiltDensity ν (-δ) hneg hopp P X hi hLaw A,
    hupper, ?_⟩
  calc
    Real.sqrt (∫ z,
        (finiteEnvironmentTiltDensity ν (-δ) hneg A (fun j => X j z))⁻¹ ∂P) ≤
        Real.sqrt (Real.exp (2 * (A.card : ℝ) * δ ^ 2)) := Real.sqrt_le_sqrt hupper
    _ = Real.exp ((A.card : ℝ) * δ ^ 2) := by
      rw [← Real.exp_half]
      congr 1
      ring

end
end LeanPractice.PathOverlap.Internal.LowTemperature
