module

public import Mathlib.Probability.Moments.Tilted
import Mathlib.Tactic.Ring

/-!
# Exact single-site negative-tilt formulas

Ordinary support for Lacoin, arXiv:0901.0699v3, (3.19)--(3.21).
The measure is Mathlib's existing `Measure.tilted`; no new density or polymer
definition is introduced. Integrability is established at each exponential
parameter that is used.
-/

open MeasureTheory ProbabilityTheory
open scoped Topology

namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

theorem integrable_normalized_exponential (ν : Measure ℝ) {t : ℝ}
    (ht : Integrable (fun x : ℝ => Real.exp (t * x)) ν) :
    Integrable (fun x : ℝ => Real.exp (t * x - cgf id ν t)) ν := by
  simp only [Real.exp_sub]
  exact ht.div_const _

theorem integral_normalized_exponential (ν : Measure ℝ) [IsProbabilityMeasure ν] {t : ℝ}
    (ht : Integrable (fun x : ℝ => Real.exp (t * x)) ν) :
    (∫ x : ℝ, Real.exp (t * x - cgf id ν t) ∂ν) = 1 := by
  simp only [Real.exp_sub, integral_div]
  change mgf id ν t / Real.exp (cgf id ν t) = 1
  rw [exp_cgf (X := id) ht, div_self (mgf_pos (X := id) ht).ne']

theorem negative_tilt_inverse_density (ν : Measure ℝ) [IsProbabilityMeasure ν] {δ : ℝ}
    (hδ : Integrable (fun x : ℝ => Real.exp (δ * x)) ν) :
    Integrable (fun x : ℝ =>
      (Real.exp (-δ * x - cgf id ν (-δ)))⁻¹) ν ∧
    (∫ x : ℝ, (Real.exp (-δ * x - cgf id ν (-δ)))⁻¹ ∂ν) =
      Real.exp (cgf id ν δ + cgf id ν (-δ)) := by
  have heq : (fun x : ℝ => (Real.exp (-δ * x - cgf id ν (-δ)))⁻¹) =
      fun x : ℝ => Real.exp (cgf id ν (-δ)) * Real.exp (δ * x) := by
    funext x
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  rw [heq]
  refine ⟨hδ.const_mul _, ?_⟩
  rw [integral_const_mul]
  change Real.exp (cgf id ν (-δ)) * mgf id ν δ = _
  rw [← exp_cgf (X := id) hδ, ← Real.exp_add, add_comm]

theorem integrable_normalized_exponential_under_negative_tilt (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {β δ : ℝ}
    (hneg : Integrable (fun x : ℝ => Real.exp (-δ * x)) ν)
    (hshift : Integrable (fun x : ℝ => Real.exp ((β - δ) * x)) ν) :
    Integrable (fun x : ℝ => Real.exp (β * x - cgf id ν β))
      (ν.tilted (fun x : ℝ => -δ * x)) := by
  rw [integrable_tilted_iff hneg]
  have heq : (fun x : ℝ => Real.exp (-δ * x) •
      Real.exp (β * x - cgf id ν β)) =
      fun x : ℝ => Real.exp ((β - δ) * x) / Real.exp (cgf id ν β) := by
    funext x
    rw [smul_eq_mul, ← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  rw [heq]
  exact hshift.div_const _

theorem integral_normalized_exponential_under_negative_tilt (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {β δ : ℝ}
    (hneg : Integrable (fun x : ℝ => Real.exp (-δ * x)) ν)
    (hshift : Integrable (fun x : ℝ => Real.exp ((β - δ) * x)) ν) :
    (∫ x : ℝ, Real.exp (β * x - cgf id ν β)
      ∂(ν.tilted (fun x : ℝ => -δ * x))) =
      Real.exp (cgf id ν (β - δ) - cgf id ν (-δ) - cgf id ν β) := by
  have heq : (fun x : ℝ => Real.exp (-δ * x - cgf id ν (-δ)) •
      Real.exp (β * x - cgf id ν β)) =
      fun x : ℝ => Real.exp ((β - δ) * x) *
        Real.exp (-cgf id ν (-δ) - cgf id ν β) := by
    funext x
    simp only [smul_eq_mul, ← Real.exp_add]
    congr 1
    ring
  have ht := integral_tilted_mul_eq_cgf (X := id) (μ := ν) (t := -δ)
    (fun x : ℝ => Real.exp (β * x - cgf id ν β)) hneg
  simp only [id_eq] at ht
  rw [ht, heq, integral_mul_const]
  change mgf id ν (β - δ) * Real.exp (-cgf id ν (-δ) - cgf id ν β) = _
  rw [← exp_cgf (X := id) hshift, ← Real.exp_add]
  congr 1
  ring

end
end LeanPractice.PathOverlap.Internal.LowTemperature
