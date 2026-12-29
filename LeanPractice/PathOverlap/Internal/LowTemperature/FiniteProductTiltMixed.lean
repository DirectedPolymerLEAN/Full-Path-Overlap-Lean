module

public import LeanPractice.PathOverlap.Internal.LowTemperature.FiniteProductTiltBasic
public import Mathlib.Probability.Independence.Integration
import LeanPractice.PathOverlap.Internal.LowTemperature.SingleSiteTilt
import LeanPractice.PathOverlap.Internal.LowTemperature.NearZeroCumulants
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Mixed moment of two finite iid environment densities

Ordinary support below the approved literal finiteEnvironmentTiltDensity.
Coordinates split into A\B, B\A and A∩B. On the first two parts the factors
have expectation one; on the intersection the genuine selected s+t moment
supplies the cross-cumulant factor. Finite independence gives its expectation.
Strict positivity of that value then proves product integrability, rather than
assuming that the product of two integrable densities is integrable.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
universe u v
namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

private theorem integral_single_site_mixed_exponential
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (s t : ℝ)
    (hst : Integrable (fun x : ℝ => Real.exp ((s + t) * x)) ν) :
    (∫ x : ℝ, Real.exp (s * x - cgf id ν s) *
      Real.exp (t * x - cgf id ν t) ∂ν) =
      Real.exp (cgf id ν (s + t) - cgf id ν s - cgf id ν t) := by
  have heq : (fun x : ℝ => Real.exp (s * x - cgf id ν s) *
      Real.exp (t * x - cgf id ν t)) =
      fun x : ℝ => Real.exp (-(cgf id ν s + cgf id ν t)) * Real.exp ((s + t) * x) := by
    funext x
    simp only [← Real.exp_add]
    congr 1
    ring
  rw [heq, integral_const_mul]
  change Real.exp (-(cgf id ν s + cgf id ν t)) * mgf id ν (s + t) = _
  rw [← exp_cgf (X := id) hst, ← Real.exp_add]
  congr 1
  ring

theorem integral_finiteEnvironmentTiltDensity_mul {ι : Type u} [DecidableEq ι] {Ω : Type v}
    [MeasurableSpace Ω] (ν : Measure ℝ) [IsProbabilityMeasure ν] (s t : ℝ)
    (hs : Integrable (fun x : ℝ => Real.exp (s * x)) ν)
    (ht : Integrable (fun x : ℝ => Real.exp (t * x)) ν)
    (hst : Integrable (fun x : ℝ => Real.exp ((s + t) * x)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ι → Ω → ℝ)
    (hi : iIndepFun X P) (hLaw : ∀ j, IdentDistrib (X j) id P ν) (A B : Finset ι) :
    (∫ z, finiteEnvironmentTiltDensity ν s hs A (fun j => X j z) *
      finiteEnvironmentTiltDensity ν t ht B (fun j => X j z) ∂P) =
      Real.exp (((A ∩ B).card : ℝ) *
        (cgf id ν (s + t) - cgf id ν s - cgf id ν t)) := by
  let S : Finset ι := A ∪ B
  let φ (j : S) (x : ℝ) : ℝ :=
    (if j.val ∈ A then Real.exp (s * x - cgf id ν s) else 1) *
      (if j.val ∈ B then Real.exp (t * x - cgf id ν t) else 1)
  have hφ (j : S) : Measurable (φ j) := by
    dsimp only [φ]
    by_cases ha : j.val ∈ A <;> by_cases hb : j.val ∈ B <;>
      simp only [ha, hb, ite_true, ite_false] <;> fun_prop
  have hiS : iIndepFun (fun j : S => X j.val) P := hi.precomp Subtype.val_injective
  have hiφ : iIndepFun (fun j : S => fun z => φ j (X j.val z)) P :=
    hiS.comp φ hφ
  have hAE (j : S) : AEStronglyMeasurable (fun z => φ j (X j.val z)) P :=
    ((hφ j).comp_aemeasurable (hLaw j.val).aemeasurable_fst).aestronglyMeasurable
  have hprod := hiφ.integral_fun_prod_eq_prod_integral hAE
  have hEach (j : S) : (∫ z, φ j (X j.val z) ∂P) =
      if j.val ∈ A ∩ B then
        Real.exp (cgf id ν (s + t) - cgf id ν s - cgf id ν t) else 1 := by
    have he := ((hLaw j.val).comp (hφ j)).integral_eq
    simp only [Function.comp_def, id_eq] at he
    rw [he]
    by_cases ha : j.val ∈ A <;> by_cases hb : j.val ∈ B
    · simpa only [φ, ha, hb, ite_true, Finset.mem_inter, and_self] using
        integral_single_site_mixed_exponential ν s t hst
    · simpa only [φ, ha, hb, ite_true, ite_false, mul_one, Finset.mem_inter, and_false] using
        integral_normalized_exponential ν hs
    · simpa only [φ, ha, hb, ite_true, ite_false, one_mul, Finset.mem_inter, false_and] using
        integral_normalized_exponential ν ht
    · simp only [φ, ha, hb, ite_false, one_mul, Finset.mem_inter, false_and,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hSA : S ∩ A = A := Finset.inter_eq_right.mpr Finset.subset_union_left
  have hSB : S ∩ B = B := Finset.inter_eq_right.mpr Finset.subset_union_right
  have hSAB : S ∩ (A ∩ B) = A ∩ B :=
    Finset.inter_eq_right.mpr (Finset.inter_subset_left.trans Finset.subset_union_left)
  have hpoint (z : Ω) : (∏ j : S, φ j (X j.val z)) =
      finiteEnvironmentTiltDensity ν s hs A (fun j => X j z) *
        finiteEnvironmentTiltDensity ν t ht B (fun j => X j z) := by
    simp only [φ, Finset.prod_mul_distrib]
    rw [Finset.prod_coe_sort S (fun j : ι =>
      if j ∈ A then Real.exp (s * X j z - cgf id ν s) else 1),
      Finset.prod_coe_sort S (fun j : ι =>
        if j ∈ B then Real.exp (t * X j z - cgf id ν t) else 1)]
    simp only [Finset.prod_ite_mem, hSA, hSB,
      finiteEnvironmentTiltDensity]
  rw [← integral_congr_ae (Filter.Eventually.of_forall hpoint), hprod]
  simp_rw [hEach]
  rw [Finset.prod_coe_sort S (fun j : ι => if j ∈ A ∩ B then
    Real.exp (cgf id ν (s + t) - cgf id ν s - cgf id ν t) else 1),
    Finset.prod_ite_mem, hSAB]
  simp only [Finset.prod_const]
  rw [← Real.exp_nat_mul]

theorem integrable_finiteEnvironmentTiltDensity_mul {ι : Type u} [DecidableEq ι] {Ω : Type v}
    [MeasurableSpace Ω] (ν : Measure ℝ) [IsProbabilityMeasure ν] (s t : ℝ)
    (hs : Integrable (fun x : ℝ => Real.exp (s * x)) ν)
    (ht : Integrable (fun x : ℝ => Real.exp (t * x)) ν)
    (hst : Integrable (fun x : ℝ => Real.exp ((s + t) * x)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ι → Ω → ℝ)
    (hi : iIndepFun X P) (hLaw : ∀ j, IdentDistrib (X j) id P ν) (A B : Finset ι) :
    Integrable (fun z => finiteEnvironmentTiltDensity ν s hs A (fun j => X j z) *
      finiteEnvironmentTiltDensity ν t ht B (fun j => X j z)) P := by
  by_contra h
  have hz := integral_undef h
  rw [integral_finiteEnvironmentTiltDensity_mul ν s t hs ht hst P X hi hLaw A B] at hz
  exact (Real.exp_ne_zero _) hz


theorem exists_small_negative_positive_mixed_density_moments
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν) :
    ∃ r : ℝ, 0 < r ∧ ∀ β δ : ℝ, 0 ≤ β → β ≤ r → 0 ≤ δ → δ ≤ r →
      ∃ hneg : Integrable (fun x : ℝ => Real.exp (-δ * x)) ν,
      ∃ hbeta : Integrable (fun x : ℝ => Real.exp (β * x)) ν,
      ∃ _hshift : Integrable (fun x : ℝ => Real.exp ((β - δ) * x)) ν,
        ∀ {ι : Type u} [DecidableEq ι] {Ω : Type v} [MeasurableSpace Ω]
          (P : Measure Ω) [IsProbabilityMeasure P] (X : ι → Ω → ℝ)
          (_hi : iIndepFun X P) (_hLaw : ∀ j, IdentDistrib (X j) id P ν) (A B : Finset ι),
          Integrable (fun z => finiteEnvironmentTiltDensity ν (-δ) hneg A (fun j => X j z) *
            finiteEnvironmentTiltDensity ν β hbeta B (fun j => X j z)) P ∧
          (∫ z, finiteEnvironmentTiltDensity ν (-δ) hneg A (fun j => X j z) *
            finiteEnvironmentTiltDensity ν β hbeta B (fun j => X j z) ∂P) =
            Real.exp (((A ∩ B).card : ℝ) *
              (cgf id ν (β - δ) - cgf id ν (-δ) - cgf id ν β)) := by
  obtain ⟨a, ha, haexp⟩ := hexp
  refine ⟨a / 2, half_pos ha, fun β δ hβ hβr hδ hδr => ?_⟩
  have hβa : |β| ≤ a := by
    rw [abs_of_nonneg hβ]
    linarith only [hβr, ha]
  have hδa : |δ| ≤ a := by
    rw [abs_of_nonneg hδ]
    linarith only [hδr, ha]
  have hshifta : |β - δ| ≤ a := by
    rw [abs_le]
    constructor <;> linarith only [hβ, hδ, hβr, hδr, ha]
  have hneg := integrable_exp_mul_of_integrable_exp_abs ν haexp
    (by simpa only [abs_neg] using hδa : |-δ| ≤ a)
  have hbeta := integrable_exp_mul_of_integrable_exp_abs ν haexp hβa
  have hshift := integrable_exp_mul_of_integrable_exp_abs ν haexp hshifta
  have hplus : -δ + β = β - δ := by ring
  have hsum : Integrable (fun x : ℝ => Real.exp ((-δ + β) * x)) ν := by
    simpa only [hplus] using hshift
  refine ⟨hneg, hbeta, hshift, ?_⟩
  intro ι instι Ω instΩ P instP X hi hLaw A B
  refine ⟨integrable_finiteEnvironmentTiltDensity_mul ν (-δ) β hneg hbeta hsum
    P X hi hLaw A B, ?_⟩
  simpa only [hplus] using
    integral_finiteEnvironmentTiltDensity_mul ν (-δ) β hneg hbeta hsum P X hi hLaw A B

end
end LeanPractice.PathOverlap.Internal.LowTemperature
