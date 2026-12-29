module

public import LeanPractice.PathOverlap.Internal.FiniteNoiseVarianceCap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! A finite-horizon terminal tail bound from a predictable variance cap. -/
open MeasureTheory Set
open scoped BigOperators NNReal ENNReal
namespace LeanPractice.PathOverlap.Internal
public section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem min_div_level (b a : ℝ) (ha : 0 < a) :
    min (b / a) 1 = min b a / a := by
  by_cases h : b ≤ a
  · rw [min_eq_left h, min_eq_left ((div_le_one ha).mpr h)]
  · have h' : a ≤ b := (lt_of_not_ge h).le
    rw [min_eq_right h', min_eq_right ((one_le_div ha).mpr h'), div_self ha.ne']

theorem finiteNoiseSum_tail_bound (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (c η : ℕ → Ω → ℝ) (R : ℕ) (C H v : ℝ≥0)
    (hc : ∀ i < R, StronglyMeasurable[ℱ i] (c i))
    (hη : ∀ i < R, StronglyMeasurable[ℱ (i + 1)] (η i))
    (hcb : ∀ i < R, ∀ z, |c i z| ≤ C) (hηb : ∀ i < R, ∀ z, |η i z| ≤ H)
    (hcenter : ∀ i < R, P[η i | ℱ i] =ᵐ[P] 0)
    (hvar : ∀ i < R, P[(fun z => η i z ^ 2) | ℱ i] =ᵐ[P] fun _ => (v : ℝ))
    (a : ℝ) (ha : 0 < a) :
    P {z | a < |finiteNoiseSum c η R z|} ≤
      (∫⁻ z, ENNReal.ofReal (min (finiteNoiseVariance v c R z / a ^ 2) 1) ∂P) +
        P {z | a ^ 2 < finiteNoiseVariance v c R z} := by
  let ca := varianceCappedCoefficient v c (a ^ 2)
  let B := finiteNoiseVariance v c R
  let Sa := finiteNoiseSum ca η R
  let Ba := finiteNoiseVariance v ca R
  let K := fun z => min (B z / a ^ 2) 1
  let L := fun z => min (B z) (a ^ 2)
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hcam (i : ℕ) (hi : i < R) : StronglyMeasurable[ℱ i] (ca i) :=
    stronglyMeasurable_varianceCappedCoefficient ℱ v c R hc (a ^ 2) i hi
  have hcab (i : ℕ) (hi : i < R) (z : Ω) : |ca i z| ≤ C :=
    (varianceCappedCoefficient_abs_le v c (a ^ 2) i z).trans (hcb i hi z)
  have hSm : StronglyMeasurable Sa :=
    (stronglyMeasurable_finiteNoiseSum ℱ ca η R hcam hη).mono (ℱ.le R)
  have hSi : Integrable (fun z => Sa z ^ 2) P :=
    integrable_real_pow_of_bound P Sa hSm (R * ((C : ℝ) * H))
      (finiteNoiseSum_abs_le ca η R C H C.property hcab hηb) 2
  have hcm (i : ℕ) (hi : i < R) : StronglyMeasurable (c i) := (hc i hi).mono (ℱ.le i)
  have hB : StronglyMeasurable B := stronglyMeasurable_finiteNoiseVariance mΩ v c R hcm
  have hB0 (z : Ω) : 0 ≤ B z := finiteNoiseVariance_nonneg v c R z
  have hBa : Integrable Ba P := by
    apply integrable_finsetSum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact (integrable_real_pow_of_bound P (ca i) ((hcam i hi').mono (ℱ.le i))
      C (hcab i hi') 2).const_mul v
  have hL : Integrable L P := by
    apply Integrable.of_bound (hB.measurable.min measurable_const).stronglyMeasurable.aestronglyMeasurable (a ^ 2)
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hB0 z) ha2.le)]
      exact min_le_right _ _
  have hK0 (z : Ω) : 0 ≤ K z := le_min (div_nonneg (hB0 z) ha2.le) zero_le_one
  have hK : Integrable K P := by
    apply Integrable.of_bound
      ((hB.measurable.div_const (a ^ 2)).min measurable_const).stronglyMeasurable.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hK0 z)]
      exact min_le_right _ _
  have hiso : (∫ z, Sa z ^ 2 ∂P) = ∫ z, Ba z ∂P :=
    finiteNoiseSum_square_integral_eq_variance P ℱ ca η R C H v hcam hη hcab hηb hcenter hvar
  have hcap : (∫ z, Ba z ∂P) ≤ ∫ z, L z ∂P :=
    integral_mono hBa hL (finiteNoiseVariance_capped_le v c (a ^ 2) ha2.le R)
  have hnorm : (∫ z, L z ∂P) / a ^ 2 = ∫ z, K z ∂P := by
    have heq : K = fun z => L z * (a ^ 2)⁻¹ := by
      funext z
      change min (B z / a ^ 2) 1 = min (B z) (a ^ 2) * (a ^ 2)⁻¹
      rw [min_div_level _ _ ha2, div_eq_mul_inv]
    rw [heq, integral_mul_const, div_eq_mul_inv]
  let A := {z | a ^ 2 ≤ Sa z ^ 2}
  let D := {z | a ^ 2 < B z}
  have hmarkov : P.real A ≤ ∫ z, K z ∂P := by
    have h := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall (fun z => sq_nonneg (Sa z))) hSi (a ^ 2)
    have h' : P.real A ≤ (∫ z, Sa z ^ 2 ∂P) / a ^ 2 := by
      apply (le_div_iff₀ ha2).mpr
      simpa only [mul_comm] using h
    rw [hiso] at h'
    exact h'.trans ((div_le_div_of_nonneg_right hcap ha2.le).trans_eq hnorm)
  have hsubset : {z | a < |finiteNoiseSum c η R z|} ⊆ A ∪ D := by
    intro z hz
    by_cases hv : a ^ 2 < B z
    · exact Or.inr hv
    · apply Or.inl
      change a ^ 2 ≤ Sa z ^ 2
      have heq := finiteNoiseSum_capped_eq v c η (a ^ 2) R z (le_of_not_gt hv)
      change Sa z = finiteNoiseSum c η R z at heq
      rw [heq]
      have hs := sq_abs (finiteNoiseSum c η R z)
      have hs0 := abs_nonneg (finiteNoiseSum c η R z)
      change a < |finiteNoiseSum c η R z| at hz
      nlinarith only [hz, hs, hs0, ha]
  have hreal : P.real {z | a < |finiteNoiseSum c η R z|} ≤
      (∫ z, K z ∂P) + P.real D :=
    (measureReal_mono hsubset).trans ((measureReal_union_le A D).trans (add_le_add hmarkov le_rfl))
  have h := ENNReal.ofReal_le_ofReal hreal
  rw [ofReal_measureReal, ENNReal.ofReal_add (integral_nonneg hK0) measureReal_nonneg,
    ofReal_integral_eq_lintegral_ofReal hK (Filter.Eventually.of_forall hK0), ofReal_measureReal] at h
  exact h

end
end LeanPractice.PathOverlap.Internal
