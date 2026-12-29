module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

/-! Elementary square-root estimates for a nonnegative integrable weight.
These ordinary analysis helpers will be applied to the existing normalized
partition function; no probability law or polymer definition is introduced.
The event estimate is the Cauchy--Schwarz step in the appendix's passage
from a rare event and its small size-biased complement to a fractional moment.
-/

open MeasureTheory
namespace LeanPractice.PathOverlap.Internal
public section

theorem memLp_sqrt_of_integrable_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : Ω → ℝ) (hf : Integrable f P) (hpos : 0 ≤ᵐ[P] f) :
    MemLp (fun z => Real.sqrt (f z)) 2 P := by
  have hm : AEStronglyMeasurable (fun z => Real.sqrt (f z)) P :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have heq : (fun z => Real.sqrt (f z) ^ 2) =ᵐ[P] f :=
    hpos.mono (fun z hz => Real.sq_sqrt hz)
  exact (memLp_two_iff_integrable_sq hm).2 (hf.congr heq.symm)

theorem setIntegral_sqrt_le_sqrt_integral_mul_sqrt_measure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (f : Ω → ℝ) (hf : Integrable f P) (hpos : 0 ≤ᵐ[P] f) (A : Set Ω) :
    (∫ z in A, Real.sqrt (f z) ∂P) ≤
      Real.sqrt (∫ z in A, f z ∂P) * Real.sqrt (P.real A) := by
  have hposA : 0 ≤ᵐ[P.restrict A] f := ae_restrict_of_ae hpos
  have hLp : MemLp (fun z => Real.sqrt (f z)) 2 (P.restrict A) :=
    memLp_sqrt_of_integrable_nonneg (P.restrict A) f hf.integrableOn hposA
  have hOne : MemLp (fun _ : Ω => (1 : ℝ)) 2 (P.restrict A) := memLp_const 1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun z => Real.sqrt_nonneg (f z)) (ae_of_all _ fun _ => zero_le_one)
    (by simpa only [ENNReal.ofReal_ofNat] using hLp)
    (by simpa only [ENNReal.ofReal_ofNat] using hOne)
  have heq : (fun z => Real.sqrt (f z) ^ 2) =ᵐ[P.restrict A] f :=
    hposA.mono (fun z hz => Real.sq_sqrt hz)
  simp only [mul_one, Real.rpow_two, one_pow] at h
  rw [integral_congr_ae heq] at h
  simpa only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ,
    Real.sqrt_eq_rpow] using h

theorem integral_sqrt_le_sqrt_measure_add_sqrt_compl
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → ℝ) (hf : Integrable f P) (hpos : 0 ≤ᵐ[P] f)
    (hmean : (∫ z, f z ∂P) = 1) (A : Set Ω) (hA : MeasurableSet A) :
    (∫ z, Real.sqrt (f z) ∂P) ≤
      Real.sqrt (P.real A) + Real.sqrt (∫ z in Aᶜ, f z ∂P) := by
  have hsqrt : Integrable (fun z => Real.sqrt (f z)) P :=
    (memLp_sqrt_of_integrable_nonneg P f hf hpos).integrable (by norm_num)
  have hfirst : (∫ z in A, Real.sqrt (f z) ∂P) ≤ Real.sqrt (P.real A) := by
    have hmass : (∫ z in A, f z ∂P) ≤ 1 := by
      rw [← hmean]
      exact setIntegral_le_integral hf hpos
    have hs : Real.sqrt (∫ z in A, f z ∂P) ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hmass
    exact (setIntegral_sqrt_le_sqrt_integral_mul_sqrt_measure P f hf hpos A).trans
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) hs)
  have hsecond : (∫ z in Aᶜ, Real.sqrt (f z) ∂P) ≤
      Real.sqrt (∫ z in Aᶜ, f z ∂P) := by
    have hs : Real.sqrt (P.real Aᶜ) ≤ 1 := by
      simpa only [Real.sqrt_one] using
        Real.sqrt_le_sqrt (measureReal_le_one (μ := P) (s := Aᶜ))
    exact (setIntegral_sqrt_le_sqrt_integral_mul_sqrt_measure P f hf hpos Aᶜ).trans
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) hs)
  rw [← integral_add_compl hA hsqrt]
  exact add_le_add hfirst hsecond

end
end LeanPractice.PathOverlap.Internal
