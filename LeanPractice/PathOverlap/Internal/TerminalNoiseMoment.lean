module

public import LeanPractice.PathOverlap.Internal.FiniteNoiseTail
public import LeanPractice.PathOverlap.Internal.TerminalTailMoment
import Mathlib.Tactic

/-! The terminal square-root estimate, with predictable coefficient cutoffs removed. -/
open MeasureTheory Filter
open scoped BigOperators NNReal ENNReal Topology
namespace LeanPractice.PathOverlap.Internal
public section
variable {Ω : Type*}

@[expose] noncomputable def clippedNoiseCoefficient (c : ℕ → Ω → ℝ)
    (ℓ i : ℕ) (z : Ω) : ℝ := if |c i z| ≤ (ℓ : ℝ) then c i z else 0

theorem clippedNoiseCoefficient_abs_le (c : ℕ → Ω → ℝ) (ℓ i : ℕ) (z : Ω) :
    |clippedNoiseCoefficient c ℓ i z| ≤ ℓ := by
  unfold clippedNoiseCoefficient
  split_ifs with h
  · exact h
  · simp only [abs_zero, Nat.cast_nonneg]

theorem finiteNoiseVariance_clipped_le (v : ℝ≥0) (c : ℕ → Ω → ℝ)
    (ℓ R : ℕ) (z : Ω) :
    finiteNoiseVariance v (clippedNoiseCoefficient c ℓ) R z ≤ finiteNoiseVariance v c R z := by
  apply Finset.sum_le_sum
  intro i _
  change (v : ℝ) * (if |c i z| ≤ (ℓ : ℝ) then c i z else 0) ^ 2 ≤ (v : ℝ) * c i z ^ 2
  split_ifs
  · exact le_rfl
  · simp only [zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity

theorem finiteNoiseSum_clipped_eventually_eq (c η : ℕ → Ω → ℝ) (R : ℕ) (z : Ω) :
    ∀ᶠ ℓ : ℕ in atTop, finiteNoiseSum (clippedNoiseCoefficient c ℓ) η R z = finiteNoiseSum c η R z := by
  obtain ⟨L, hL⟩ := exists_nat_ge (∑ i ∈ Finset.range R, |c i z|)
  refine eventually_atTop.mpr ⟨L, fun ℓ hℓ => ?_⟩
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : |c i z| ≤ ∑ j ∈ Finset.range R, |c j z| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (c j z)) hi
  have hb : |c i z| ≤ (ℓ : ℝ) := hi'.trans (hL.trans (by exact_mod_cast hℓ))
  simp only [clippedNoiseCoefficient, hb, ↓reduceIte]

variable [mΩ : MeasurableSpace Ω]

theorem stronglyMeasurable_clippedNoiseCoefficient (ℱ : Filtration ℕ mΩ)
    (c : ℕ → Ω → ℝ) (ℓ i : ℕ) (hc : StronglyMeasurable[ℱ i] (c i)) :
    StronglyMeasurable[ℱ i] (clippedNoiseCoefficient c ℓ i) := by
  let : MeasurableSpace Ω := ℱ i
  exact StronglyMeasurable.ite
    (measurableSet_le (continuous_abs.measurable.comp hc.measurable) measurable_const)
    hc stronglyMeasurable_const

theorem lintegral_sqrt_finiteNoiseSum_le_of_bounded (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (c η : ℕ → Ω → ℝ) (R : ℕ) (C H v : ℝ≥0)
    (hc : ∀ i < R, StronglyMeasurable[ℱ i] (c i))
    (hη : ∀ i < R, StronglyMeasurable[ℱ (i + 1)] (η i))
    (hcb : ∀ i < R, ∀ z, |c i z| ≤ C) (hηb : ∀ i < R, ∀ z, |η i z| ≤ H)
    (hcenter : ∀ i < R, P[η i | ℱ i] =ᵐ[P] 0)
    (hvar : ∀ i < R, P[(fun z => η i z ^ 2) | ℱ i] =ᵐ[P] fun _ => (v : ℝ)) :
    (∫⁻ z, ENNReal.ofReal (Real.sqrt |finiteNoiseSum c η R z|) ∂P) ≤
      3 * (∫⁻ z, ENNReal.ofReal (Real.sqrt (Real.sqrt (finiteNoiseVariance v c R z))) ∂P) := by
  have hS := ((stronglyMeasurable_finiteNoiseSum ℱ c η R hc hη).mono (ℱ.le R)).measurable
  have hB := (stronglyMeasurable_finiteNoiseVariance mΩ v c R
    (fun i hi => (hc i hi).mono (ℱ.le i))).measurable
  exact terminal_sqrt_moment_of_tail_bound P (fun z => |finiteNoiseSum c η R z|)
    (finiteNoiseVariance v c R) (continuous_abs.measurable.comp hS) hB
    (finiteNoiseVariance_nonneg v c R)
    (finiteNoiseSum_tail_bound P ℱ c η R C H v hc hη hcb hηb hcenter hvar)

theorem lintegral_sqrt_finiteNoiseSum_le (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (c η : ℕ → Ω → ℝ) (R : ℕ) (H v : ℝ≥0)
    (hc : ∀ i < R, StronglyMeasurable[ℱ i] (c i))
    (hη : ∀ i < R, StronglyMeasurable[ℱ (i + 1)] (η i))
    (hηb : ∀ i < R, ∀ z, |η i z| ≤ H)
    (hcenter : ∀ i < R, P[η i | ℱ i] =ᵐ[P] 0)
    (hvar : ∀ i < R, P[(fun z => η i z ^ 2) | ℱ i] =ᵐ[P] fun _ => (v : ℝ)) :
    (∫⁻ z, ENNReal.ofReal (Real.sqrt |finiteNoiseSum c η R z|) ∂P) ≤
      3 * (∫⁻ z, ENNReal.ofReal (Real.sqrt (Real.sqrt (finiteNoiseVariance v c R z))) ∂P) := by
  let f := fun (ℓ : ℕ) (z : Ω) =>
    ENNReal.ofReal (Real.sqrt |finiteNoiseSum (clippedNoiseCoefficient c ℓ) η R z|)
  have hcm (ℓ i : ℕ) (hi : i < R) : StronglyMeasurable[ℱ i] (clippedNoiseCoefficient c ℓ i) :=
    stronglyMeasurable_clippedNoiseCoefficient ℱ c ℓ i (hc i hi)
  have hfm (ℓ : ℕ) : Measurable (f ℓ) := by
    have hm := ((stronglyMeasurable_finiteNoiseSum ℱ (clippedNoiseCoefficient c ℓ) η R
      (hcm ℓ) hη).mono (ℱ.le R)).measurable
    exact (continuous_abs.measurable.comp hm).sqrt.ennreal_ofReal
  have hbound (ℓ : ℕ) : (∫⁻ z, f ℓ z ∂P) ≤
      3 * (∫⁻ z, ENNReal.ofReal (Real.sqrt (Real.sqrt (finiteNoiseVariance v c R z))) ∂P) := by
    have h := lintegral_sqrt_finiteNoiseSum_le_of_bounded P ℱ (clippedNoiseCoefficient c ℓ) η R
      (ℓ : ℝ≥0) H v (hcm ℓ) hη (fun i _ z => clippedNoiseCoefficient_abs_le c ℓ i z)
      hηb hcenter hvar
    refine h.trans ?_
    gcongr with z
    exact finiteNoiseVariance_clipped_le v c ℓ R z
  have hlim (z : Ω) : liminf (fun ℓ => f ℓ z) atTop =
      ENNReal.ofReal (Real.sqrt |finiteNoiseSum c η R z|) := by
    have he : (fun ℓ => f ℓ z) =ᶠ[atTop] fun _ => ENNReal.ofReal (Real.sqrt |finiteNoiseSum c η R z|) := by
      filter_upwards [finiteNoiseSum_clipped_eventually_eq c η R z] with ℓ hℓ
      simp only [f, hℓ]
    exact (tendsto_const_nhds.congr' he.symm).liminf_eq
  calc
    _ = ∫⁻ z, liminf (fun ℓ => f ℓ z) atTop ∂P := lintegral_congr (fun z => (hlim z).symm)
    _ ≤ liminf (fun ℓ => ∫⁻ z, f ℓ z ∂P) atTop := lintegral_liminf_le hfm
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hbound)

theorem integral_sqrt_finiteNoiseSum_le (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (c η : ℕ → Ω → ℝ) (R : ℕ) (H v : ℝ≥0)
    (hc : ∀ i < R, StronglyMeasurable[ℱ i] (c i))
    (hη : ∀ i < R, StronglyMeasurable[ℱ (i + 1)] (η i))
    (hηb : ∀ i < R, ∀ z, |η i z| ≤ H)
    (hcenter : ∀ i < R, P[η i | ℱ i] =ᵐ[P] 0)
    (hvar : ∀ i < R, P[(fun z => η i z ^ 2) | ℱ i] =ᵐ[P] fun _ => (v : ℝ))
    (hroot : Integrable (fun z => Real.sqrt (Real.sqrt (finiteNoiseVariance v c R z))) P) :
    Integrable (fun z => Real.sqrt |finiteNoiseSum c η R z|) P ∧
      (∫ z, Real.sqrt |finiteNoiseSum c η R z| ∂P) ≤
        3 * (∫ z, Real.sqrt (Real.sqrt (finiteNoiseVariance v c R z)) ∂P) := by
  have h := lintegral_sqrt_finiteNoiseSum_le P ℱ c η R H v hc hη hηb hcenter hvar
  have hS := ((stronglyMeasurable_finiteNoiseSum ℱ c η R hc hη).mono (ℱ.le R)).measurable
  have hm := (continuous_abs.measurable.comp hS).sqrt.stronglyMeasurable.aestronglyMeasurable (μ := P)
  have hfini : HasFiniteIntegral (fun z => Real.sqrt |finiteNoiseSum c η R z|) P := by
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun z => Real.sqrt_nonneg _))]
    exact lt_of_le_of_lt h (ENNReal.mul_lt_top (by norm_num) hroot.lintegral_lt_top)
  have hi : Integrable (fun z => Real.sqrt |finiteNoiseSum c η R z|) P := ⟨hm, hfini⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun z => Real.sqrt_nonneg _)),
    ← ofReal_integral_eq_lintegral_ofReal hroot (Filter.Eventually.of_forall (fun z => Real.sqrt_nonneg _))] at h
  have h' : ENNReal.ofReal (∫ z, Real.sqrt |finiteNoiseSum c η R z| ∂P) ≤
      ENNReal.ofReal (3 * (∫ z, Real.sqrt (Real.sqrt (finiteNoiseVariance v c R z)) ∂P)) := by
    simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat] using h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h'

end
end LeanPractice.PathOverlap.Internal
