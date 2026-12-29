module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Tactic.Linarith

/-! Integrability, positivity and normalization for countable weighted sums. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

universe u v

namespace LeanPractice.PathOverlap.Internal

public section

theorem summable_ae_and_integrable_tsum {ι : Type v} [Countable ι]
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {f : ι → Ω → ℝ}
    (hf : ∀ i, Integrable (f i) P)
    (hs : Summable (fun i => ∫ z, ‖f i z‖ ∂P)) :
    (∀ᵐ z ∂P, Summable (fun i => f i z)) ∧ Integrable (fun z => ∑' i, f i z) P := by
  have hnorm (i : ι) : (∫⁻ z, ‖f i z‖ₑ ∂P) = ENNReal.ofReal (∫ z, ‖f i z‖ ∂P) :=
    (ofReal_integral_norm_eq_lintegral_enorm (hf i)).symm
  have hlin : (∫⁻ z, ∑' i, ‖f i z‖ₑ ∂P) ≠ ∞ := by
    rw [lintegral_tsum (fun i => (hf i).aestronglyMeasurable.enorm)]
    simp_rw [hnorm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (fun z => norm_nonneg _)) hs]
    exact ENNReal.ofReal_ne_top
  constructor
  · filter_upwards [ae_lt_top' (AEMeasurable.tsum fun i =>
      (hf i).aestronglyMeasurable.enorm) hlin] with z hz
    exact (tsum_enorm_ne_top_iff_summable_norm.1 hz.ne).of_norm
  · refine ⟨AEStronglyMeasurable.tsum (fun i => (hf i).aestronglyMeasurable), ?_⟩
    apply hasFiniteIntegral_iff_enorm.2
    exact lt_of_le_of_lt (lintegral_mono fun z => enorm_tsum_le_tsum_enorm)
      (lt_top_iff_ne_top.2 hlin)

theorem exists_pos_of_hasSum_one {ι : Type v} {π : ι → ℝ}
    (hπ : ∀ i, 0 ≤ π i) (hs : HasSum π (1 : ℝ)) : ∃ i, 0 < π i := by
  by_contra h
  have hz (i : ι) : π i = 0 := le_antisymm (not_lt.mp (fun hi => h ⟨i, hi⟩)) (hπ i)
  have hzero : (∑' i, π i) = 0 := by simp only [hz, tsum_zero]
  have hone := hs.tsum_eq
  exact one_ne_zero (hone.symm.trans hzero)

theorem squared_probability_sum {ι : Type v} {q : ι → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hs : HasSum q (1 : ℝ)) :
    Summable (fun i => (q i) ^ 2) ∧ (∑' i, (q i) ^ 2) ≤ 1 := by
  have hle (i : ι) : q i ≤ 1 := by
    rw [← hs.tsum_eq]
    exact hs.summable.le_tsum i (fun j _ => hq j)
  have hsq (i : ι) : (q i) ^ 2 ≤ q i := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left (hle i) (hq i)
  have hsum (F : Finset ι) : ∑ i ∈ F, (q i) ^ 2 ≤ 1 := by
    calc
      ∑ i ∈ F, (q i) ^ 2 ≤ ∑ i ∈ F, q i := Finset.sum_le_sum (fun i _ => hsq i)
      _ ≤ ∑' i, q i := hs.summable.sum_le_tsum F (fun i _ => hq i)
      _ = 1 := hs.tsum_eq
  have hsquare := summable_of_sum_le (fun i => sq_nonneg (q i)) hsum
  exact ⟨hsquare, hsquare.tsum_le_of_sum_le hsum⟩

theorem countable_weighted_sum_properties {ι : Type v} [Countable ι]
    (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i) (hs : HasSum π (1 : ℝ))
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ι → Ω → ℝ) (hYint : ∀ i, Integrable (Y i) P)
    (hYone : ∀ i, (∫ z, Y i z ∂P) = 1)
    (hYpos : ∀ᵐ z ∂P, ∀ i, 0 < Y i z) :
    let Z : Ω → ℝ := fun z => ∑' i, π i * Y i z
    let q : ι → Ω → ℝ := fun i z => π i * Y i z / Z z
    (∀ᵐ z ∂P,
      HasSum (fun i => π i * Y i z) (Z z) ∧ 0 < Z z ∧
      (∀ i, 0 ≤ q i z) ∧ HasSum (fun i => q i z) (1 : ℝ) ∧
      Summable (fun i => (q i z) ^ 2) ∧ (∑' i, (q i z) ^ 2) ≤ 1) ∧
    Integrable Z P ∧ (∫ z, Z z ∂P) = 1 ∧
    Integrable (fun z => ∑' i, (q i z) ^ 2) P := by
  classical
  let f : ι → Ω → ℝ := fun i z => π i * Y i z
  let Z : Ω → ℝ := fun z => ∑' i, f i z
  let q : ι → Ω → ℝ := fun i z => f i z / Z z
  have hfint (i : ι) : Integrable (f i) P := (hYint i).const_mul (π i)
  have hfnonneg (i : ι) : ∀ᵐ z ∂P, 0 ≤ f i z :=
    hYpos.mono (fun z hz => mul_nonneg (hπ i) (hz i).le)
  have hfintegral (i : ι) : (∫ z, f i z ∂P) = π i := by
    change (∫ z, π i * Y i z ∂P) = π i
    rw [integral_const_mul, hYone, mul_one]
  have hfnorm (i : ι) : (∫ z, ‖f i z‖ ∂P) = π i := by
    calc
      (∫ z, ‖f i z‖ ∂P) = ∫ z, f i z ∂P := integral_congr_ae
        ((hfnonneg i).mono fun z hz => Real.norm_of_nonneg hz)
      _ = π i := hfintegral i
  have hnormsum : Summable (fun i => ∫ z, ‖f i z‖ ∂P) := by
    simpa only [hfnorm] using hs.summable
  obtain ⟨hfAE, hZint⟩ := summable_ae_and_integrable_tsum hfint hnormsum
  have hZone : (∫ z, Z z ∂P) = 1 := by
    have hi := hasSum_integral_of_summable_integral_norm hfint hnormsum
    have hi' : HasSum π (∫ z, Z z ∂P) := by simpa only [hfintegral] using hi
    exact hi'.unique hs
  obtain ⟨i₀, hi₀⟩ := exists_pos_of_hasSum_one hπ hs
  have hAE : ∀ᵐ z ∂P,
      HasSum (fun i => f i z) (Z z) ∧ 0 < Z z ∧
      (∀ i, 0 ≤ q i z) ∧ HasSum (fun i => q i z) (1 : ℝ) ∧
      Summable (fun i => (q i z) ^ 2) ∧ (∑' i, (q i z) ^ 2) ≤ 1 := by
    filter_upwards [hfAE, hYpos] with z hsum hpos
    have hn (i : ι) : 0 ≤ f i z := mul_nonneg (hπ i) (hpos i).le
    have hZpos : 0 < Z z := (mul_pos hi₀ (hpos i₀)).trans_le
      (hsum.le_tsum i₀ (fun j _ => hn j))
    have hqn (i : ι) : 0 ≤ q i z := div_nonneg (hn i) hZpos.le
    have hqsum : HasSum (fun i => q i z) (1 : ℝ) := by
      have h : HasSum (fun i => q i z) (Z z / Z z) := hsum.hasSum.div_const (Z z)
      simpa only [div_self hZpos.ne'] using h
    obtain ⟨hsq, hsqle⟩ := squared_probability_sum hqn hqsum
    exact ⟨hsum.hasSum, hZpos, hqn, hqsum, hsq, hsqle⟩
  have hqmeas (i : ι) : AEMeasurable (q i) P :=
    (hfint i).aemeasurable.div hZint.aemeasurable
  have hQint : Integrable (fun z => ∑' i, (q i z) ^ 2) P := by
    apply (integrable_const (1 : ℝ)).mono'
      (AEMeasurable.tsum (fun i => (hqmeas i).pow_const 2)).aestronglyMeasurable
    filter_upwards [hAE] with z hz
    rw [Real.norm_of_nonneg (tsum_nonneg fun i => sq_nonneg (q i z))]
    exact hz.2.2.2.2.2
  exact ⟨hAE, hZint, hZone, hQint⟩

theorem normalized_exp_integrable (ν : Measure ℝ) (β : ℝ)
    (hβ : β ∈ integrableExpSet id ν) :
    Integrable (fun x : ℝ => Real.exp (β * x - cgf id ν β)) ν := by
  have hInt : Integrable (fun x : ℝ => Real.exp (β * id x)) ν :=
    integrable_of_mem_integrableExpSet hβ
  simpa only [Real.exp_sub, id_eq] using hInt.div_const (Real.exp (cgf id ν β))

theorem integral_normalized_exp (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hβ : β ∈ integrableExpSet id ν) :
    (∫ x : ℝ, Real.exp (β * x - cgf id ν β) ∂ν) = 1 := by
  have hInt : Integrable (fun x : ℝ => Real.exp (β * id x)) ν :=
    integrable_of_mem_integrableExpSet hβ
  have hmgf : 0 < mgf id ν β := mgf_pos hInt
  simp only [Real.exp_sub, exp_cgf hInt]
  rw [integral_div]
  exact div_self hmgf.ne'

end
end LeanPractice.PathOverlap.Internal
