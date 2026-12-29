module

public import LeanPractice.PathOverlap.Internal.NoError.Laplace
import all LeanPractice.PathOverlap.Internal.WeightedSumLogDefect

/-!
# Logarithmic cost of restoring one time layer

With q the sum of the squared probabilities, the variance controls
the loss where the weighted sum is at least one half. Below one half
we use the Laplace estimate and the second moment of the negative
logarithm. Both terms are bounded by constants times q.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators

namespace LeanPractice.PathOverlap.Internal.NoError
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem weighted_variance_bound {n : ℕ} (π : Fin n → ℝ)
    (hπ : (∑ i, π i) = 1) (Y : Fin n → Ω → ℝ) (hi : iIndepFun Y P)
    (hY : ∀ i, Integrable (Y i) P) (hmean : ∀ i, (∫ z, Y i z ∂P) = 1)
    {B : ℝ} (hY2 : ∀ i, Integrable (fun z => Y i z ^ 2) P)
    (hB2 : ∀ i, (∫ z, Y i z ^ 2 ∂P) ≤ B) :
    let Z := fun z => ∑ i, π i * Y i z
    Integrable Z P ∧ (∫ z, Z z ∂P) = 1 ∧
    Integrable (fun z => (Z z - 1) ^ 2) P ∧
    (∫ z, (Z z - 1) ^ 2 ∂P) ≤ B * ∑ i, π i ^ 2 := by
  intro Z
  have hy (i : Fin n) : MemLp (Y i) 2 P :=
    (memLp_two_iff_integrable_sq (hY i).aestronglyMeasurable).2 (hY2 i)
  have hz : MemLp Z 2 P :=
    memLp_finsetSum Finset.univ (fun i _ => (hy i).const_mul (π i))
  have hz₁ : (∫ z, Z z ∂P) = 1 := by
    unfold Z
    rw [integral_weighted_sum π Y hY]
    simpa only [hmean, mul_one] using hπ
  have hind : iIndepFun (fun i z => π i * Y i z) P :=
    hi.comp (fun i x => π i * x) (fun _ => measurable_const.mul measurable_id)
  have hv : variance Z P ≤ B * ∑ i, π i ^ 2 := by
    calc
      variance Z P = ∑ i, variance (fun z => π i * Y i z) P := by
        have h := IndepFun.variance_sum (s := Finset.univ)
          (fun i _ => (hy i).const_mul (π i)) (fun _ _ _ _ hij => hind.indepFun hij)
        convert h using 1
        congr 1
        ext z
        simp only [Z, Finset.sum_apply]
      _ ≤ ∑ i, π i ^ 2 * B := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [variance_const_mul, variance_eq_sub (hy i)]
        exact mul_le_mul_of_nonneg_left
          ((sub_le_self _ (sq_nonneg _)).trans (hB2 i)) (sq_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, mul_comm]
  refine ⟨hz.integrable one_le_two, hz₁, ?_, ?_⟩
  · exact (hz.sub (memLp_const (μ := P) (1 : ℝ))).integrable_sq
  · rw [variance_eq_integral hz.aemeasurable, hz₁] at hv
    exact hv

private theorem weighted_log_control {n : ℕ} (π : Fin n → ℝ) (hπ₀ : ∀ i, 0 ≤ π i)
    (hπ : (∑ i, π i) = 1) (Y : Fin n → Ω → ℝ)
    (hp : ∀ i, ∀ᵐ z ∂P, 0 < Y i z) (hY : ∀ i, Integrable (Y i) P)
    {B : ℝ} (hL2 : ∀ i, Integrable (fun z => negLog (Y i z) ^ 2) P)
    (hBL : ∀ i, (∫ z, negLog (Y i z) ^ 2 ∂P) ≤ B) :
    let Z := fun z => ∑ i, π i * Y i z
    let L := fun z => ∑ i, π i * negLog (Y i z)
    Integrable (fun z => Real.log (Z z)) P ∧
    Integrable (fun z => L z ^ 2) P ∧ (∫ z, L z ^ 2 ∂P) ≤ B := by
  intro Z L
  have hz : Integrable Z P :=
    integrable_finsetSum Finset.univ (fun i _ => (hY i).const_mul (π i))
  have hl : MemLp L 2 P := by
    apply memLp_finsetSum Finset.univ
    intro i _
    have hm := measurable_negLog.comp_aemeasurable (hY i).aemeasurable
    exact ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 (hL2 i)).const_mul (π i)
  refine ⟨?_, hl.integrable_sq, ?_⟩
  · apply (hz.add (hl.integrable one_le_two)).mono'
      (Real.measurable_log.comp_aemeasurable hz.aemeasurable).aestronglyMeasurable
    filter_upwards [ae_all_iff.mpr hp] with z hz'
    have hpos : 0 < Z z := weighted_sum_pos hπ₀ hπ hz'
    have hu : -Real.log (Z z) ≤ L z := neg_log_weighted_sum_le hπ₀ hπ hz'
    have hn : 0 ≤ L z :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hπ₀ i) (negLog_nonneg _)
    change ‖Real.log (Z z)‖ ≤ Z z + L z
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos hpos]⟩
  · have hs (z : Ω) : L z ^ 2 ≤ ∑ i, π i * negLog (Y i z) ^ 2 := by
      simpa only [L, smul_eq_mul] using
        (convexOn_pow (𝕜 := ℝ) 2).map_sum_le
          (t := Finset.univ) (w := π) (p := fun i => negLog (Y i z))
          (fun i _ => hπ₀ i) hπ (fun i _ => negLog_nonneg _)
    have hint : Integrable (fun z => ∑ i, π i * negLog (Y i z) ^ 2) P :=
      integrable_finsetSum Finset.univ (fun i _ => (hL2 i).const_mul (π i))
    refine (integral_mono hl.integrable_sq hint hs).trans ?_
    rw [integral_weighted_sum π (fun i z => negLog (Y i z) ^ 2) hL2]
    calc
      (∑ i, π i * (∫ z, negLog (Y i z) ^ 2 ∂P)) ≤ ∑ i, π i * B :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hBL i) (hπ₀ i)
      _ = B := by rw [← Finset.sum_mul, hπ, one_mul]

private theorem loss_on_upper_half {z : ℝ} (hz : 1 / 2 ≤ z) :
    z - 1 - Real.log z ≤ 2 * (z - 1) ^ 2 := by
  have hp : 0 < z := by linarith
  calc
    z - 1 - Real.log z ≤ z - 1 - (1 - z⁻¹) :=
      sub_le_sub_left (Real.one_sub_inv_le_log_of_pos hp) _
    _ = (z - 1) ^ 2 / z := by field_simp
    _ ≤ _ := by
      apply (div_le_iff₀ hp).mpr
      linarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg (z - 1))]

private theorem loss_pointwise (z l t d : ℝ) (ht : 0 < t) (hd : 0 < d)
    (hl : -Real.log z ≤ l) :
    2 * (z - 1 - Real.log z) ≤
      4 * (z - 1) ^ 2 + Real.exp (t / 2) * Real.exp (-t * z) / d + d * l ^ 2 := by
  by_cases hz : 1 / 2 ≤ z
  · have h := loss_on_upper_half hz
    have hn : 0 ≤ Real.exp (t / 2) * Real.exp (-t * z) / d := by positivity
    linarith only [h, hn, mul_nonneg hd.le (sq_nonneg l)]
  · have ha : 1 ≤ Real.exp (t / 2) * Real.exp (-t * z) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith [mul_le_mul_of_nonneg_left (not_le.mp hz).le ht.le]
    have ha' := div_le_div_of_nonneg_right ha hd.le
    have hy := two_mul_le_div_sq_add_mul_sq 1 l d hd
    linarith only [hl, not_le.mp hz, sq_nonneg (z - 1), ha', hy]

private theorem integrate_loss (Z A L : Ω → ℝ) (d : ℝ) (hd : 0 < d)
    (hz : Integrable Z P) (hz₁ : (∫ z, Z z ∂P) = 1)
    (hlog : Integrable (fun z => Real.log (Z z)) P)
    (hvar : Integrable (fun z => (Z z - 1) ^ 2) P)
    (ha : Integrable A P) (hl : Integrable (fun z => L z ^ 2) P)
    (hpoint : ∀ᵐ z ∂P, 2 * (Z z - 1 - Real.log (Z z)) ≤
      4 * (Z z - 1) ^ 2 + A z / d + d * L z ^ 2)
    {B q : ℝ} (hvar' : (∫ z, (Z z - 1) ^ 2 ∂P) ≤ B * q)
    (ha' : (∫ z, A z ∂P) ≤ d ^ 2) (hl' : (∫ z, L z ^ 2 ∂P) ≤ B) :
    -(∫ z, Real.log (Z z) ∂P) ≤ 2 * (B * q) + d / 2 * (1 + B) := by
  have h : (∫ z, 2 * (Z z - 1 - Real.log (Z z)) ∂P) ≤
      ∫ z, 4 * (Z z - 1) ^ 2 + A z / d + d * L z ^ 2 ∂P :=
    integral_mono_ae
      (((hz.sub (integrable_const _)).sub hlog).const_mul _)
      (((hvar.const_mul _).add (ha.div_const _)).add (hl.const_mul _)) hpoint
  have hdiv : (∫ z, A z ∂P) / d ≤ d :=
    (div_le_iff₀ hd).mpr (by simpa only [pow_two] using ha')
  have hdiff : Integrable (fun z => Z z - 1) P := hz.sub (integrable_const _)
  have hmajor : Integrable (fun z => 4 * (Z z - 1) ^ 2 + A z / d) P :=
    (hvar.const_mul _).add (ha.div_const _)
  rw [integral_const_mul, integral_sub hdiff hlog,
    integral_sub hz (integrable_const 1), hz₁,
    integral_add hmajor (hl.const_mul d),
    integral_add (hvar.const_mul 4) (ha.div_const d),
    integral_const_mul, integral_div, integral_const_mul] at h
  have h1 : (∫ _z, (1 : ℝ) ∂P) = 1 := by simp
  rw [h1] at h
  linarith only [h, hdiv, hvar', mul_le_mul_of_nonneg_left hl' hd.le]

/-- The expected loss is proportional to the sum of the squared weights, uniformly
in the number of terms. The individual variables may have different laws. -/
public theorem weighted_log_loss_le {n : ℕ} (π : Fin n → ℝ)
    (hπ₀ : ∀ i, 0 ≤ π i) (hπ : (∑ i, π i) = 1)
    (Y : Fin n → Ω → ℝ) (hi : iIndepFun Y P)
    (hp : ∀ i, ∀ᵐ z ∂P, 0 < Y i z) (hY : ∀ i, Integrable (Y i) P)
    (hmean : ∀ i, (∫ z, Y i z ∂P) = 1) (B : ℝ) (hB : 1 ≤ B)
    (hY2 : ∀ i, Integrable (fun z => Y i z ^ 2) P)
    (hB2 : ∀ i, (∫ z, Y i z ^ 2 ∂P) ≤ B)
    (hL2 : ∀ i, Integrable (fun z => (max 0 (-Real.log (Y i z))) ^ 2) P)
    (hBL : ∀ i, (∫ z, (max 0 (-Real.log (Y i z))) ^ 2 ∂P) ≤ B) :
    -(∫ z, Real.log (∑ i, π i * Y i z) ∂P) ≤
      (2 * B + 16 * B * (1 + B)) * ∑ i, π i ^ 2 := by
  let q := ∑ i, π i ^ 2
  let d := 32 * B * q
  let t := 1 / (4 * B * q)
  let Z := fun z => ∑ i, π i * Y i z
  let A := fun z => Real.exp (t / 2) * Real.exp (-t * Z z)
  let L := fun z => ∑ i, π i * negLog (Y i z)
  have hq : 0 < q := by
    obtain ⟨j, hj⟩ : ∃ i, 0 < π i := by
      by_contra! h
      have hsum : (∑ i, π i) ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
      linarith
    exact Finset.sum_pos' (fun i _ => sq_nonneg (π i))
      ⟨j, Finset.mem_univ _, pow_pos hj 2⟩
  have hb : 0 < B := zero_lt_one.trans_le hB
  have hd : 0 < d := by unfold d; positivity
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨hz, hz₁, hvar, hvar'⟩ := weighted_variance_bound π hπ Y hi hY hmean hY2 hB2
  obtain ⟨hlog, hl, hl'⟩ := weighted_log_control π hπ₀ hπ Y hp hY hL2 hBL
  obtain ⟨ha, ha'⟩ := weighted_laplace_bound π hπ₀ hπ Y hi hp hY hmean hb hY2 hB2 hq
  have hpoint : ∀ᵐ z ∂P, 2 * (Z z - 1 - Real.log (Z z)) ≤
      4 * (Z z - 1) ^ 2 + A z / d + d * L z ^ 2 := by
    filter_upwards [ae_all_iff.mpr hp] with z hz'
    exact loss_pointwise (Z z) (L z) t d ht hd (neg_log_weighted_sum_le hπ₀ hπ hz')
  refine (integrate_loss Z A L d hd hz hz₁ hlog hvar ha hl hpoint hvar' ha' hl').trans ?_
  unfold d q
  exact le_of_eq (by ring)

end LeanPractice.PathOverlap.Internal.NoError
