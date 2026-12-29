module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic

/-! Finite bounded predictable noise sums and their square isometry. -/
open MeasureTheory
open scoped BigOperators NNReal
namespace LeanPractice.PathOverlap.Internal
public section
variable {Ω : Type*}

@[expose] noncomputable def finiteNoiseSum (c η : ℕ → Ω → ℝ) (n : ℕ) (z : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, c i z * η i z

theorem finiteNoiseSum_zero (c η : ℕ → Ω → ℝ) : finiteNoiseSum c η 0 = 0 := by
  funext z
  exact Finset.sum_range_zero _

theorem finiteNoiseSum_succ (c η : ℕ → Ω → ℝ) (n : ℕ) (z : Ω) :
    finiteNoiseSum c η (n + 1) z = finiteNoiseSum c η n z + c n z * η n z :=
  Finset.sum_range_succ _ n

theorem finiteNoiseSum_abs_le (c η : ℕ → Ω → ℝ) (n : ℕ) (C H : ℝ)
    (hC : 0 ≤ C)
    (hc : ∀ i < n, ∀ z, |c i z| ≤ C) (hη : ∀ i < n, ∀ z, |η i z| ≤ H) (z : Ω) :
    |finiteNoiseSum c η n z| ≤ n * (C * H) := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, |c i z * η i z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, C * H := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul (hc i (Finset.mem_range.mp hi) z) (hη i (Finset.mem_range.mp hi) z)
        (abs_nonneg _) hC
    _ = n * (C * H) := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

variable [mΩ : MeasurableSpace Ω]

theorem stronglyMeasurable_finiteNoiseSum (ℱ : Filtration ℕ mΩ) (c η : ℕ → Ω → ℝ)
    (n : ℕ) (hc : ∀ i < n, StronglyMeasurable[ℱ i] (c i))
    (hη : ∀ i < n, StronglyMeasurable[ℱ (i + 1)] (η i)) :
    StronglyMeasurable[ℱ n] (finiteNoiseSum c η n) := by
  let : MeasurableSpace Ω := ℱ n
  change StronglyMeasurable (fun z => ∑ i ∈ Finset.range n, c i z * η i z)
  apply Finset.stronglyMeasurable_fun_sum
  intro i hi
  have hin := Finset.mem_range.mp hi
  exact ((hc i hin).mono (ℱ.mono hin.le)).mul
    ((hη i hin).mono (ℱ.mono (Nat.succ_le_of_lt hin)))

theorem integrable_real_pow_of_bound (P : Measure Ω) [IsFiniteMeasure P]
    (f : Ω → ℝ) (hf : StronglyMeasurable f) (C : ℝ)
    (hb : ∀ z, |f z| ≤ C) (k : ℕ) : Integrable (fun z => f z ^ k) P := by
  apply Integrable.of_bound (hf.pow k).aestronglyMeasurable (C ^ k)
  exact Filter.Eventually.of_forall fun z => by
    change ‖f z ^ k‖ ≤ C ^ k
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb z) k

theorem integrable_finiteNoiseSum (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (c η : ℕ → Ω → ℝ) (n : ℕ) (C H : ℝ≥0)
    (hc : ∀ i < n, StronglyMeasurable[ℱ i] (c i))
    (hη : ∀ i < n, StronglyMeasurable[ℱ (i + 1)] (η i))
    (hcb : ∀ i < n, ∀ z, |c i z| ≤ C) (hηb : ∀ i < n, ∀ z, |η i z| ≤ H) :
    Integrable (finiteNoiseSum c η n) P := by
  have hm := (stronglyMeasurable_finiteNoiseSum ℱ c η n hc hη).mono (ℱ.le n)
  apply Integrable.of_bound hm.aestronglyMeasurable (n * ((C : ℝ) * H))
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs]
    exact finiteNoiseSum_abs_le c η n C H C.property hcb hηb z

theorem integral_past_mul_noise_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (n : ℕ) (a η : Ω → ℝ)
    (ha : StronglyMeasurable[ℱ n] a) (hη : Integrable η P)
    (hprod : Integrable (fun z => a z * η z) P)
    (hcenter : P[η | ℱ n] =ᵐ[P] 0) :
    (∫ z, a z * η z ∂P) = 0 := by
  have h := condExp_mul_of_stronglyMeasurable_left ha hprod hη
  simp only [Pi.mul_def] at h
  have hz : P[(fun z => a z * η z) | ℱ n] =ᵐ[P] 0 := by
    filter_upwards [h, hcenter] with z hcz hηz
    simpa only [hηz, mul_zero, Pi.zero_apply] using hcz
  calc
    _ = ∫ z, P[(fun z => a z * η z) | ℱ n] z ∂P := (integral_condExp (ℱ.le n)).symm
    _ = 0 := by simpa only [Pi.zero_apply, integral_zero] using integral_congr_ae hz

/-- The integrability of a ensures that both displayed integrals are finite
expectations, including when the constant conditional second moment is zero. -/
theorem integral_past_mul_noise_square (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (n : ℕ) (a η : Ω → ℝ) (v : ℝ)
    (ha : StronglyMeasurable[ℱ n] a) (_haInt : Integrable a P)
    (hη : Integrable (fun z => η z ^ 2) P)
    (hprod : Integrable (fun z => a z * η z ^ 2) P)
    (hvar : P[(fun z => η z ^ 2) | ℱ n] =ᵐ[P] fun _ => v) :
    (∫ z, a z * η z ^ 2 ∂P) = v * ∫ z, a z ∂P := by
  have h := condExp_mul_of_stronglyMeasurable_left ha hprod hη
  simp only [Pi.mul_def] at h
  have hz : P[(fun z => a z * η z ^ 2) | ℱ n] =ᵐ[P] fun z => a z * v := by
    filter_upwards [h, hvar] with z hcz hηz
    simpa only [hηz] using hcz
  calc
    _ = ∫ z, P[(fun z => a z * η z ^ 2) | ℱ n] z ∂P := (integral_condExp (ℱ.le n)).symm
    _ = ∫ z, a z * v ∂P := integral_congr_ae hz
    _ = v * ∫ z, a z ∂P := by rw [integral_mul_const, mul_comm]


theorem finiteNoiseSum_square_integral (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (c η : ℕ → Ω → ℝ) (R : ℕ) (C H : ℝ≥0) (v : ℝ)
    (hc : ∀ i < R, StronglyMeasurable[ℱ i] (c i))
    (hη : ∀ i < R, StronglyMeasurable[ℱ (i + 1)] (η i))
    (hcb : ∀ i < R, ∀ z, |c i z| ≤ C) (hηb : ∀ i < R, ∀ z, |η i z| ≤ H)
    (hcenter : ∀ i < R, P[η i | ℱ i] =ᵐ[P] 0)
    (hvar : ∀ i < R, P[(fun z => η i z ^ 2) | ℱ i] =ᵐ[P] fun _ => v) :
    (∫ z, finiteNoiseSum c η R z ^ 2 ∂P) =
      v * ∫ z, ∑ i ∈ Finset.range R, c i z ^ 2 ∂P := by
  have hcm (i : ℕ) (hi : i < R) : StronglyMeasurable (c i) := (hc i hi).mono (ℱ.le i)
  have hηm (i : ℕ) (hi : i < R) : StronglyMeasurable (η i) := (hη i hi).mono (ℱ.le (i + 1))
  have hci (i : ℕ) (hi : i < R) :=
    integrable_real_pow_of_bound P (c i) (hcm i hi) C (hcb i hi) 2
  have hηi (i : ℕ) (hi : i < R) : Integrable (η i) P := by
    apply Integrable.of_bound (hηm i hi).aestronglyMeasurable (H : ℝ)
    exact Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hηb i hi z
  have hη2i (i : ℕ) (hi : i < R) :=
    integrable_real_pow_of_bound P (η i) (hηm i hi) H (hηb i hi) 2
  have hd2i (i : ℕ) (hi : i < R) : Integrable (fun z => c i z ^ 2 * η i z ^ 2) P := by
    apply (hη2i i hi).bdd_mul ((hcm i hi).pow 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      change ‖c i z ^ 2‖ ≤ (C : ℝ) ^ 2
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcb i hi z) 2
  have hd2 (i : ℕ) (hi : i < R) :
      (∫ z, c i z ^ 2 * η i z ^ 2 ∂P) = v * ∫ z, c i z ^ 2 ∂P :=
    integral_past_mul_noise_square P ℱ i (fun z => c i z ^ 2) (η i) v
      ((hc i hi).pow 2) (hci i hi) (hη2i i hi) (hd2i i hi) (hvar i hi)
  have hSm (n : ℕ) (hn : n ≤ R) : StronglyMeasurable[ℱ n] (finiteNoiseSum c η n) :=
    stronglyMeasurable_finiteNoiseSum ℱ c η n (fun i hi => hc i (hi.trans_le hn))
      (fun i hi => hη i (hi.trans_le hn))
  have hSb (n : ℕ) (hn : n ≤ R) (z : Ω) :
      |finiteNoiseSum c η n z| ≤ n * ((C : ℝ) * H) :=
    finiteNoiseSum_abs_le c η n C H C.property
      (fun i hi => hcb i (hi.trans_le hn)) (fun i hi => hηb i (hi.trans_le hn)) z
  have hS2i (n : ℕ) (hn : n ≤ R) :=
    integrable_real_pow_of_bound P (finiteNoiseSum c η n) ((hSm n hn).mono (ℱ.le n))
      (n * ((C : ℝ) * H)) (hSb n hn) 2
  have hcrossi (i : ℕ) (hi : i < R) :
      Integrable (fun z => (finiteNoiseSum c η i z * c i z) * η i z) P := by
    apply (hηi i hi).bdd_mul
      (((hSm i hi.le).mul (hc i hi)).mono (ℱ.le i)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      change ‖finiteNoiseSum c η i z * c i z‖ ≤ (i * ((C : ℝ) * H)) * C
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hSb i hi.le z) (hcb i hi z) (abs_nonneg _) (by positivity)
  have hcross (i : ℕ) (hi : i < R) :
      (∫ z, (finiteNoiseSum c η i z * c i z) * η i z ∂P) = 0 :=
    integral_past_mul_noise_zero P ℱ i (fun z => finiteNoiseSum c η i z * c i z) (η i)
      ((hSm i hi.le).mul (hc i hi)) (hηi i hi) (hcrossi i hi) (hcenter i hi)
  have hstep (i : ℕ) (hi : i < R) :
      (∫ z, finiteNoiseSum c η (i + 1) z ^ 2 ∂P) =
        (∫ z, finiteNoiseSum c η i z ^ 2 ∂P) + v * ∫ z, c i z ^ 2 ∂P := by
    have heq : (fun z => finiteNoiseSum c η (i + 1) z ^ 2) =
        fun z => (finiteNoiseSum c η i z ^ 2 +
          2 * ((finiteNoiseSum c η i z * c i z) * η i z)) + c i z ^ 2 * η i z ^ 2 := by
      funext z
      rw [finiteNoiseSum_succ]
      ring
    have hA := integral_add (hS2i i hi.le) ((hcrossi i hi).const_mul 2)
    have hB := integral_add ((hS2i i hi.le).add ((hcrossi i hi).const_mul 2)) (hd2i i hi)
    simp only [Pi.add_apply] at hA hB
    rw [heq, hB, hA, integral_const_mul,
      hcross i hi, hd2 i hi, mul_zero, add_zero]
  have hprefix (n : ℕ) (hn : n ≤ R) :
      (∫ z, finiteNoiseSum c η n z ^ 2 ∂P) =
        v * ∑ i ∈ Finset.range n, ∫ z, c i z ^ 2 ∂P := by
    induction n with
    | zero => simp only [finiteNoiseSum_zero, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0),
        integral_zero, Finset.range_zero, Finset.sum_empty, mul_zero]
    | succ n ih =>
      rw [hstep n (Nat.lt_of_succ_le hn), ih (Nat.le_of_succ_le hn), Finset.sum_range_succ]
      ring
  rw [hprefix R le_rfl, integral_finsetSum _ (fun i hi => hci i (Finset.mem_range.mp hi))]

end
end LeanPractice.PathOverlap.Internal
