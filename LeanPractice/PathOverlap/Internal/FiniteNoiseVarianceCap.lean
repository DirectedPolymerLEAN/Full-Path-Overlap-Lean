module

public import LeanPractice.PathOverlap.Internal.FiniteNoiseIsometry
public import LeanPractice.PathOverlap.Internal.PredictableVarianceCap
import Mathlib.Tactic

/-! A predictable cap based on the next conditional variance. -/
open MeasureTheory
open scoped BigOperators NNReal
namespace LeanPractice.PathOverlap.Internal
public section
variable {Ω : Type*}

@[expose] noncomputable def finiteNoiseVariance (v : ℝ≥0) (c : ℕ → Ω → ℝ)
    (n : ℕ) (z : Ω) : ℝ := ∑ i ∈ Finset.range n, (v : ℝ) * c i z ^ 2

@[expose] noncomputable def varianceCappedCoefficient (v : ℝ≥0) (c : ℕ → Ω → ℝ)
    (a : ℝ) (i : ℕ) (z : Ω) : ℝ :=
  if finiteNoiseVariance v c (i + 1) z ≤ a then c i z else 0

theorem finiteNoiseVariance_nonneg (v : ℝ≥0) (c : ℕ → Ω → ℝ) (n : ℕ) (z : Ω) :
    0 ≤ finiteNoiseVariance v c n z :=
  Finset.sum_nonneg (fun i _ => mul_nonneg v.property (sq_nonneg (c i z)))

theorem finiteNoiseVariance_mono (v : ℝ≥0) (c : ℕ → Ω → ℝ) (z : Ω) :
    Monotone (fun n => finiteNoiseVariance v c n z) :=
  finiteVarianceSum_mono (fun i => (v : ℝ) * c i z ^ 2)
    (fun i => mul_nonneg v.property (sq_nonneg (c i z)))

theorem varianceCappedCoefficient_abs_le (v : ℝ≥0) (c : ℕ → Ω → ℝ)
    (a : ℝ) (i : ℕ) (z : Ω) : |varianceCappedCoefficient v c a i z| ≤ |c i z| := by
  unfold varianceCappedCoefficient
  split_ifs <;> simp only [le_refl, abs_zero, abs_nonneg]

theorem finiteNoiseVariance_capped (v : ℝ≥0) (c : ℕ → Ω → ℝ) (a : ℝ) (n : ℕ) (z : Ω) :
    finiteNoiseVariance v (varianceCappedCoefficient v c a) n z =
      cappedVarianceSum (fun i => (v : ℝ) * c i z ^ 2) a n := by
  apply Finset.sum_congr rfl
  intro i _
  change (v : ℝ) * (if finiteNoiseVariance v c (i + 1) z ≤ a then c i z else 0) ^ 2 =
    if finiteNoiseVariance v c (i + 1) z ≤ a then (v : ℝ) * c i z ^ 2 else 0
  split_ifs <;> ring

theorem finiteNoiseVariance_capped_le (v : ℝ≥0) (c : ℕ → Ω → ℝ) (a : ℝ)
    (ha : 0 ≤ a) (n : ℕ) (z : Ω) :
    finiteNoiseVariance v (varianceCappedCoefficient v c a) n z ≤ min (finiteNoiseVariance v c n z) a := by
  rw [finiteNoiseVariance_capped]
  exact cappedVarianceSum_le _ (fun i => mul_nonneg v.property (sq_nonneg (c i z))) a ha n

theorem finiteNoiseSum_capped_eq (v : ℝ≥0) (c η : ℕ → Ω → ℝ) (a : ℝ)
    (n : ℕ) (z : Ω) (hn : finiteNoiseVariance v c n z ≤ a) :
    finiteNoiseSum (varianceCappedCoefficient v c a) η n z = finiteNoiseSum c η n z := by
  apply Finset.sum_congr rfl
  intro i hi
  have h := (finiteNoiseVariance_mono v c z (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).trans hn
  simp only [varianceCappedCoefficient, h, ↓reduceIte]

variable [mΩ : MeasurableSpace Ω]

omit mΩ in
theorem stronglyMeasurable_finiteNoiseVariance (m : MeasurableSpace Ω) (v : ℝ≥0)
    (c : ℕ → Ω → ℝ) (n : ℕ) (hc : ∀ i < n, StronglyMeasurable[m] (c i)) :
    StronglyMeasurable[m] (finiteNoiseVariance v c n) := by
  let : MeasurableSpace Ω := m
  apply Finset.stronglyMeasurable_fun_sum
  intro i hi
  exact ((hc i (Finset.mem_range.mp hi)).pow 2).const_mul v

theorem stronglyMeasurable_varianceCappedCoefficient (ℱ : Filtration ℕ mΩ) (v : ℝ≥0)
    (c : ℕ → Ω → ℝ) (R : ℕ) (hc : ∀ i < R, StronglyMeasurable[ℱ i] (c i))
    (a : ℝ) (i : ℕ) (hi : i < R) :
    StronglyMeasurable[ℱ i] (varianceCappedCoefficient v c a i) := by
  have hm : StronglyMeasurable[ℱ i] (finiteNoiseVariance v c (i + 1)) := by
    apply stronglyMeasurable_finiteNoiseVariance
    intro j hj
    have hji : j ≤ i := Nat.le_of_lt_succ hj
    exact (hc j (hji.trans_lt hi)).mono (ℱ.mono hji)
  exact StronglyMeasurable.ite (measurableSet_le hm.measurable measurable_const)
    (hc i hi) stronglyMeasurable_const

theorem finiteNoiseSum_square_integral_eq_variance (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (c η : ℕ → Ω → ℝ) (R : ℕ) (C H v : ℝ≥0)
    (hc : ∀ i < R, StronglyMeasurable[ℱ i] (c i))
    (hη : ∀ i < R, StronglyMeasurable[ℱ (i + 1)] (η i))
    (hcb : ∀ i < R, ∀ z, |c i z| ≤ C) (hηb : ∀ i < R, ∀ z, |η i z| ≤ H)
    (hcenter : ∀ i < R, P[η i | ℱ i] =ᵐ[P] 0)
    (hvar : ∀ i < R, P[(fun z => η i z ^ 2) | ℱ i] =ᵐ[P] fun _ => (v : ℝ)) :
    (∫ z, finiteNoiseSum c η R z ^ 2 ∂P) = ∫ z, finiteNoiseVariance v c R z ∂P := by
  rw [finiteNoiseSum_square_integral P ℱ c η R C H v hc hη hcb hηb hcenter hvar]
  have heq : finiteNoiseVariance v c R = fun z => (v : ℝ) * ∑ i ∈ Finset.range R, c i z ^ 2 := by
    funext z
    exact (Finset.mul_sum _ _ _).symm
  rw [heq, integral_const_mul]

end
end LeanPractice.PathOverlap.Internal
