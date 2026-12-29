module

public import LeanPractice.PathOverlap.Internal.LowTemperature.ShiftedFiniteQuadraticMoments
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Conditional finite matrix bounds for a deterministic selected constant shift. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

variable {ι : Type*} [Fintype ι]

theorem selected_quadratic_shift_row_sum (H : ι → ι → ℝ) (T : Finset ι) (a : ℝ) (i : ι) :
    (∑ j, H i j * (if j ∈ T then a else 0)) = a * ∑ j ∈ T, H i j := by
  simp only [mul_ite, mul_zero, Finset.sum_ite_mem_eq]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem selected_quadratic_shift_constant (H : ι → ι → ℝ) (T : Finset ι) (a : ℝ) :
    (∑ i, ∑ j, H i j * (if i ∈ T then a else 0) * (if j ∈ T then a else 0)) =
      a ^ 2 * ∑ i ∈ T, ∑ j ∈ T, H i j := by
  have hrow (i : ι) : (∑ j, H i j * (if i ∈ T then a else 0) *
      (if j ∈ T then a else 0)) = if i ∈ T then a ^ 2 * ∑ j ∈ T, H i j else 0 := by
    by_cases hi : i ∈ T
    · simp only [ite_eq_left hi, mul_ite, mul_zero, Finset.sum_ite_mem_eq]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · simp only [ite_eq_right hi, mul_zero, zero_mul, Finset.sum_const_zero]
  simp_rw [hrow]
  rw [Finset.sum_ite_mem_eq]
  simp only [Finset.mul_sum]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ}

theorem nonnegative_selected_quadratic_moments (hInd : iIndepFun X μ)
    (hLp : ∀ i, MemLp (X i) 2 μ) (hMean : ∀ i, ∫ z, X i z ∂μ = 0)
    (hV : ∀ i, (∫ z, (X i z) ^ 2 ∂μ) ≤ 2)
    (H : ι → ι → ℝ) (hH : ∀ i j, 0 ≤ H i j) (hH0 : ∀ i, H i i = 0)
    (hSym : ∀ i j, H i j = H j i) (T : Finset ι) (t a : ℝ)
    (ht : 0 ≤ t) (haLo : t / 2 ≤ a) (haHi : a ≤ 2 * t) :
    let m (i : ι) := if i ∈ T then a else 0
    let U := finiteQuadraticForm H (fun i z => X i z + m i)
    let S := ∑ i ∈ T, ∑ j ∈ T, H i j
    MemLp U 2 μ ∧ Integrable U μ ∧
      (∫ z, U z ∂μ) = a ^ 2 * S ∧
      t ^ 2 / 4 * S ≤ (∫ z, U z ∂μ) ∧
      Integrable (fun z => (U z - a ^ 2 * S) ^ 2) μ ∧
      (∫ z, (U z - a ^ 2 * S) ^ 2 ∂μ) ≤
        8 * ∑ i, ∑ j, (H i j) ^ 2 +
        32 * t ^ 2 * ∑ i, (∑ j ∈ T, H i j) ^ 2 := by
  let m (i : ι) := if i ∈ T then a else 0
  let U := finiteQuadraticForm H (fun i z => X i z + m i)
  let S := ∑ i ∈ T, ∑ j ∈ T, H i j
  let v (i : ι) := ∫ z, (X i z) ^ 2 ∂μ
  have hv0 (i : ι) : 0 ≤ v i := integral_nonneg (fun z => sq_nonneg (X i z))
  have hv2 (i : ι) : v i ≤ 2 := hV i
  have hC : (∑ i, ∑ j, H i j * m i * m j) = a ^ 2 * S :=
    selected_quadratic_shift_constant H T a
  have hUlp : MemLp U 2 μ := finiteQuadraticForm_shift_memLp_two hInd hLp H hH0 m
  have hUint : Integrable U μ := hUlp.integrable one_le_two
  have hUmean : (∫ z, U z ∂μ) = a ^ 2 * S :=
    (finiteQuadraticForm_shift_integral hInd hLp hMean H hH0 hSym m).trans hC
  have hUsq : Integrable (fun z => (U z - a ^ 2 * S) ^ 2) μ := by
    have h := finiteQuadraticForm_shift_centered_sq_integrable hInd hLp H hH0 m
    rw [hC] at h
    exact h
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hH i j
  have ha0 : 0 ≤ a := (div_nonneg ht (by norm_num : (0 : ℝ) ≤ 2)).trans haLo
  have haSqLo : t ^ 2 / 4 ≤ a ^ 2 := by
    have h := mul_self_le_mul_self (div_nonneg ht (by norm_num : (0 : ℝ) ≤ 2)) haLo
    nlinarith only [h]
  have haSqHi : a ^ 2 ≤ 4 * t ^ 2 := by
    have h := mul_self_le_mul_self ha0 haHi
    nlinarith only [h]
  have hquad : 2 * (∑ i, ∑ j, (H i j) ^ 2 * v i * v j) ≤
      8 * ∑ i, ∑ j, (H i j) ^ 2 := by
    have hsum : (∑ i, ∑ j, (H i j) ^ 2 * v i * v j) ≤
        ∑ i, ∑ j, 4 * (H i j) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have hvij : v i * v j ≤ 4 := by
        have h := mul_le_mul (hv2 i) (hv2 j) (hv0 j) (by norm_num : (0 : ℝ) ≤ 2)
        norm_num at h
        exact h
      calc
        (H i j) ^ 2 * v i * v j = (H i j) ^ 2 * (v i * v j) := by ring
        _ ≤ (H i j) ^ 2 * 4 := mul_le_mul_of_nonneg_left hvij (sq_nonneg _)
        _ = 4 * (H i j) ^ 2 := by ring
    have h := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)
    simp only [← Finset.mul_sum] at h
    nlinarith only [h]
  have hlin : 4 * (∑ i, (∑ j, H i j * m j) ^ 2 * v i) ≤
      32 * t ^ 2 * ∑ i, (∑ j ∈ T, H i j) ^ 2 := by
    have hsum : (∑ i, (∑ j, H i j * m j) ^ 2 * v i) ≤
        ∑ i, 8 * t ^ 2 * (∑ j ∈ T, H i j) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hr : (∑ j, H i j * m j) = a * ∑ j ∈ T, H i j :=
        selected_quadratic_shift_row_sum H T a i
      rw [hr, mul_pow]
      have hav : a ^ 2 * v i ≤ 8 * t ^ 2 := by
        have h := mul_le_mul haSqHi (hv2 i) (hv0 i) (by positivity : 0 ≤ 4 * t ^ 2)
        nlinarith only [h]
      calc
        a ^ 2 * (∑ j ∈ T, H i j) ^ 2 * v i =
            (a ^ 2 * v i) * (∑ j ∈ T, H i j) ^ 2 := by ring
        _ ≤ (8 * t ^ 2) * (∑ j ∈ T, H i j) ^ 2 :=
          mul_le_mul_of_nonneg_right hav (sq_nonneg _)
    have h := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 4)
    simp only [← Finset.mul_sum] at h
    nlinarith only [h]
  refine ⟨hUlp, hUint, hUmean, ?_, hUsq, ?_⟩
  · rw [hUmean]
    exact mul_le_mul_of_nonneg_right haSqLo hS
  · have h := finiteQuadraticForm_shift_centered_second_moment hInd hLp hMean H hH0 hSym m
    rw [hC] at h
    change (∫ z, (U z - a ^ 2 * S) ^ 2 ∂μ) =
      2 * (∑ i, ∑ j, (H i j) ^ 2 * v i * v j) +
      4 * (∑ i, (∑ j, H i j * m j) ^ 2 * v i) at h
    rw [h]
    exact add_le_add hquad hlin

end
end LeanPractice.PathOverlap.Internal.LowTemperature
