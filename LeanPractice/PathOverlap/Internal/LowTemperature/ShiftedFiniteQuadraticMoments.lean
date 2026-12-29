module

public import LeanPractice.PathOverlap.Internal.LowTemperature.CenteredLinearQuadraticMoments
import Mathlib.Tactic.Ring

/-! Deterministic shifts of finite quadratic forms, with exact centered second moments. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Ω → ℝ}

omit [MeasurableSpace Ω] in
theorem finiteQuadraticForm_shift_eq (A : ι → ι → ℝ)
    (hAsymm : ∀ i j, A i j = A j i) (m : ι → ℝ) (X : ι → Ω → ℝ) (z : Ω) :
    finiteQuadraticForm A (fun i w => X i w + m i) z =
      finiteQuadraticForm A X z + 2 * ∑ i, (∑ j, A i j * m j) * X i z +
      ∑ i, ∑ j, A i j * m i * m j := by
  have hexp (i j : ι) : A i j * (X i z + m i) * (X j z + m j) =
      A i j * X i z * X j z + A i j * m j * X i z +
      A i j * m i * X j z + A i j * m i * m j := by ring
  have hcross : (∑ i, ∑ j, A i j * m i * X j z) =
      ∑ i, ∑ j, A i j * m j * X i z := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hAsymm j i]
  have hrow : (∑ i, ∑ j, A i j * m j * X i z) =
      ∑ i, (∑ j, A i j * m j) * X i z := by
    simp only [Finset.sum_mul]
  simp only [finiteQuadraticForm_eq_double_sum, hexp, Finset.sum_add_distrib]
  rw [hcross, hrow]
  ring

theorem finiteQuadraticForm_shift_memLp_two [IsProbabilityMeasure μ]
    (hInd : iIndepFun X μ) (hLp : ∀ i, MemLp (X i) 2 μ)
    (A : ι → ι → ℝ) (hA0 : ∀ i, A i i = 0) (m : ι → ℝ) :
    MemLp (finiteQuadraticForm A (fun i z => X i z + m i)) 2 μ := by
  have hi : iIndepFun (fun i z => X i z + m i) μ :=
    hInd.comp (fun i r => r + m i) (fun i => measurable_id.add_const (m i))
  exact finiteQuadraticForm_memLp_two hi (fun i => (hLp i).add (memLp_const (m i))) A hA0

theorem finiteQuadraticForm_shift_integrable [IsProbabilityMeasure μ]
    (hInd : iIndepFun X μ) (hLp : ∀ i, MemLp (X i) 2 μ)
    (A : ι → ι → ℝ) (hA0 : ∀ i, A i i = 0) (m : ι → ℝ) :
    Integrable (finiteQuadraticForm A (fun i z => X i z + m i)) μ :=
  (finiteQuadraticForm_shift_memLp_two hInd hLp A hA0 m).integrable one_le_two

theorem finiteQuadraticForm_shift_centered_sq_integrable [IsProbabilityMeasure μ]
    (hInd : iIndepFun X μ) (hLp : ∀ i, MemLp (X i) 2 μ)
    (A : ι → ι → ℝ) (hA0 : ∀ i, A i i = 0) (m : ι → ℝ) :
    Integrable (fun z => (finiteQuadraticForm A (fun i w => X i w + m i) z -
      ∑ i, ∑ j, A i j * m i * m j) ^ 2) μ :=
  ((finiteQuadraticForm_shift_memLp_two hInd hLp A hA0 m).sub (memLp_const _)).integrable_sq

theorem finiteQuadraticForm_shift_integral [IsProbabilityMeasure μ] (hInd : iIndepFun X μ)
    (hLp : ∀ i, MemLp (X i) 2 μ) (hMean : ∀ i, ∫ z, X i z ∂μ = 0)
    (A : ι → ι → ℝ) (hA0 : ∀ i, A i i = 0) (hAsymm : ∀ i j, A i j = A j i)
    (m : ι → ℝ) :
    (∫ z, finiteQuadraticForm A (fun i w => X i w + m i) z ∂μ) =
      ∑ i, ∑ j, A i j * m i * m j := by
  let b (i : ι) := ∑ j, A i j * m j
  let C := ∑ i, ∑ j, A i j * m i * m j
  have hQ := finiteQuadraticForm_integrable hInd hLp A hA0
  have hL := (finiteLinearForm_memLp_two hLp b).integrable one_le_two
  have hc : Integrable (fun _ : Ω => C) μ := integrable_const C
  have hsum : Integrable (fun z => finiteQuadraticForm A X z + 2 * (∑ i, b i * X i z)) μ := by
    refine (hQ.add (hL.const_mul 2)).congr (Filter.Eventually.of_forall ?_)
    intro z
    simp only [Pi.add_apply]
  simp_rw [finiteQuadraticForm_shift_eq A hAsymm m X]
  change (∫ z, finiteQuadraticForm A X z + 2 * (∑ i, b i * X i z) + C ∂μ) = C
  rw [integral_add hsum hc, integral_add hQ (hL.const_mul 2),
    integral_const_mul, finiteQuadraticForm_integral_zero hInd hLp hMean A hA0,
    finiteLinearForm_integral_zero hLp hMean b]
  simp only [mul_zero, zero_add, integral_const, probReal_univ, smul_eq_mul, one_mul]

theorem finiteQuadraticForm_shift_centered_second_moment [IsProbabilityMeasure μ]
    (hInd : iIndepFun X μ) (hLp : ∀ i, MemLp (X i) 2 μ)
    (hMean : ∀ i, ∫ z, X i z ∂μ = 0) (A : ι → ι → ℝ) (hA0 : ∀ i, A i i = 0)
    (hAsymm : ∀ i j, A i j = A j i) (m : ι → ℝ) :
    (∫ z, (finiteQuadraticForm A (fun i w => X i w + m i) z -
      ∑ i, ∑ j, A i j * m i * m j) ^ 2 ∂μ) =
      2 * ∑ i, ∑ j, (A i j) ^ 2 * (∫ z, (X i z) ^ 2 ∂μ) * (∫ z, (X j z) ^ 2 ∂μ) +
      4 * ∑ i, (∑ j, A i j * m j) ^ 2 * (∫ z, (X i z) ^ 2 ∂μ) := by
  let b (i : ι) := ∑ j, A i j * m j
  let L (z : Ω) := ∑ i, b i * X i z
  have hQlp := finiteQuadraticForm_memLp_two hInd hLp A hA0
  have hLlp : MemLp L 2 μ := finiteLinearForm_memLp_two hLp b
  have hQsq : Integrable (fun z => (finiteQuadraticForm A X z) ^ 2) μ := hQlp.integrable_sq
  have hLsq : Integrable (fun z => (L z) ^ 2) μ := hLlp.integrable_sq
  have hQL : Integrable (fun z => finiteQuadraticForm A X z * L z) μ :=
    hQlp.integrable_mul hLlp
  have hsum : Integrable (fun z => (finiteQuadraticForm A X z) ^ 2 +
      4 * (finiteQuadraticForm A X z * L z)) μ := by
    refine (hQsq.add (hQL.const_mul 4)).congr (Filter.Eventually.of_forall ?_)
    intro z
    simp only [Pi.add_apply]
  have hexp (z : Ω) : (finiteQuadraticForm A (fun i w => X i w + m i) z -
      ∑ i, ∑ j, A i j * m i * m j) ^ 2 =
      (finiteQuadraticForm A X z) ^ 2 + 4 * (finiteQuadraticForm A X z * L z) +
      4 * (L z) ^ 2 := by
    rw [finiteQuadraticForm_shift_eq A hAsymm m X]
    dsimp only [L, b]
    ring
  simp_rw [hexp]
  rw [integral_add hsum (hLsq.const_mul 4),
    integral_add hQsq (hQL.const_mul 4), integral_const_mul, integral_const_mul,
    finiteQuadraticForm_second_moment hInd hLp hMean A hA0 hAsymm]
  change _ + 4 * (∫ z, finiteQuadraticForm A X z * (∑ i, b i * X i z) ∂μ) +
    4 * (∫ z, (∑ i, b i * X i z) ^ 2 ∂μ) = _
  rw [finiteQuadraticForm_mul_linear_integral_zero hInd hLp hMean A hA0 b,
    finiteLinearForm_second_moment hInd hLp hMean b]
  simp only [mul_zero, add_zero, b]

end
end LeanPractice.PathOverlap.Internal.LowTemperature
