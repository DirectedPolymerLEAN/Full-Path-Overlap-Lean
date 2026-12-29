module

public import LeanPractice.PathOverlap.Internal.LowTemperature.FiniteQuadraticMoments
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Ring

/-! Linear moments and the mixed quadratic-linear moment from actual independence and L² data. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Ω → ℝ}

theorem finiteLinearForm_memLp_two (hLp : ∀ i, MemLp (X i) 2 μ) (b : ι → ℝ) :
    MemLp (fun z => ∑ i, b i * X i z) 2 μ :=
  memLp_finsetSum Finset.univ (fun i _ => (hLp i).const_mul (b i))

theorem finiteLinearForm_integral_zero [IsProbabilityMeasure μ]
    (hLp : ∀ i, MemLp (X i) 2 μ) (hMean : ∀ i, ∫ z, X i z ∂μ = 0) (b : ι → ℝ) :
    (∫ z, ∑ i, b i * X i z ∂μ) = 0 := by
  rw [integral_finsetSum Finset.univ (fun i _ =>
    ((hLp i).const_mul (b i)).integrable one_le_two)]
  simp only [integral_const_mul, hMean, mul_zero, Finset.sum_const_zero]

theorem finiteLinearForm_second_moment [IsProbabilityMeasure μ] (hInd : iIndepFun X μ)
    (hLp : ∀ i, MemLp (X i) 2 μ) (hMean : ∀ i, ∫ z, X i z ∂μ = 0) (b : ι → ℝ) :
    (∫ z, (∑ i, b i * X i z) ^ 2 ∂μ) = ∑ i, (b i) ^ 2 * (∫ z, (X i z) ^ 2 ∂μ) := by
  have hB (i : ι) : MemLp (fun z => b i * X i z) 2 μ := (hLp i).const_mul (b i)
  have hvar := IndepFun.variance_sum (s := Finset.univ) (fun i _ => hB i)
    (by
      intro i _ j _ hij
      exact (hInd.indepFun hij).comp (measurable_const.mul measurable_id)
        (measurable_const.mul measurable_id))
  have hv (i : ι) : variance (X i) μ = ∫ z, (X i z) ^ 2 ∂μ := by
    rw [variance_eq_integral (hLp i).aemeasurable, hMean]
    simp only [sub_zero]
  have hsum : (∑ i, fun z => b i * X i z) = (fun z => ∑ i, b i * X i z) := by
    funext z
    simp only [Finset.sum_apply]
  rw [hsum] at hvar
  rw [variance_eq_integral (finiteLinearForm_memLp_two hLp b).aemeasurable,
    finiteLinearForm_integral_zero hLp hMean b] at hvar
  simp only [sub_zero, variance_const_mul, hv] at hvar
  exact hvar

omit [Fintype ι] in
theorem independent_pair_times_coordinate_integrable (hInd : iIndepFun X μ)
    (hLp : ∀ i, MemLp (X i) 2 μ) {i j : ι} (hij : i ≠ j) (k : ι) :
    Integrable (fun z => (X i z * X j z) * X k z) μ :=
  (independent_pair_memLp_two hInd hLp hij).integrable_mul (hLp k)

omit [Fintype ι] in
theorem independent_pair_times_coordinate_integral_zero (hInd : iIndepFun X μ)
    (hLp : ∀ i, MemLp (X i) 2 μ) (hMean : ∀ i, ∫ z, X i z ∂μ = 0)
    {i j : ι} (hij : i ≠ j) (k : ι) :
    (∫ z, (X i z * X j z) * X k z ∂μ) = 0 := by
  by_cases hki : k = i
  · subst k
    have hs := (hInd.indepFun hij).comp (measurable_id.pow_const 2) measurable_id
    calc
      _ = ∫ z, (X i z) ^ 2 * X j z ∂μ := by congr 1; funext z; ring
      _ = (∫ z, (X i z) ^ 2 ∂μ) * (∫ z, X j z ∂μ) := by
        simpa only [Function.comp_def, id_eq] using hs.integral_fun_mul_eq_mul_integral
          ((hLp i).aestronglyMeasurable.pow 2) (hLp j).aestronglyMeasurable
      _ = 0 := by rw [hMean, mul_zero]
  by_cases hkj : k = j
  · subst k
    have hs := (hInd.indepFun hij).comp measurable_id (measurable_id.pow_const 2)
    calc
      _ = ∫ z, X i z * (X j z) ^ 2 ∂μ := by congr 1; funext z; ring
      _ = (∫ z, X i z ∂μ) * (∫ z, (X j z) ^ 2 ∂μ) := by
        simpa only [Function.comp_def, id_eq] using hs.integral_fun_mul_eq_mul_integral
          (hLp i).aestronglyMeasurable ((hLp j).aestronglyMeasurable.pow 2)
      _ = 0 := by rw [hMean, zero_mul]
  have hs := hInd.indepFun_mul_left₀
    (fun a => (hLp a).aestronglyMeasurable.aemeasurable) i j k
    (Ne.symm hki) (Ne.symm hkj)
  have he := hs.integral_fun_mul_eq_mul_integral
    ((hLp i).aestronglyMeasurable.mul (hLp j).aestronglyMeasurable)
    (hLp k).aestronglyMeasurable
  simp only [Pi.mul_apply] at he
  rw [he, independent_pair_integral_zero hInd hLp hMean hij, zero_mul]

theorem finiteQuadraticForm_mul_linear_integral_zero (hInd : iIndepFun X μ)
    (hLp : ∀ i, MemLp (X i) 2 μ) (hMean : ∀ i, ∫ z, X i z ∂μ = 0)
    (A : ι → ι → ℝ) (hA0 : ∀ i, A i i = 0) (b : ι → ℝ) :
    (∫ z, finiteQuadraticForm A X z * (∑ k, b k * X k z) ∂μ) = 0 := by
  have hT (p : ι × ι) (k : ι) :
      Integrable (fun z => (A p.1 p.2 * (X p.1 z * X p.2 z)) * (b k * X k z)) μ :=
    (quadratic_term_memLp_two hInd hLp A hA0 p).integrable_mul ((hLp k).const_mul (b k))
  have hexpand (z : Ω) : finiteQuadraticForm A X z * (∑ k, b k * X k z) =
      ∑ p : ι × ι, ∑ k, (A p.1 p.2 * (X p.1 z * X p.2 z)) * (b k * X k z) := by
    rw [finiteQuadraticForm, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ (fun p _ =>
    integrable_finsetSum Finset.univ (fun k _ => hT p k))]
  apply Finset.sum_eq_zero
  intro p _
  rw [integral_finsetSum Finset.univ (fun k _ => hT p k)]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hp : p.1 = p.2
  · simp only [hp, hA0, zero_mul, integral_zero]
  have heq : (fun z => (A p.1 p.2 * (X p.1 z * X p.2 z)) * (b k * X k z)) =
      (fun z => (A p.1 p.2 * b k) * ((X p.1 z * X p.2 z) * X k z)) := by
    funext z; ring
  rw [heq, integral_const_mul,
    independent_pair_times_coordinate_integral_zero hInd hLp hMean hp k, mul_zero]

end
end LeanPractice.PathOverlap.Internal.LowTemperature
