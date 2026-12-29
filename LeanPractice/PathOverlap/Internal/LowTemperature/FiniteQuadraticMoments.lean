module

public import LeanPractice.PathOverlap.Internal.LowTemperature.IndependentProductMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact quadratic moments for independent centered real variables in L². -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Ω → ℝ}

/-- The finite quadratic polynomial, summed over ordered pairs. -/
@[expose] noncomputable def finiteQuadraticForm (A : ι → ι → ℝ) (X : ι → Ω → ℝ)
    (z : Ω) : ℝ := ∑ p : ι × ι, A p.1 p.2 * (X p.1 z * X p.2 z)

omit [MeasurableSpace Ω] in
theorem finiteQuadraticForm_eq_double_sum (A : ι → ι → ℝ) (X : ι → Ω → ℝ) (z : Ω) :
    finiteQuadraticForm A X z = ∑ i, ∑ j, A i j * X i z * X j z := by
  rw [finiteQuadraticForm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Fintype ι] in
theorem quadratic_term_memLp_two (hInd : iIndepFun X μ)
    (hLp : ∀ i, MemLp (X i) 2 μ) (A : ι → ι → ℝ) (hA0 : ∀ i, A i i = 0)
    (p : ι × ι) : MemLp (fun z => A p.1 p.2 * (X p.1 z * X p.2 z)) 2 μ := by
  by_cases hp : p.1 = p.2
  · simp only [hp, hA0, zero_mul, MemLp.zero']
  · exact (independent_pair_memLp_two hInd hLp hp).const_mul _

theorem finiteQuadraticForm_memLp_two (hInd : iIndepFun X μ)
    (hLp : ∀ i, MemLp (X i) 2 μ) (A : ι → ι → ℝ) (hA0 : ∀ i, A i i = 0) :
    MemLp (finiteQuadraticForm A X) 2 μ := by
  unfold finiteQuadraticForm
  exact memLp_finsetSum Finset.univ (fun p _ => quadratic_term_memLp_two hInd hLp A hA0 p)

theorem finiteQuadraticForm_integrable [IsProbabilityMeasure μ] (hInd : iIndepFun X μ)
    (hLp : ∀ i, MemLp (X i) 2 μ) (A : ι → ι → ℝ) (hA0 : ∀ i, A i i = 0) :
    Integrable (finiteQuadraticForm A X) μ :=
  (finiteQuadraticForm_memLp_two hInd hLp A hA0).integrable (by norm_num)

theorem finiteQuadraticForm_sq_integrable (hInd : iIndepFun X μ)
    (hLp : ∀ i, MemLp (X i) 2 μ) (A : ι → ι → ℝ) (hA0 : ∀ i, A i i = 0) :
    Integrable (fun z => (finiteQuadraticForm A X z) ^ 2) μ :=
  (finiteQuadraticForm_memLp_two hInd hLp A hA0).integrable_sq

theorem finiteQuadraticForm_integral_zero [IsProbabilityMeasure μ] (hInd : iIndepFun X μ)
    (hLp : ∀ i, MemLp (X i) 2 μ) (hMean : ∀ i, ∫ z, X i z ∂μ = 0)
    (A : ι → ι → ℝ) (hA0 : ∀ i, A i i = 0) :
    (∫ z, finiteQuadraticForm A X z ∂μ) = 0 := by
  unfold finiteQuadraticForm
  rw [integral_finsetSum Finset.univ (fun p _ =>
    (quadratic_term_memLp_two hInd hLp A hA0 p).integrable (by norm_num))]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : p.1 = p.2
  · simp only [hp, hA0, zero_mul, integral_zero]
  · rw [integral_const_mul, independent_pair_integral_zero hInd hLp hMean hp, mul_zero]

omit [Fintype ι] in
theorem quadratic_term_product_integral (hInd : iIndepFun X μ)
    (hLp : ∀ i, MemLp (X i) 2 μ) (hMean : ∀ i, ∫ z, X i z ∂μ = 0)
    (A : ι → ι → ℝ) (hA0 : ∀ i, A i i = 0) (p q : ι × ι) :
    (∫ z, (A p.1 p.2 * (X p.1 z * X p.2 z)) *
      (A q.1 q.2 * (X q.1 z * X q.2 z)) ∂μ) =
      (A p.1 p.2 * A q.1 q.2) *
        ((if q = p then (∫ z, (X p.1 z) ^ 2 ∂μ) * (∫ z, (X p.2 z) ^ 2 ∂μ) else 0) +
         (if q = p.swap then (∫ z, (X p.1 z) ^ 2 ∂μ) * (∫ z, (X p.2 z) ^ 2 ∂μ) else 0)) := by
  by_cases hp : p.1 = p.2
  · simp only [hp, hA0, zero_mul, integral_zero]
  by_cases hq : q.1 = q.2
  · simp only [hq, hA0, zero_mul, mul_zero, integral_zero]
  have h1 : (q.1 = p.1 ∧ q.2 = p.2) ↔ q = p := Prod.ext_iff.symm
  have h2 : (q.1 = p.2 ∧ q.2 = p.1) ↔ q = p.swap := by
    constructor
    · rintro ⟨h1, h2⟩
      apply Prod.ext
      · simpa only [Prod.fst_swap] using h1
      · simpa only [Prod.snd_swap] using h2
    · intro h
      subst q
      simp only [Prod.fst_swap, Prod.snd_swap, and_self]
  have heq : (fun z => (A p.1 p.2 * (X p.1 z * X p.2 z)) *
      (A q.1 q.2 * (X q.1 z * X q.2 z))) =
      (fun z => (A p.1 p.2 * A q.1 q.2) *
        ((X p.1 z * X p.2 z) * (X q.1 z * X q.2 z))) := by
    funext z; ring
  rw [heq, integral_const_mul, independent_fourth_pair_integral hInd hLp hMean _ _ _ _ hp hq]
  simp only [h1, h2]

theorem finiteQuadraticForm_second_moment [IsProbabilityMeasure μ] (hInd : iIndepFun X μ)
    (hLp : ∀ i, MemLp (X i) 2 μ) (hMean : ∀ i, ∫ z, X i z ∂μ = 0)
    (A : ι → ι → ℝ) (hA0 : ∀ i, A i i = 0) (hAsymm : ∀ i j, A i j = A j i) :
    (∫ z, (finiteQuadraticForm A X z) ^ 2 ∂μ) =
      2 * ∑ i, ∑ j, (A i j) ^ 2 * (∫ z, (X i z) ^ 2 ∂μ) * (∫ z, (X j z) ^ 2 ∂μ) := by
  let T (p : ι × ι) (z : Ω) := A p.1 p.2 * (X p.1 z * X p.2 z)
  have hT (p : ι × ι) : MemLp (T p) 2 μ := quadratic_term_memLp_two hInd hLp A hA0 p
  have hPQ (p q : ι × ι) : Integrable (fun z => T p z * T q z) μ :=
    (hT p).integrable_mul (hT q)
  have hsquare (z : Ω) : (finiteQuadraticForm A X z) ^ 2 =
      ∑ p : ι × ι, ∑ q : ι × ι, T p z * T q z := by
    rw [finiteQuadraticForm, pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rfl
  have heval : (∫ z, (finiteQuadraticForm A X z) ^ 2 ∂μ) =
      ∑ p : ι × ι, ∑ q : ι × ι, ∫ z, T p z * T q z ∂μ := by
    simp_rw [hsquare]
    rw [integral_finsetSum Finset.univ (fun p _ =>
      integrable_finsetSum Finset.univ (fun q _ => hPQ p q))]
    apply Finset.sum_congr rfl
    intro p _
    exact integral_finsetSum Finset.univ (fun q _ => hPQ p q)
  rw [heval]
  have hterm (p : ι × ι) : (∑ q : ι × ι, ∫ z, T p z * T q z ∂μ) =
      2 * (A p.1 p.2) ^ 2 * (∫ z, (X p.1 z) ^ 2 ∂μ) * (∫ z, (X p.2 z) ^ 2 ∂μ) := by
    simp_rw [T, quadratic_term_product_integral hInd hLp hMean A hA0,
      mul_add, mul_ite, mul_zero]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    cases p with
    | mk i j =>
      change A i j * A i j * _ + A i j * A j i * _ = _
      rw [hAsymm j i]
      ring
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end
end LeanPractice.PathOverlap.Internal.LowTemperature
