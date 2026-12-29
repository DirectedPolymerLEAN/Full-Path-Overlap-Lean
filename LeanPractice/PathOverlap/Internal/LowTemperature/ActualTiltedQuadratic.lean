module

public import LeanPractice.PathOverlap.Internal.LowTemperature.CumulantBounds
public import LeanPractice.PathOverlap.Internal.LowTemperature.FiniteTiltedFieldMoments
public import LeanPractice.PathOverlap.Internal.LowTemperature.NonnegativeQuadraticBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Small scalar tilted means; the actual finite-tilt quadratic composition follows reviewed inputs. -/

open MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators Classical
universe u v
namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

theorem exists_near_zero_tilted_mean_two_sided_bounds (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x : ℝ, x ∂ν) = 0) (hsecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 ≤ t → t < r →
      t / 2 ≤ (∫ x : ℝ, x ∂(ν.tilted (fun x : ℝ => t * x))) ∧
      (∫ x : ℝ, x ∂(ν.tilted (fun x : ℝ => t * x))) ≤ 2 * t := by
  obtain ⟨r, hr, hlocal⟩ := exists_near_zero_second_derivative_bounds ν hmean hsecond hexp
  obtain ⟨s, hs, hlower⟩ := exists_near_zero_tilted_mean_variance_bounds ν hmean hsecond hexp
  refine ⟨min r s, lt_min hr hs, fun t ht htr => ?_⟩
  have htr' : t < r := htr.trans_le (min_le_left r s)
  have hdom : Ioo (-r) r ⊆ interior (integrableExpSet id ν) :=
    fun u hu => (hlocal u (abs_lt.mpr hu)).1
  have hzero : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have htmem : t ∈ Ioo (-r) r := ⟨(neg_lt_zero.mpr hr).trans_le ht, htr'⟩
  have hstep : deriv (cgf id ν) t - deriv (cgf id ν) 0 ≤ 2 * (t - 0) := by
    apply (convex_Ioo (-r) r).image_sub_le_mul_sub_of_deriv_le
      (f := deriv (cgf id ν)) ?_ ?_ ?_ 0 hzero t htmem ht
    · intro u hu
      exact ((analyticAt_cgf (hdom hu)).deriv.continuousAt).continuousWithinAt
    · intro u hu
      exact (analyticAt_cgf (hdom (interior_subset hu))).deriv.differentiableAt.differentiableWithinAt
    · intro u hu
      have humem : u ∈ Ioo (-r) r := interior_subset hu
      simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
        (hlocal u (abs_lt.mpr humem)).2.2
  rw [deriv_cgf_zero_of_mean_zero ν hmean hexp, sub_zero, sub_zero] at hstep
  refine ⟨(hlower t ht (htr.trans_le (min_le_right r s))).1, ?_⟩
  calc
    _ = deriv (cgf id ν) t := by
      simpa only [id_eq] using integral_tilted_mul_self (X := id) (hdom htmem)
    _ ≤ 2 * t := hstep

theorem exists_near_zero_actual_tilted_quadratic_bounds
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x : ℝ, x ∂ν) = 0) (hsecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 ≤ t → t < r →
      ∃ hExp : Integrable (fun x : ℝ => Real.exp (t * x)) ν,
      ∀ (ι : Type u) [Fintype ι] (Ω : Type v) [MeasurableSpace Ω]
        (P : Measure Ω) [IsProbabilityMeasure P] (X : ι → Ω → ℝ)
        (_hi : iIndepFun X P) (_hLaw : ∀ j, IdentDistrib (X j) id P ν)
        (H : ι → ι → ℝ) (_hH : ∀ i j, 0 ≤ H i j) (_hH0 : ∀ i, H i i = 0)
        (_hSym : ∀ i j, H i j = H j i) (T : Finset ι),
      let Q := P.withDensity (fun z => ENNReal.ofReal
        (finiteEnvironmentTiltDensity ν t hExp T (fun j => X j z)))
      let U := finiteQuadraticForm H X
      let a := ∫ x : ℝ, x ∂(ν.tilted (fun x : ℝ => t * x))
      let S := ∑ i ∈ T, ∑ j ∈ T, H i j
      let B := 8 * ∑ i, ∑ j, (H i j) ^ 2 +
        32 * t ^ 2 * ∑ i, (∑ j ∈ T, H i j) ^ 2
      IsProbabilityMeasure Q ∧ MemLp U 2 Q ∧ Integrable U Q ∧
        (∫ z, U z ∂Q) = a ^ 2 * S ∧
        t ^ 2 / 4 * S ≤ (∫ z, U z ∂Q) ∧
        Integrable (fun z => (U z - ∫ w, U w ∂Q) ^ 2) Q ∧
        (∫ z, (U z - ∫ w, U w ∂Q) ^ 2 ∂Q) ≤ B ∧ variance U Q ≤ B := by
  obtain ⟨r, hr, hfield⟩ :=
    exists_near_zero_finiteTilt_centered_field_moments.{u, v} ν hmean hsecond hexp
  obtain ⟨s, hs, hscalar⟩ := exists_near_zero_tilted_mean_two_sided_bounds ν hmean hsecond hexp
  refine ⟨min r s, lt_min hr hs, fun t ht htr => ?_⟩
  obtain ⟨hExp, hfamily⟩ := hfield t ht (htr.trans_le (min_le_left r s))
  have hmeanT := hscalar t ht (htr.trans_le (min_le_right r s))
  refine ⟨hExp, ?_⟩
  intro ι _ Ω _ P _ X hi hLaw H hH hH0 hSym T
  let Q := P.withDensity (fun z => ENNReal.ofReal
    (finiteEnvironmentTiltDensity ν t hExp T (fun j => X j z)))
  let a := ∫ x : ℝ, x ∂(ν.tilted (fun x : ℝ => t * x))
  let m (i : ι) := if i ∈ T then a else 0
  let Y (i : ι) (z : Ω) := X i z - m i
  let U := finiteQuadraticForm H X
  let S := ∑ i ∈ T, ∑ j ∈ T, H i j
  let B := 8 * ∑ i, ∑ j, (H i j) ^ 2 + 32 * t ^ 2 * ∑ i, (∑ j ∈ T, H i j) ^ 2
  have hf : IsProbabilityMeasure Q ∧ iIndepFun Y Q ∧
      (∀ i, (∫ z, X i z ∂Q) = m i) ∧
      ∀ i, MemLp (Y i) 2 Q ∧ (∫ z, Y i z ∂Q) = 0 ∧
        (∫ z, (Y i z) ^ 2 ∂Q) ≤ 2 ∧ (i ∈ T → t / 2 ≤ m i) :=
    hfamily ι Ω P X hi hLaw T
  let : IsProbabilityMeasure Q := hf.1
  have hYlp (i : ι) : MemLp (Y i) 2 Q := (hf.2.2.2 i).1
  have hYmean (i : ι) : (∫ z, Y i z ∂Q) = 0 := (hf.2.2.2 i).2.1
  have hYsecond (i : ι) : (∫ z, (Y i z) ^ 2 ∂Q) ≤ 2 := (hf.2.2.2 i).2.2.1
  have haLo : t / 2 ≤ a := hmeanT.1
  have haHi : a ≤ 2 * t := hmeanT.2
  have hg := nonnegative_selected_quadratic_moments hf.2.1 hYlp hYmean hYsecond
    H hH hH0 hSym T t a ht haLo haHi
  have hback : (fun i z => Y i z + (if i ∈ T then a else 0)) = X := by
    funext i z
    dsimp only [Y, m]
    exact sub_add_cancel _ _
  dsimp only at hg
  rw [hback] at hg
  obtain ⟨hUlp, hUint, hUmean, hUlower, hUsq, hUbound⟩ := hg
  have hcentInt : Integrable (fun z => (U z - ∫ w, U w ∂Q) ^ 2) Q := by
    rw [hUmean]
    exact hUsq
  have hcentBound : (∫ z, (U z - ∫ w, U w ∂Q) ^ 2 ∂Q) ≤ B := by
    rw [hUmean]
    exact hUbound
  refine ⟨hf.1, hUlp, hUint, hUmean, hUlower, hcentInt, hcentBound, ?_⟩
  rw [variance_eq_integral hUlp.aemeasurable]
  exact hcentBound

end
end LeanPractice.PathOverlap.Internal.LowTemperature
