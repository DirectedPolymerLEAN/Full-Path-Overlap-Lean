module

public import LeanPractice.PathOverlap.Internal.LowTemperature.NearZeroCumulants
public import Mathlib.Probability.Moments.Tilted
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantitative consequences of local cumulant bounds

Ordinary analytic support for Lacoin, arXiv:0901.0699v3, (3.22) and (4.43).
These lemmas use actual cumulant derivatives and Mathlib's existing tilted
measure. They introduce no corridor, density or restricted-partition definition.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LeanPractice.PathOverlap.Internal.LowTemperature
public section

theorem deriv_cgf_sub_ge_of_second_deriv_ge (ν : Measure ℝ) {r a b : ℝ}
    (hdom : Ioo (-r) r ⊆ interior (integrableExpSet id ν))
    (hbound : ∀ t ∈ Ioo (-r) r, (1 / 2 : ℝ) ≤ iteratedDeriv 2 (cgf id ν) t)
    (ha : a ∈ Ioo (-r) r) (hb : b ∈ Ioo (-r) r) (hab : a ≤ b) :
    (1 / 2 : ℝ) * (b - a) ≤ deriv (cgf id ν) b - deriv (cgf id ν) a := by
  apply (convex_Ioo (-r) r).mul_sub_le_image_sub_of_le_deriv
    (f := deriv (cgf id ν)) ?_ ?_ ?_ a ha b hb hab
  · intro t ht
    exact ((analyticAt_cgf (hdom ht)).deriv.continuousAt).continuousWithinAt
  · intro t ht
    have hd := (analyticAt_cgf (hdom (interior_subset ht))).deriv.differentiableAt
    exact hd.differentiableWithinAt
  · intro t ht
    simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
      hbound t (interior_subset ht)

theorem cgf_le_sq_of_second_deriv_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x : ℝ, x ∂ν) = 0) {r t : ℝ}
    (hdom : Ioo (-r) r ⊆ interior (integrableExpSet id ν))
    (hbound : ∀ u ∈ Ioo (-r) r, iteratedDeriv 2 (cgf id ν) u ≤ 2)
    (ht : |t| < r) : cgf id ν t ≤ t ^ 2 := by
  by_cases ht0 : t = 0
  · rw [ht0, cgf_zero, zero_pow (by decide : 2 ≠ 0)]
  have hr : 0 < r := (abs_nonneg t).trans_lt ht
  have hzero : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hseg : uIcc 0 t ⊆ Ioo (-r) r := by
    intro u hu
    rcases mem_uIcc.mp hu with hu | hu
    · exact ⟨(neg_lt_zero.mpr hr).trans_le hu.1, hu.2.trans_lt (le_abs_self t |>.trans_lt ht)⟩
    · exact ⟨(neg_lt_of_abs_lt ht).trans_le hu.1, hu.2.trans_lt hr⟩
  have huniq : UniqueDiffOn ℝ (uIcc 0 t) := uniqueDiffOn_uIcc (Ne.symm ht0)
  have hderiv : deriv (cgf id ν) 0 = 0 := by
    rw [deriv_cgf_zero (hdom hzero)]
    change (∫ x : ℝ, x ∂ν) / ν.real univ = 0
    rw [hmean, zero_div]
  have hd0 : derivWithin (cgf id ν) (uIcc 0 t) 0 = 0 := by
    rw [(analyticAt_cgf (hdom hzero)).differentiableAt.derivWithin
      (huniq 0 left_mem_uIcc), hderiv]
  have hcont : ContDiffOn ℝ 2 (cgf id ν) (uIcc 0 t) :=
    ((analyticOn_cgf (X := id) (μ := ν)).mono (hseg.trans hdom)).contDiffOn huniq
  obtain ⟨u, hu, heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := cgf id ν) (n := 1) (x₀ := 0) (x := t) (Ne.symm ht0) hcont
  have htaylor : taylorWithinEval (cgf id ν) 1 (uIcc 0 t) 0 t = 0 := by
    rw [taylorWithinEval_succ]
    simp only [Nat.zero_add, taylor_within_zero_eval, iteratedDerivWithin_one, hd0, cgf_zero,
      smul_zero, add_zero]
  rw [htaylor, sub_zero] at heq
  norm_num at heq
  rw [heq]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact (mul_le_mul_of_nonneg_right (hbound u (hseg (uIoo_subset_uIcc_self hu)))
    (sq_nonneg t)).trans_eq (mul_comm 2 (t ^ 2))

theorem exists_near_zero_cgf_cost_bound (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x : ℝ, x ∂ν) = 0)
    (hsecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, |δ| < r →
      cgf id ν δ + cgf id ν (-δ) ≤ 2 * δ ^ 2 := by
  obtain ⟨r, hr, hlocal⟩ := exists_near_zero_second_derivative_bounds ν hmean hsecond hexp
  have hdom : Ioo (-r) r ⊆ interior (integrableExpSet id ν) :=
    fun t ht => (hlocal t (abs_lt.mpr ht)).1
  have hbound : ∀ t ∈ Ioo (-r) r, iteratedDeriv 2 (cgf id ν) t ≤ 2 :=
    fun t ht => (hlocal t (abs_lt.mpr ht)).2.2
  refine ⟨r, hr, fun δ hδ => ?_⟩
  have hp := cgf_le_sq_of_second_deriv_le ν hmean hdom hbound hδ
  have hn := cgf_le_sq_of_second_deriv_le ν hmean hdom hbound
    (by simpa only [abs_neg] using hδ : |-δ| < r)
  rw [neg_sq] at hn
  linarith only [hp, hn]

theorem cgf_negative_shift_le_of_second_deriv_ge (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {r β δ : ℝ}
    (hdom : Ioo (-r) r ⊆ interior (integrableExpSet id ν))
    (hbound : ∀ t ∈ Ioo (-r) r, (1 / 2 : ℝ) ≤ iteratedDeriv 2 (cgf id ν) t)
    (hβ : 0 ≤ β) (hβr : β < r) (hδ : 0 ≤ δ) (hδr : δ < r) :
    cgf id ν (β - δ) - cgf id ν (-δ) - cgf id ν β ≤ -β * δ / 2 := by
  have hmem (t : ℝ) (ht : t ∈ Icc (-δ) 0) :
      t ∈ Ioo (-r) r ∧ t + β ∈ Ioo (-r) r := by
    constructor <;> constructor <;> linarith only [ht.1, ht.2, hβ, hβr, hδ, hδr]
  have hg (t : ℝ) (ht : t ∈ Icc (-δ) 0) :
      HasDerivAt (fun u : ℝ => cgf id ν (u + β) - cgf id ν u)
        (deriv (cgf id ν) (t + β) - deriv (cgf id ν) t) t := by
    have hbase := (analyticAt_cgf (hdom (hmem t ht).2)).differentiableAt.hasDerivAt
    have hleft := hbase.comp t ((hasDerivAt_id t).add_const β)
    simpa only [Function.comp_apply, id_eq, mul_one] using
      hleft.fun_sub ((analyticAt_cgf (hdom (hmem t ht).1)).differentiableAt.hasDerivAt)
  have hstep : β / 2 * (0 - -δ) ≤
      (cgf id ν (0 + β) - cgf id ν 0) -
        (cgf id ν (-δ + β) - cgf id ν (-δ)) := by
    apply (convex_Icc (-δ) 0).mul_sub_le_image_sub_of_le_deriv
      (f := fun u : ℝ => cgf id ν (u + β) - cgf id ν u) ?_ ?_ ?_
      (-δ) ⟨le_rfl, neg_nonpos.mpr hδ⟩ 0 ⟨neg_nonpos.mpr hδ, le_rfl⟩
      (neg_nonpos.mpr hδ)
    · intro t ht
      exact (hg t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hg t (interior_subset ht)).deriv]
      have hb := deriv_cgf_sub_ge_of_second_deriv_ge ν hdom hbound
        (hmem t (interior_subset ht)).1 (hmem t (interior_subset ht)).2
        (le_add_of_nonneg_right hβ)
      linarith only [hb]
  have hsum : -δ + β = β - δ := by ring
  simp only [zero_add, cgf_zero, sub_zero, zero_sub, neg_neg, hsum] at hstep
  linarith only [hstep]

theorem exists_near_zero_negative_shift_bound (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x : ℝ, x ∂ν) = 0)
    (hsecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν) :
    ∃ r : ℝ, 0 < r ∧ ∀ β δ : ℝ, 0 ≤ β → β < r → 0 ≤ δ → δ < r →
      cgf id ν (β - δ) - cgf id ν (-δ) - cgf id ν β ≤ -β * δ / 2 := by
  obtain ⟨r, hr, hlocal⟩ := exists_near_zero_second_derivative_bounds ν hmean hsecond hexp
  refine ⟨r, hr, fun β δ hβ hβr hδ hδr => ?_⟩
  exact cgf_negative_shift_le_of_second_deriv_ge ν
    (fun t ht => (hlocal t (abs_lt.mpr ht)).1)
    (fun t ht => (hlocal t (abs_lt.mpr ht)).2.1) hβ hβr hδ hδr

theorem exists_near_zero_tilted_mean_variance_bounds (ν : Measure ℝ)
    [IsProbabilityMeasure ν]
    (hmean : (∫ x : ℝ, x ∂ν) = 0)
    (hsecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν) :
    ∃ r : ℝ, 0 < r ∧ ∀ β : ℝ, 0 ≤ β → β < r →
      β / 2 ≤ (∫ x : ℝ, x ∂(ν.tilted (fun x : ℝ => β * x))) ∧
      Var[id; ν.tilted (fun x : ℝ => β * x)] ≤ 2 := by
  obtain ⟨r, hr, hlocal⟩ := exists_near_zero_second_derivative_bounds ν hmean hsecond hexp
  refine ⟨r, hr, fun β hβ hβr => ?_⟩
  have hzero : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_neg_iff_pos.mpr hr, hr⟩
  have hβmem : β ∈ Ioo (-r) r := ⟨(neg_lt_zero.mpr hr).trans_le hβ, hβr⟩
  have hint := (hlocal β (abs_lt.mpr hβmem)).1
  have hderiv := deriv_cgf_sub_ge_of_second_deriv_ge ν
    (fun t ht => (hlocal t (abs_lt.mpr ht)).1)
    (fun t ht => (hlocal t (abs_lt.mpr ht)).2.1) hzero hβmem hβ
  rw [deriv_cgf_zero_of_mean_zero ν hmean hexp, sub_zero, sub_zero] at hderiv
  have hm := integral_tilted_mul_self (X := id) hint
  have hv := variance_tilted_mul (X := id) hint
  simp only [id_eq] at hm hv
  constructor
  · rw [hm]
    linarith only [hderiv]
  · rw [hv]
    exact (hlocal β (abs_lt.mpr hβmem)).2.2

end
end LeanPractice.PathOverlap.Internal.LowTemperature
