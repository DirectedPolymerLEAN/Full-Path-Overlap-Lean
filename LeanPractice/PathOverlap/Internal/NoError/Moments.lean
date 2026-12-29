module

public import LeanPractice.PathOverlap.Internal.WeightedSumLogDefect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The square of the normalized weight is bounded by a single integrable function
on the whole interval. Only the moment at twice the upper endpoint is used.
-/

open MeasureTheory ProbabilityTheory Set Filter

namespace LeanPractice.PathOverlap.Internal.NoError
public section

theorem normalized_square_bound (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (a b : ℝ) (ha : 0 < a)
    (hI : Icc a b ⊆ interior (integrableExpSet id ν))
    (h2 : Integrable (fun x : ℝ => Real.exp ((2 * b) * x)) ν) :
    ∃ M : ℝ, ∀ β ∈ Icc a b,
      let Y := fun x : ℝ => Real.exp (β * x - cgf id ν β)
      Integrable (fun x => Y x ^ 2) ν ∧ (∫ x, Y x ^ 2 ∂ν) ≤ M := by
  let D := fun x : ℝ => 1 + Real.exp ((2 * b) * x)
  have hD : Integrable D ν := (integrable_const (1 : ℝ)).add h2
  have hx2 : Integrable (fun x : ℝ => x ^ 2) ν := by
    by_contra h
    rw [integral_undef h] at hsecond
    exact zero_ne_one hsecond
  have hx : Integrable (id : ℝ → ℝ) ν :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hx2
      |>.integrable (by norm_num)
  refine ⟨∫ x, D x ∂ν, ?_⟩
  intro β hβ Y
  have hmgf : 1 ≤ mgf id ν β := by
    have hE := integrable_of_mem_integrableExpSet (interior_subset (hI hβ))
    have hint : Integrable (fun x : ℝ => 1 + β * id x) ν :=
      (integrable_const (1 : ℝ)).add (hx.const_mul β)
    have hle : (∫ x : ℝ, 1 + β * id x ∂ν) ≤ mgf id ν β :=
      integral_mono hint hE (fun x => by
        rw [add_comm]
        exact Real.add_one_le_exp (β * id x))
    rw [integral_add (integrable_const _) (hx.const_mul β), integral_const,
      integral_const_mul, show (∫ x, id x ∂ν) = 0 from hmean] at hle
    simpa using hle
  have hlog : 0 ≤ cgf id ν β := Real.log_nonneg hmgf
  have hle (x : ℝ) : Y x ^ 2 ≤ D x := by
    dsimp only [Y, D]
    rw [sq, ← Real.exp_add]
    by_cases h : 0 ≤ x
    · have hm := mul_le_mul_of_nonneg_right hβ.2 h
      exact (Real.exp_le_exp.mpr (show β * x - cgf id ν β + (β * x - cgf id ν β) ≤
        2 * b * x by linarith)).trans (le_add_of_nonneg_left zero_le_one)
    · have hm := mul_nonpos_of_nonneg_of_nonpos (ha.le.trans hβ.1) (le_of_not_ge h)
      exact (Real.exp_le_one_iff.mpr (by linarith)).trans
        (le_add_of_nonneg_right (Real.exp_nonneg _))
  have hm : Measurable Y := Real.continuous_exp.measurable.comp
    ((measurable_const.mul measurable_id).sub measurable_const)
  have hint : Integrable (fun x => Y x ^ 2) ν :=
    hD.mono' (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hle x)
  exact ⟨hint, integral_mono hint hD hle⟩

end
end LeanPractice.PathOverlap.Internal.NoError
