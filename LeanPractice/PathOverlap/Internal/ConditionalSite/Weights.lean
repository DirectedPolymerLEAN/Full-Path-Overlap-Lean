module

public import LeanPractice.PathOverlap.Internal.InfiniteExponentialTilt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Scalar weights in the single-site conditional law. The factor corresponding to the
zeroed visit probability cancels under normalization. -/

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace LeanPractice.PathOverlap.Internal.ConditionalSite
public section

theorem measurable_weight (β : ℝ≥0) (a : ℝ) :
    Measurable (fun t : ℝ => Real.exp ((β : ℝ) * t) /
      (1 - a + a * Real.exp ((β : ℝ) * t))) :=
  (measurable_id.const_mul _).exp.div
    (measurable_const.add (measurable_const.mul (measurable_id.const_mul _).exp))

theorem weight_integral (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ≥0) {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    let w := fun t : ℝ => Real.exp ((β : ℝ) * t) /
      (1 - a + a * Real.exp ((β : ℝ) * t))
    Integrable w ν ∧ 0 < ∫ t, w t ∂ν := by
  intro w
  have hD (t : ℝ) := site_tilt_denominator_pos ⟨ha.1.le, ha.2⟩
    (Real.exp_pos ((β : ℝ) * t))
  have hp (t : ℝ) : 0 < w t := div_pos (Real.exp_pos _) (hD t)
  have hi : Integrable w ν := by
    apply Integrable.mono' (integrable_const (1 / a))
      (measurable_weight β a).aestronglyMeasurable
    apply Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs, abs_of_pos (hp t)]
    apply (div_le_div_iff₀ (hD t) ha.1).2
    rw [one_mul, mul_comm]
    exact le_add_of_nonneg_left (sub_nonneg.mpr ha.2)
  refine ⟨hi, (integral_pos_iff_support_of_nonneg (fun t => (hp t).le) hi).2 ?_⟩
  have hs : Function.support w = univ := Set.eq_univ_iff_forall.mpr fun t => (hp t).ne'
  rw [hs, measure_univ]
  exact zero_lt_one

theorem small_weight_bound {a y : ℝ} (ha : a ∈ Ioc (0 : ℝ) (1 / 2)) (hy : 0 < y) :
    0 < y / (1 - a + a * y) ∧ y / (1 - a + a * y) ≤ 2 * y := by
  have hd : 1 / 2 ≤ 1 - a + a * y := by linarith only [ha.2, mul_pos ha.1 hy]
  have hd' : 0 < 1 - a + a * y := lt_of_lt_of_le (by norm_num) hd
  refine ⟨div_pos hy hd', (div_le_iff₀ hd').2 ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hd hy.le]

theorem tendsto_weight (y : ℝ) :
    Tendsto (fun a : ℝ => y / (1 - a + a * y)) (𝓝[>] 0) (𝓝 y) := by
  have h : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hd := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).add (h.mul_const y)
  have ht : Tendsto (fun a : ℝ => y / (1 - a + a * y)) (𝓝[>] 0)
      (𝓝 (y / (1 - 0 + 0 * y))) :=
    (tendsto_const_nhds (x := y)).div hd (by rw [sub_zero, zero_mul, add_zero]; exact one_ne_zero)
  simpa only [sub_zero, zero_mul, add_zero, div_one] using ht

/-- The same dominated-convergence argument applies under the full law with finite
exponential moment and under its restriction to any lower half-line. -/
theorem tendsto_weight_integral (ν : Measure ℝ) (β : ℝ≥0)
    (hi : Integrable (fun t : ℝ => Real.exp ((β : ℝ) * t)) ν) :
    let Y := fun t : ℝ => Real.exp ((β : ℝ) * t)
    Tendsto (fun a : ℝ => ∫ t, Y t / (1 - a + a * Y t) ∂ν)
      (𝓝[>] 0) (𝓝 (∫ t, Y t ∂ν)) := by
  intro Y
  apply tendsto_integral_filter_of_dominated_convergence (fun t => 2 * Y t)
  · exact Eventually.of_forall fun a => (measurable_weight β a).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with a ha
    apply Eventually.of_forall
    intro t
    have h := small_weight_bound ha (Real.exp_pos ((β : ℝ) * t))
    rw [Real.norm_eq_abs, abs_of_pos h.1]
    exact h.2
  · exact hi.const_mul 2
  · exact Eventually.of_forall fun t => tendsto_weight (Y t)

/-- Compare the denominator from the manuscript with the earlier regularization at
twice the visit parameter. -/
theorem tendsto_weight_integral_atTop (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ≥0) (h : annealedFreeEnergy ν β = ⊤) :
    let Y := fun t : ℝ => Real.exp ((β : ℝ) * t)
    Tendsto (fun a : ℝ => ∫ t, Y t / (1 - a + a * Y t) ∂ν) (𝓝[>] 0) atTop := by
  intro Y
  have hd : Tendsto (fun a : ℝ => 2 * a) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    refine ⟨by simpa only [mul_zero] using ha.const_mul 2, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact mul_pos (by norm_num) ha
  refine tendsto_atTop_mono' _ ?_
    ((integral_regularizedExponential_tendsto_atTop ν β h).comp hd)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with a ha
  apply integral_mono (integrable_regularizedExponential ν β (mul_pos (by norm_num) ha.1))
    (weight_integral ν β ha).1
  intro t
  have hy : 0 < Y t := Real.exp_pos _
  change Y t / (1 + (2 * a / 2) * Y t) ≤ Y t / (1 - a + a * Y t)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_left hy.le (site_tilt_denominator_pos ⟨ha.1.le, ha.2⟩ hy)
    (add_le_add_left (sub_le_self _ ha.1.le) _)

/-- With a finite exponential moment M, the normalizing integral eventually exceeds M/2.
Thus the normalized density is eventually dominated by the integrable function 2Y/(M/2). -/
theorem normalized_weight_error (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hi : Integrable (fun t : ℝ => Real.exp ((β : ℝ) * t)) ν) :
    let Y := fun t : ℝ => Real.exp ((β : ℝ) * t)
    let w := fun a t : ℝ => Y t / (1 - a + a * Y t)
    let D := fun a t => w a t / (∫ r, w a r ∂ν)
    let M := ∫ t, Y t ∂ν
    (∀ t, Tendsto (fun a => D a t) (𝓝[>] 0) (𝓝 (Y t / M))) ∧
      Tendsto (fun a => ∫ t, |D a t - Y t / M| ∂ν) (𝓝[>] 0) (𝓝 0) := by
  intro Y w D M
  have hM : 0 < M := integral_exp_pos hi
  have hden : Tendsto (fun a => ∫ t, w a t ∂ν) (𝓝[>] 0) (𝓝 M) :=
    tendsto_weight_integral ν β hi
  have hpoint (t : ℝ) : Tendsto (fun a => D a t) (𝓝[>] 0) (𝓝 (Y t / M)) :=
    (tendsto_weight (Y t)).div hden hM.ne'
  refine ⟨hpoint, ?_⟩
  have hzero : (∫ _ : ℝ, (0 : ℝ) ∂ν) = 0 := integral_zero _ _
  conv_rhs => rw [← hzero]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t => 2 * Y t / (M / 2) + Y t / M)
  · apply Eventually.of_forall
    intro a
    have hd : Measurable (fun t => D a t - Y t / M) :=
      ((measurable_weight β a).div_const _).sub ((measurable_id.const_mul _).exp.div_const _)
    exact (continuous_abs.measurable.comp hd).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
      hden.eventually (lt_mem_nhds (half_lt_self hM))] with a ha had
    have hnorm : M / 2 < ∫ r, w a r ∂ν := had
    apply Eventually.of_forall
    intro t
    have hy : 0 < Y t := Real.exp_pos _
    have hw : 0 < w a t ∧ w a t ≤ 2 * Y t := small_weight_bound ha hy
    have hp : 0 < D a t := div_pos hw.1 ((half_pos hM).trans hnorm)
    rw [Real.norm_eq_abs, abs_abs]
    apply (abs_sub _ _).trans
    rw [abs_of_pos hp, abs_of_pos (div_pos hy hM)]
    exact add_le_add_left (div_le_div₀ (by positivity) hw.2 (half_pos hM) hnorm.le) _
  · exact ((hi.const_mul _).div_const _).add (hi.div_const _)
  · apply Eventually.of_forall
    intro t
    have ht : Tendsto (fun a => |D a t - Y t / M|) (𝓝[>] 0) (𝓝 |Y t / M - Y t / M|) :=
      ((hpoint t).sub_const _).abs
    simpa only [sub_self, abs_zero] using ht

end
end LeanPractice.PathOverlap.Internal.ConditionalSite
