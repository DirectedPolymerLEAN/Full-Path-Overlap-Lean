module

public import LeanPractice.PathOverlap.Internal.SingleSiteVisitProbability
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecificLimits.Basic

/-! The scalar estimate used when the exponential moment is infinite. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology

namespace LeanPractice.PathOverlap.Internal
@[expose] public section

noncomputable def siteTilt (α Y : ℝ) : ℝ := α * Y / (1 - α + α * Y)

noncomputable def regularizedExponential (β : ℝ≥0) (u x : ℝ) : ℝ :=
  Real.exp ((β : ℝ) * x) / (1 + (u / 2) * Real.exp ((β : ℝ) * x))

theorem siteTilt_nonneg_le_one {α Y : ℝ} (hα : 0 ≤ α ∧ α ≤ 1) (hY : 0 < Y) :
    0 ≤ siteTilt α Y ∧ siteTilt α Y ≤ 1 := by
  have hD := site_tilt_denominator_pos hα hY
  exact ⟨div_nonneg (mul_nonneg hα.1 hY.le) hD.le,
    (div_le_one hD).2 (by linarith only [hα.2])⟩

theorem measurable_siteTilt_exp (β : ℝ≥0) (α : ℝ) :
    Measurable (fun x : ℝ => siteTilt α (Real.exp ((β : ℝ) * x))) :=
  (measurable_const.mul ((measurable_id.const_mul _).exp)).div
    (measurable_const.add (measurable_const.mul ((measurable_id.const_mul _).exp)))

theorem regularizedExponential_pos_le (β : ℝ≥0) {u : ℝ} (hu : 0 < u) (x : ℝ) :
    0 < regularizedExponential β u x ∧ regularizedExponential β u x ≤ 2 / u := by
  have hY := Real.exp_pos ((β : ℝ) * x)
  have hD : 0 < 1 + (u / 2) * Real.exp ((β : ℝ) * x) := by positivity
  refine ⟨div_pos hY hD, (div_le_iff₀ hD).2 ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hu]
  linarith

theorem measurable_regularizedExponential (β : ℝ≥0) (u : ℝ) :
    Measurable (regularizedExponential β u) :=
  ((measurable_id.const_mul _).exp).div
    (measurable_const.add (measurable_const.mul ((measurable_id.const_mul _).exp)))

theorem integrable_regularizedExponential (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ≥0) {u : ℝ} (hu : 0 < u) : Integrable (regularizedExponential β u) ν := by
  apply Integrable.mono' (integrable_const (2 / u))
    (measurable_regularizedExponential β u).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (regularizedExponential_pos_le β hu x).1]
    exact (regularizedExponential_pos_le β hu x).2

theorem integral_regularizedExponential_pos (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ≥0) {u : ℝ} (hu : 0 < u) : 0 < ∫ x, regularizedExponential β u x ∂ν := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (regularizedExponential_pos_le β hu x).1.le)
    (integrable_regularizedExponential ν β hu)]
  have h : Function.support (regularizedExponential β u) = univ := by
    ext x
    change regularizedExponential β u x ≠ 0 ↔ True
    exact iff_true_intro (regularizedExponential_pos_le β hu x).1.ne'
  simp only [h, measure_univ, zero_lt_one]

theorem regularizedExponential_antitone (β : ℝ≥0) {u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v) (x : ℝ) :
    regularizedExponential β v x ≤ regularizedExponential β u x := by
  apply div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
  nlinarith only [Real.exp_pos ((β : ℝ) * x), huv]

theorem integral_regularizedExponential_tendsto_atTop (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ≥0) (hInfinite : annealedFreeEnergy ν β = ⊤) :
    Tendsto (fun u : ℝ => ∫ x, regularizedExponential β u x ∂ν) (𝓝[>] 0) atTop := by
  let u (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hu (n : ℕ) : 0 < u n := by dsimp [u]; positivity
  have hu_lim : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hseq : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (regularizedExponential β (u n) x) ∂ν)
      atTop (𝓝 (exponentialMoment ν β)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · intro n
      exact (measurable_regularizedExponential β (u n)).ennreal_ofReal.aemeasurable
    · apply Eventually.of_forall
      intro x n m hnm
      apply ENNReal.ofReal_le_ofReal
      apply regularizedExponential_antitone β (hu m)
      dsimp [u]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
    · apply Eventually.of_forall
      intro x
      apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      have ht := (tendsto_const_nhds (x := Real.exp ((β : ℝ) * x))).div
        (tendsto_const_nhds.add ((hu_lim.div_const 2).mul_const (Real.exp ((β : ℝ) * x))))
        (by norm_num : (1 : ℝ) + (0 / 2) * Real.exp ((β : ℝ) * x) ≠ 0)
      change Tendsto (fun n => Real.exp ((β : ℝ) * x) /
        (1 + (u n / 2) * Real.exp ((β : ℝ) * x))) atTop
        (𝓝 (Real.exp ((β : ℝ) * x) / (1 + (0 / 2) * Real.exp ((β : ℝ) * x)))) at ht
      simpa only [regularizedExponential, zero_div, zero_mul, add_zero, div_one] using ht
  have htop : exponentialMoment ν β = ⊤ := ENNReal.log_eq_top_iff.mp hInfinite
  rw [htop] at hseq
  have hreal : Tendsto (fun n => ∫ x, regularizedExponential β (u n) x ∂ν) atTop atTop := by
    apply ENNReal.tendsto_ofReal_nhds_top.mp
    simpa only [ofReal_integral_eq_lintegral_ofReal
      (integrable_regularizedExponential ν β (hu _))
      (Eventually.of_forall fun x => (regularizedExponential_pos_le β (hu _) x).1.le)] using hseq
  apply tendsto_atTop.2
  intro M
  obtain ⟨n, hn⟩ := (hreal.eventually (eventually_ge_atTop M)).exists
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (hu n)).filter_mono nhdsWithin_le_nhds] with v hv hvn
  exact hn.trans (integral_mono (integrable_regularizedExponential ν β (hu n))
    (integrable_regularizedExponential ν β hv) (fun x => regularizedExponential_antitone β hv hvn.le x))

theorem siteTilt_regularized_lower {α u Y : ℝ} (hα : 0 ≤ α ∧ α ≤ 1)
    (hu : 0 < u) (hY : 0 < Y) :
    min α (u / 2) * (Y / (1 + (u / 2) * Y)) ≤ siteTilt α Y := by
  let c := min α (u / 2)
  have hc : 0 ≤ c := le_min hα.1 (by positivity)
  have hcα : c ≤ α := min_le_left _ _
  have hcu : c ≤ u / 2 := min_le_right _ _
  have hD := site_tilt_denominator_pos hα hY
  have hE : 0 < 1 + (u / 2) * Y := by positivity
  rw [← mul_div_assoc, siteTilt, div_le_div_iff₀ hE hD]
  have h1 : c * (1 - α) ≤ α := (mul_le_of_le_one_right hc (by linarith only [hα.1])).trans hcα
  have h2 := mul_le_mul_of_nonneg_right hcu (mul_nonneg hα.1 hY.le)
  nlinarith only [h1, h2, hY]

theorem siteTilt_restricted_upper (β : ℝ≥0) (K : ℝ) {α u x : ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (if x ≤ K ∧ siteTilt α (Real.exp ((β : ℝ) * x)) ≤ u
      then siteTilt α (Real.exp ((β : ℝ) * x)) else 0) ≤
      2 * max (Real.exp ((β : ℝ) * K)) 1 * min α (u / 2) := by
  have hu0 := hu.1
  have hc : 0 ≤ min α (u / 2) := le_min hα.1 (by positivity)
  split_ifs with h
  · by_cases hsmall : α ≤ u / 2
    · rw [min_eq_left hsmall]
      have hD := site_tilt_denominator_pos hα (Real.exp_pos ((β : ℝ) * x))
      have hd : (1 / 2 : ℝ) ≤ 1 - α + α * Real.exp ((β : ℝ) * x) := by
        have hm := mul_nonneg hα.1 (Real.exp_pos ((β : ℝ) * x)).le
        linarith only [hsmall, hu.2, hm]
      have hY : Real.exp ((β : ℝ) * x) ≤ max (Real.exp ((β : ℝ) * K)) 1 :=
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.1 β.coe_nonneg)).trans (le_max_left _ _)
      rw [siteTilt, div_le_iff₀ hD]
      have hm := mul_le_mul_of_nonneg_left hY hα.1
      have hp := mul_nonneg hα.1 (le_trans (by positivity : (0 : ℝ) ≤ 1)
        (le_max_right (Real.exp ((β : ℝ) * K)) 1))
      nlinarith only [hm, hp, hd]
    · rw [min_eq_right (le_of_not_ge hsmall)]
      have hm := mul_le_mul_of_nonneg_right (le_max_right (Real.exp ((β : ℝ) * K)) 1) hu.1.le
      nlinarith only [h.2, hm]
  · positivity

theorem integral_siteTilt_restricted_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ≥0) (K : ℝ) {α u : ℝ} (hα : 0 ≤ α ∧ α ≤ 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (∫ x, if x ≤ K ∧ siteTilt α (Real.exp ((β : ℝ) * x)) ≤ u
        then siteTilt α (Real.exp ((β : ℝ) * x)) else 0 ∂ν) ≤
      (2 * max (Real.exp ((β : ℝ) * K)) 1 /
        (∫ x, regularizedExponential β u x ∂ν)) *
        ∫ x, siteTilt α (Real.exp ((β : ℝ) * x)) ∂ν := by
  have hq := measurable_siteTilt_exp β α
  have hiq : Integrable (fun x => siteTilt α (Real.exp ((β : ℝ) * x))) ν := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) hq.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (siteTilt_nonneg_le_one hα (Real.exp_pos _)).1]
      exact (siteTilt_nonneg_le_one hα (Real.exp_pos _)).2
  have hset : MeasurableSet {x : ℝ | x ≤ K ∧ siteTilt α (Real.exp ((β : ℝ) * x)) ≤ u} :=
    measurableSet_le measurable_id measurable_const |>.inter (measurableSet_le hq measurable_const)
  have hir : Integrable (fun x => if x ≤ K ∧ siteTilt α (Real.exp ((β : ℝ) * x)) ≤ u
      then siteTilt α (Real.exp ((β : ℝ) * x)) else 0) ν := by
    apply Integrable.mono' (integrable_const (1 : ℝ))
      (hq.ite hset measurable_const).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (siteTilt_nonneg_le_one hα (Real.exp_pos _)).1]
      exact (siteTilt_nonneg_le_one hα (Real.exp_pos _)).2
    · simp only [norm_zero, zero_le_one]
  have hupper := integral_mono hir (integrable_const
    (2 * max (Real.exp ((β : ℝ) * K)) 1 * min α (u / 2)))
    (fun x => siteTilt_restricted_upper β K hα hu (x := x))
  rw [integral_const, probReal_univ, one_smul] at hupper
  have hlower := integral_mono ((integrable_regularizedExponential ν β hu.1).const_mul (min α (u / 2)))
    hiq (fun x => siteTilt_regularized_lower hα hu.1 (Real.exp_pos ((β : ℝ) * x)))
  rw [integral_const_mul] at hlower
  have hm := integral_regularizedExponential_pos ν β hu.1
  have hC : 0 ≤ 2 * max (Real.exp ((β : ℝ) * K)) 1 := by positivity
  apply hupper.trans
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  nlinarith only [mul_le_mul_of_nonneg_left hlower hC]

end
end LeanPractice.PathOverlap.Internal
