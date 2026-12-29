module

public import LeanPractice.PathOverlap.Internal.OneVariableCompactEstimate

/-! Proof of the exact approved general-law one-variable estimate. -/

open MeasureTheory Set
open scoped Classical

namespace LeanPractice.PathOverlap.Internal
public section

theorem oneVariable_weighted_disorder_bound : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hβ : 0 < β)
  (hExp : Integrable (fun x : ℝ => Real.exp (β * x)) ν),
  let Y : ℝ → ℝ := fun x => Real.exp (β * x)
  ∀ (g : ℝ → ℝ) (hg : Measurable g)
    (hInt : Integrable (fun x : ℝ => (1 + Y x) * |g x|) ν),
  let m : ℝ := (∫ x, Y x * g x ∂ν) / (∫ x, Y x ∂ν)
  ∀ (ε : ℝ) (hε : 0 < ε),
  ∃ a₀ ∈ Ioo (0 : ℝ) 1, ∃ K : ℝ,
  ∀ (a : ℝ) (ha : a ∈ Icc (0 : ℝ) a₀)
    (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
    (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1),
  let V : ℝ → ℝ := fun x =>
    Y x / ((1 - α + α * Y x) ^ (1 - a) * (1 - c + c * Y x) ^ a)
  let Q : ℝ → ℝ := fun x => α * Y x / (1 - α + α * Y x)
  (∫ x, V x * (m - g x) ∂ν) ≤
    ε * (∫ x, V x ∂ν) + K * (∫ x, V x * Q x ∂ν)
) :=
by
  intro ν _ β _hβ hExp
  dsimp only
  intro g hg hInt
  intro ε hε
  let m : ℝ := (∫ x, Real.exp (β * x) * g x ∂ν) / (∫ x, Real.exp (β * x) ∂ν)
  let EV (p : OneVariableParameters) : ℝ :=
    ∫ x, oneVariableWeight p.1 p.2.1 p.2.2 (Real.exp (β * x)) ∂ν
  let EG (p : OneVariableParameters) : ℝ :=
    ∫ x, oneVariableWeight p.1 p.2.1 p.2.2 (Real.exp (β * x)) * g x ∂ν
  let D (p : OneVariableParameters) : ℝ :=
    ∫ x, oneVariableWeight p.1 p.2.1 p.2.2 (Real.exp (β * x)) *
      oneVariableVisit p.2.1 (Real.exp (β * x)) ∂ν
  have hEV : Continuous EV := continuous_integral_oneVariableWeight ν hExp
  have hEG : Continuous EG := continuous_integral_oneVariableWeight_mul ν hg hInt
  have hD : Continuous D := continuous_integral_oneVariableWeight_visit ν hExp
  have hEVpos (p : OneVariableParameters) : 0 < EV p :=
    integral_oneVariableWeight_pos ν hExp p
  have hDnonneg (p : OneVariableParameters) : 0 ≤ D p := by
    apply integral_nonneg
    intro x
    exact mul_nonneg
      (oneVariableWeight_pos p.2.1.property p.2.2.property (Real.exp_pos _)).le
      (oneVariableVisit_bounds p.2.1.property (Real.exp_pos _)).1
  have hR : Continuous (fun p => EG p / EV p) :=
    hEG.div hEV (fun p => (hEVpos p).ne')
  have hzero (c : Icc (0 : ℝ) 1) :
      EG (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩, c) /
        EV (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩, c) = m := by
    simp only [EG, EV, oneVariableWeight, zero_mul, sub_zero, add_zero,
      Real.rpow_one, Real.rpow_zero, one_mul, mul_one, div_one, m]
  obtain ⟨a₀, ha₀, hsmall⟩ := oneVariable_small_parameters hR m hzero hε
  have hA : Continuous (fun p => m * EV p - EG p) :=
    (continuous_const.mul hEV).sub hEG
  obtain ⟨K, hK, hlarge⟩ := oneVariable_compact_ratio_bound hA hD ha₀
    (fun p hp => integral_oneVariableWeight_visit_pos ν hExp p (ha₀.1.trans_le hp))
  refine ⟨a₀, ha₀, K, ?_⟩
  intro a ha α hα c hc
  let p : OneVariableParameters :=
    (⟨a, ha.1, ha.2.trans ha₀.2.le⟩, ⟨α, hα⟩, ⟨c, hc⟩)
  have hVint := integrable_oneVariableWeight ν hExp p.1.property p.2.1.property p.2.2.property
  have hVGint := integrable_oneVariableWeight_mul ν hg hInt
    p.1.property p.2.1.property p.2.2.property
  have hnum : (∫ x, oneVariableWeight p.1 p.2.1 p.2.2 (Real.exp (β * x)) *
      (m - g x) ∂ν) = m * EV p - EG p := by
    simp_rw [mul_sub]
    rw [integral_sub (hVint.mul_const m) hVGint, integral_mul_const, mul_comm]
  change (∫ x, oneVariableWeight p.1 p.2.1 p.2.2 (Real.exp (β * x)) *
    (m - g x) ∂ν) ≤ ε * EV p + K * D p
  rw [hnum]
  rcases le_total α a₀ with hαsmall | hαlarge
  · have hclose := hsmall p ha.2 hαsmall
    have hle : m - EG p / EV p ≤ ε := (abs_le.mp hclose).2
    have hmul := mul_le_mul_of_nonneg_right hle (hEVpos p).le
    rw [sub_mul, div_mul_cancel₀ _ (hEVpos p).ne'] at hmul
    exact hmul.trans (le_add_of_nonneg_right (mul_nonneg hK (hDnonneg p)))
  · exact (hlarge p hαlarge).trans
      (le_add_of_nonneg_left (mul_nonneg hε.le (hEVpos p).le))

end
end LeanPractice.PathOverlap.Internal
