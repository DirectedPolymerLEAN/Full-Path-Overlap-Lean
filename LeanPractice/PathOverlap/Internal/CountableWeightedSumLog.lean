module

public import LeanPractice.PathOverlap.Internal.CountableWeightedSums
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-! A positive weighted summand controls the negative logarithm of the total. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology ENNReal

universe u

namespace LeanPractice.PathOverlap.Internal

public section

theorem integrable_id_of_second_moment_one (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsecond : (∫ x, x ^ 2 ∂ν) = 1) : Integrable id ν := by
  have hsq : Integrable (fun x : ℝ => x ^ 2) ν :=
    Integrable.of_integral_ne_zero (by rw [hsecond]; exact one_ne_zero)
  have hm : MemLp (id : ℝ → ℝ) 2 ν :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 hsq
  exact hm.integrable one_le_two

theorem abs_log_le_of_pos_mul_le {p y z : ℝ}
    (hp : 0 < p) (hy : 0 < y) (hz : 0 < z) (hle : p * y ≤ z) :
    |Real.log z| ≤ z + |Real.log p| + |Real.log y| := by
  have hlower : Real.log p + Real.log y ≤ Real.log z := by
    rw [← Real.log_mul hp.ne' hy.ne']
    exact Real.log_le_log (mul_pos hp hy) hle
  have hupper : Real.log z ≤ z := by
    linarith only [Real.log_le_sub_one_of_pos hz]
  apply abs_le.2
  constructor
  · linarith only [hlower, hz, neg_abs_le (Real.log p), neg_abs_le (Real.log y)]
  · linarith only [hupper, abs_nonneg (Real.log p), abs_nonneg (Real.log y)]

theorem integrable_log_of_pos_mul_le {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Z Y : Ω → ℝ} {p : ℝ}
    (hp : 0 < p) (hZ : Integrable Z P)
    (hY : Integrable (fun z => Real.log (Y z)) P)
    (hpos : ∀ᵐ z ∂P, 0 < Y z ∧ 0 < Z z ∧ p * Y z ≤ Z z) :
    Integrable (fun z => Real.log (Z z)) P := by
  have hbound : Integrable (fun z => Z z + |Real.log p| + |Real.log (Y z)|) P :=
    (hZ.add (integrable_const |Real.log p|)).add hY.abs
  apply hbound.mono' (Real.measurable_log.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable
  filter_upwards [hpos] with z hz
  exact abs_log_le_of_pos_mul_le hp hz.1 hz.2.1 hz.2.2

theorem integrable_log_normalized_exp (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsecond : (∫ x, x ^ 2 ∂ν) = 1) (β : ℝ) :
    Integrable (fun x : ℝ => Real.log (Real.exp (β * x - cgf id ν β))) ν := by
  have h : Integrable (fun x : ℝ => β * x - cgf id ν β) ν :=
    ((integrable_id_of_second_moment_one ν hsecond).const_mul β).sub
    (integrable_const (cgf id ν β))
  simpa only [Real.log_exp] using h

end
end LeanPractice.PathOverlap.Internal
