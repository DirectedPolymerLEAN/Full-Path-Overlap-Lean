module

public import LeanPractice.PathOverlap.Internal.AuxiliaryWeightBounds
import Mathlib.Order.Monotone.Odd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Order and increment bounds for the manuscript's bounded disorder observable. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section

@[simp] theorem boundedDisorderObservable_zero : boundedDisorderObservable 0 = 0 := by
  norm_num [boundedDisorderObservable]

@[simp] theorem boundedDisorderObservable_neg (x : ℝ) :
    boundedDisorderObservable (-x) = -boundedDisorderObservable x := by
  simp only [boundedDisorderObservable, abs_neg, neg_div]

theorem strictMono_boundedDisorderObservable : StrictMono boundedDisorderObservable := by
  apply strictMono_of_odd_strictMonoOn_nonneg boundedDisorderObservable_neg
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  change x / (1 + |x|) < y / (1 + |y|)
  rw [abs_of_nonneg hx, abs_of_nonneg hy]
  apply (div_lt_div_iff₀ (by linarith only [hx]) (by linarith only [hy])).2
  nlinarith only [hxy]

theorem boundedDisorderObservable_sub_le_of_nonneg {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    boundedDisorderObservable y - boundedDisorderObservable x ≤ y - x := by
  have hy := hx.trans hxy
  have hx' : 0 < 1 + x := by linarith only [hx]
  have hy' : 0 < 1 + y := by linarith only [hy]
  have he : boundedDisorderObservable y - boundedDisorderObservable x =
      (y - x) / ((1 + x) * (1 + y)) := by
    simp only [boundedDisorderObservable, abs_of_nonneg hx, abs_of_nonneg hy]
    field_simp
    ring
  rw [he]
  apply div_le_self (sub_nonneg.2 hxy)
  nlinarith only [hx, hy, mul_nonneg hx hy]

theorem boundedDisorderObservable_sub_le {x y : ℝ} (hxy : x ≤ y) :
    boundedDisorderObservable y - boundedDisorderObservable x ≤ y - x := by
  by_cases hx : 0 ≤ x
  · exact boundedDisorderObservable_sub_le_of_nonneg hx hxy
  by_cases hy : y ≤ 0
  · have h := boundedDisorderObservable_sub_le_of_nonneg (neg_nonneg.2 hy)
      (neg_le_neg hxy)
    rw [boundedDisorderObservable_neg, boundedDisorderObservable_neg] at h
    linarith only [h]
  · have hy0 : 0 ≤ y := (lt_of_not_ge hy).le
    have hx0 : 0 ≤ -x := (neg_pos.2 (lt_of_not_ge hx)).le
    have h1 := boundedDisorderObservable_sub_le_of_nonneg (x := 0) le_rfl hy0
    have h2 := boundedDisorderObservable_sub_le_of_nonneg (x := 0) le_rfl hx0
    rw [boundedDisorderObservable_zero, sub_zero] at h1
    rw [boundedDisorderObservable_zero, sub_zero, boundedDisorderObservable_neg] at h2
    linarith only [h1, h2]

theorem auxiliary_log_difference_lower_bound
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (τ : ℝ) (hτ : 0 < τ) (hτβ : τ < β.val)
    (t : ℝ) (ht : t ∈ Set.Icc (-τ) τ) (x y : ℝ) (hxy : y < x) :
    (β.val - τ) * (x - y) ≤
        Real.log (auxiliaryNormalizedWeight ν β t x) -
          Real.log (auxiliaryNormalizedWeight ν β t y) ∧
      0 < (β.val - τ) * (x - y) := by
  have hmono := strictMono_boundedDisorderObservable.monotone hxy.le
  have hdiff := boundedDisorderObservable_sub_le hxy.le
  have ht' : |t| ≤ τ := abs_le.2 ht
  have hprod : |t * (boundedDisorderObservable x - boundedDisorderObservable y)| ≤
      τ * (x - y) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hmono)]
    exact mul_le_mul ht' hdiff (sub_nonneg.2 hmono) hτ.le
  constructor
  · rw [log_auxiliaryNormalizedWeight, log_auxiliaryNormalizedWeight]
    have hneg := neg_le_abs (t * (boundedDisorderObservable x - boundedDisorderObservable y))
    nlinarith only [hneg, hprod]
  · exact mul_pos (sub_pos.2 hτβ) (sub_pos.2 hxy)

end
end LeanPractice.PathOverlap.Internal

