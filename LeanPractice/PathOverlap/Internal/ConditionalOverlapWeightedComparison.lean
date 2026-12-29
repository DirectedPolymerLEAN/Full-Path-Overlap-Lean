module

public import LeanPractice.PathOverlap.Internal.ConditionalOverlapWeightedUpper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Compare the weighted disorder bounds and obtain the polynomial tail estimate. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap.Internal
public section

theorem integral_weighted_disorder_deficit_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hX : ∀ k, Integrable (X k) P)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
    {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (m : ℝ) :
    (∫ z, ∑ s : WalkSteps d N,
      weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s *
        (m - pathIntervalDisorderAverage hd (fun k => X k z) i j hi hij hj s) ∂P) =
      m * (∫ z, ∑ s : WalkSteps d N,
        weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s ∂P) -
      (∫ z, ∑ s : WalkSteps d N,
        weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s *
          pathIntervalDisorderAverage hd (fun k => X k z) i j hi hij hj s ∂P) := by
  have hm := fun k => (hX k).aemeasurable
  have hiM := integrable_finsetSum Finset.univ (fun s _ =>
    integrable_weightedPathProbability P hd β X hm i j hi hij hj ha hδ s)
  have hiT := integrable_finsetSum Finset.univ (fun s _ =>
    integrable_weightedPathProbability_mul P hd β X hm i j hi hij hj ha hδ s
      (integrable_pathIntervalDisorderAverage hd P X hX i j hi hij hj s))
  have hpoint (z : Ω) :
      (∑ s : WalkSteps d N,
        weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s *
          (m - pathIntervalDisorderAverage hd (fun k => X k z) i j hi hij hj s)) =
      m * (∑ s : WalkSteps d N,
        weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s) -
      ∑ s : WalkSteps d N,
        weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s *
          pathIntervalDisorderAverage hd (fun k => X k z) i j hi hij hj s := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun s _ => mul_comm _ _)
  simp_rw [hpoint]
  rw [integral_sub (hiM.const_mul m) hiT, integral_const_mul]

theorem conditional_overlap_weighted_comparison {m G K a δ W T e p : ℝ}
    (hG : 0 < G) (hδ : 0 < δ)
    (hlower : m * W - T ≤ (G / 4) * W + K)
    (hupper : T ≤ (m - G / 2) * W + δ ^ (-a) * e)
    (hevent : p ≤ (2 * δ) ^ a * W) :
    p ≤ ((4 / G) * 2 ^ a * K) * δ ^ a + ((4 / G) * 2 ^ a) * e := by
  have hGW : (G / 4) * W ≤ K + δ ^ (-a) * e := by
    linarith only [hlower, hupper]
  have hW : W ≤ (K + δ ^ (-a) * e) / (G / 4) :=
    (le_div_iff₀ (div_pos hG (by norm_num))).2 (by rwa [mul_comm])
  have hE : 0 < (2 * δ) ^ a := Real.rpow_pos_of_pos (mul_pos (by norm_num) hδ) _
  have hpow : δ ^ a * δ ^ (-a) = 1 := by
    rw [← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero]
  calc
    p ≤ (2 * δ) ^ a * W := hevent
    _ ≤ (2 * δ) ^ a * ((K + δ ^ (-a) * e) / (G / 4)) :=
      mul_le_mul_of_nonneg_left hW hE.le
    _ = ((4 / G) * 2 ^ a * K) * δ ^ a + ((4 / G) * 2 ^ a) * e := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hδ.le]
      have hden : G ≠ 0 := hG.ne'
      field_simp
      linear_combination e * hpow

end
end LeanPractice.PathOverlap.Internal
