module

public import LeanPractice.PathOverlap.Internal.ConditionalOverlapWeight
public import LeanPractice.PathOverlap.Internal.IntervalDisorderBasics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The weighted upper bound, with an explicit error for each individual interval. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem bounded_weight_value_upper {w M H b : ℝ} (hw : 0 ≤ w) (hM : w ≤ M) :
    w * H ≤ b * w + M * max (H - b) 0 := by
  calc
    w * H = b * w + w * (H - b) := by ring
    _ ≤ b * w + w * max (H - b) 0 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _) hw)
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hM (le_max_right _ _))

theorem weighted_interval_disorder_upper {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
    {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (b : ℝ) :
    (∑ s : WalkSteps d N, weightedPathProbability hd β η i j hi hij hj a δ s *
      pathIntervalDisorderAverage hd η i j hi hij hj s) ≤
      b * (∑ s : WalkSteps d N, weightedPathProbability hd β η i j hi hij hj a δ s) +
      δ ^ (-a) * (∑ s : WalkSteps d N, polymerPathProbability hd β η N s *
        max (pathIntervalDisorderAverage hd η i j hi hij hj s - b) 0) := by
  calc
    _ ≤ ∑ s : WalkSteps d N,
        (b * weightedPathProbability hd β η i j hi hij hj a δ s +
          δ ^ (-a) * (polymerPathProbability hd β η N s *
            max (pathIntervalDisorderAverage hd η i j hi hij hj s - b) 0)) := by
      apply Finset.sum_le_sum
      intro s _
      have hw := conditionalOverlapWeight_pos_le hd β η i j hi hij hj ha hδ s
      have h := mul_le_mul_of_nonneg_left (bounded_weight_value_upper hw.1.le hw.2
        (H := pathIntervalDisorderAverage hd η i j hi hij hj s) (b := b))
        (polymerPathProbability_pos hd β η s).le
      simpa only [weightedPathProbability, mul_add, mul_left_comm, mul_assoc] using h
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

theorem integral_weighted_interval_disorder_upper {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hX : ∀ k, Integrable (X k) P)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
    {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (b : ℝ) :
    (∫ z, ∑ s : WalkSteps d N,
      weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s *
        pathIntervalDisorderAverage hd (fun k => X k z) i j hi hij hj s ∂P) ≤
      b * (∫ z, ∑ s : WalkSteps d N,
        weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s ∂P) +
      δ ^ (-a) * (∫ z, ∑ s : WalkSteps d N,
        polymerPathProbability hd β (fun k => X k z) N s *
          max (pathIntervalDisorderAverage hd (fun k => X k z) i j hi hij hj s - b) 0 ∂P) := by
  have hm := fun k => (hX k).aemeasurable
  have hiM := integrable_finsetSum Finset.univ (fun s _ =>
    integrable_weightedPathProbability P hd β X hm i j hi hij hj ha hδ s)
  have hiT := integrable_finsetSum Finset.univ (fun s _ =>
    integrable_weightedPathProbability_mul P hd β X hm i j hi hij hj ha hδ s
      (integrable_pathIntervalDisorderAverage hd P X hX i j hi hij hj s))
  have hiE : Integrable (fun z => ∑ s : WalkSteps d N,
      polymerPathProbability hd β (fun k => X k z) N s *
        max (pathIntervalDisorderAverage hd (fun k => X k z) i j hi hij hj s - b) 0) P := by
    simpa only [sub_zero] using
      integrable_polymer_interval_upper_excess hd P X hX β i j hi hij hj b 0
  have h := integral_mono hiT ((hiM.const_mul b).add (hiE.const_mul (δ ^ (-a))))
    (fun z => weighted_interval_disorder_upper hd β (fun k => X k z) i j hi hij hj ha hδ b)
  simp only [Pi.add_apply] at h
  rw [integral_add (hiM.const_mul b) (hiE.const_mul (δ ^ (-a))),
    integral_const_mul, integral_const_mul] at h
  exact h

end
end LeanPractice.PathOverlap.Internal
