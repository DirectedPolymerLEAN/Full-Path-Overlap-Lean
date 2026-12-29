module

public import LeanPractice.PathOverlap.Internal.BoundedObservableOneSite
public import LeanPractice.PathOverlap.Internal.ConditionalOverlapWeightedComparison
import Mathlib.Tactic.Ring

/-! Weighted upper and deficit identities for h(omega), retaining original polymer weights. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem weighted_interval_bounded_observable_upper {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
    {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (b : ℝ) :
    (∑ s : WalkSteps d N, weightedPathProbability hd β η i j hi hij hj a δ s *
      pathIntervalDisorderAverage hd (fun k => boundedDisorderObservable (η k)) i j hi hij hj s) ≤
      b * (∑ s : WalkSteps d N, weightedPathProbability hd β η i j hi hij hj a δ s) +
      δ ^ (-a) * (∑ s : WalkSteps d N, polymerPathProbability hd β η N s *
        max (pathIntervalDisorderAverage hd (fun k => boundedDisorderObservable (η k)) i j hi hij hj s - b) 0) := by
  calc
    _ ≤ ∑ s : WalkSteps d N,
        (b * weightedPathProbability hd β η i j hi hij hj a δ s +
          δ ^ (-a) * (polymerPathProbability hd β η N s *
            max (pathIntervalDisorderAverage hd (fun k => boundedDisorderObservable (η k)) i j hi hij hj s - b) 0)) := by
      apply Finset.sum_le_sum
      intro s _
      have hw := conditionalOverlapWeight_pos_le hd β η i j hi hij hj ha hδ s
      have h := mul_le_mul_of_nonneg_left (bounded_weight_value_upper hw.1.le hw.2
        (H := pathIntervalDisorderAverage hd (fun k => boundedDisorderObservable (η k)) i j hi hij hj s) (b := b))
        (polymerPathProbability_pos hd β η s).le
      simpa only [weightedPathProbability, mul_add, mul_left_comm, mul_assoc] using h
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

theorem integral_weighted_interval_bounded_observable_upper {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hX : ∀ k, AEMeasurable (X k) P)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
    {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (b : ℝ) :
    (∫ z, ∑ s : WalkSteps d N,
      weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s *
        pathIntervalDisorderAverage hd (fun k => boundedDisorderObservable (X k z)) i j hi hij hj s ∂P) ≤
      b * (∫ z, ∑ s : WalkSteps d N,
        weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s ∂P) +
      δ ^ (-a) * (∫ z, ∑ s : WalkSteps d N,
        polymerPathProbability hd β (fun k => X k z) N s *
          max (pathIntervalDisorderAverage hd (fun k => boundedDisorderObservable (X k z)) i j hi hij hj s - b) 0 ∂P) := by
  have hm := hX
  have hH (k) : Integrable (fun z => boundedDisorderObservable (X k z)) P :=
    integrable_bounded_disorder_observable P (X k) (hX k)
  have hiM := integrable_finsetSum Finset.univ (fun s _ =>
    integrable_weightedPathProbability P hd β X hm i j hi hij hj ha hδ s)
  have hiT := integrable_finsetSum Finset.univ (fun s _ =>
    integrable_weightedPathProbability_mul P hd β X hm i j hi hij hj ha hδ s
      (integrable_pathIntervalDisorderAverage hd P
        (fun k z => boundedDisorderObservable (X k z)) hH i j hi hij hj s))
  have hiE : Integrable (fun z => ∑ s : WalkSteps d N,
      polymerPathProbability hd β (fun k => X k z) N s *
        max (pathIntervalDisorderAverage hd (fun k => boundedDisorderObservable (X k z)) i j hi hij hj s - b) 0) P := by
    simpa only [sub_zero] using
      integrable_polymer_auxiliary_interval_upper_excess hd P X hX β i j hi hij hj b 0
  have h := integral_mono hiT ((hiM.const_mul b).add (hiE.const_mul (δ ^ (-a))))
    (fun z => weighted_interval_bounded_observable_upper hd β (fun k => X k z) i j hi hij hj ha hδ b)
  simp only [Pi.add_apply] at h
  rw [integral_add (hiM.const_mul b) (hiE.const_mul (δ ^ (-a))),
    integral_const_mul, integral_const_mul] at h
  exact h


theorem integral_weighted_bounded_observable_deficit_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hX : ∀ k, AEMeasurable (X k) P)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
    {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (m : ℝ) :
    (∫ z, ∑ s : WalkSteps d N,
      weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s *
        (m - pathIntervalDisorderAverage hd (fun k => boundedDisorderObservable (X k z)) i j hi hij hj s) ∂P) =
      m * (∫ z, ∑ s : WalkSteps d N,
        weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s ∂P) -
      (∫ z, ∑ s : WalkSteps d N,
        weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s *
          pathIntervalDisorderAverage hd (fun k => boundedDisorderObservable (X k z)) i j hi hij hj s ∂P) := by
  have hm := hX
  have hH (k) : Integrable (fun z => boundedDisorderObservable (X k z)) P :=
    integrable_bounded_disorder_observable P (X k) (hX k)
  have hiM := integrable_finsetSum Finset.univ (fun s _ =>
    integrable_weightedPathProbability P hd β X hm i j hi hij hj ha hδ s)
  have hiT := integrable_finsetSum Finset.univ (fun s _ =>
    integrable_weightedPathProbability_mul P hd β X hm i j hi hij hj ha hδ s
      (integrable_pathIntervalDisorderAverage hd P
        (fun k z => boundedDisorderObservable (X k z)) hH i j hi hij hj s))
  have hpoint (z : Ω) :
      (∑ s : WalkSteps d N,
        weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s *
          (m - pathIntervalDisorderAverage hd (fun k => boundedDisorderObservable (X k z)) i j hi hij hj s)) =
      m * (∑ s : WalkSteps d N,
        weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s) -
      ∑ s : WalkSteps d N,
        weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s *
          pathIntervalDisorderAverage hd (fun k => boundedDisorderObservable (X k z)) i j hi hij hj s := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun s _ => mul_comm _ _)
  simp_rw [hpoint]
  rw [integral_sub (hiM.const_mul m) hiT, integral_const_mul]

end
end LeanPractice.PathOverlap.Internal
