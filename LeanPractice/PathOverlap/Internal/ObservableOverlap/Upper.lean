module

public import LeanPractice.PathOverlap.Internal.ObservableOverlap.OneSiteIntegrability
public import LeanPractice.PathOverlap.Internal.ConditionalOverlapWeightedComparison
import Mathlib.Tactic.Ring

/-!
# Weighted upper estimate for a general path observable

Adapts the existing BoundedObservableWeightedComparison argument to Borel g.
The Gibbs field remains X. Integrability of g(X) controls the finite interval
average and its positive part; the Gibbs path probability is bounded by one.
No source positive-part convergence assumption is used as an integrability
substitute, and no new model or observable definition is introduced.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
namespace LeanPractice.PathOverlap.Internal.ObservableOverlap
public section

theorem integrable_polymer_interval_observable_upper_excess
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hX : ∀ k, AEMeasurable (X k) P)
    (g : ℝ → ℝ) (hG : ∀ k, Integrable (fun z => g (X k z)) P)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N) (b : ℝ) :
    Integrable (fun z => ∑ s : WalkSteps d N,
      polymerPathProbability hd β (fun k => X k z) N s *
        max (pathIntervalDisorderAverage hd (fun k => g (X k z)) i j hi hij hj s - b) 0) P := by
  apply integrable_finsetSum
  intro s _
  have hH := (integrable_pathIntervalDisorderAverage hd P
    (fun k z => g (X k z)) hG i j hi hij hj s).sub (integrable_const b)
  have hE := hH.sup (integrable_const 0)
  have hp := (measurable_polymerPathProbability hd β (fun k => measurable_pi_apply k) s).comp_aemeasurable
    (aemeasurable_pi_iff.2 hX)
  exact hE.bdd_mul hp.aestronglyMeasurable (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_pos (polymerPathProbability_pos hd β _ s)]
    exact polymerPathProbability_le_one hd β _ s)

theorem weighted_interval_observable_upper {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (g : ℝ → ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
    {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (b : ℝ) :
    (∑ s : WalkSteps d N, weightedPathProbability hd β η i j hi hij hj a δ s *
      pathIntervalDisorderAverage hd (fun k => g (η k)) i j hi hij hj s) ≤
      b * (∑ s : WalkSteps d N, weightedPathProbability hd β η i j hi hij hj a δ s) +
      δ ^ (-a) * (∑ s : WalkSteps d N, polymerPathProbability hd β η N s *
        max (pathIntervalDisorderAverage hd (fun k => g (η k)) i j hi hij hj s - b) 0) := by
  calc
    _ ≤ ∑ s : WalkSteps d N,
        (b * weightedPathProbability hd β η i j hi hij hj a δ s +
          δ ^ (-a) * (polymerPathProbability hd β η N s *
            max (pathIntervalDisorderAverage hd (fun k => g (η k)) i j hi hij hj s - b) 0)) := by
      apply Finset.sum_le_sum
      intro s _
      have hw := conditionalOverlapWeight_pos_le hd β η i j hi hij hj ha hδ s
      have h := mul_le_mul_of_nonneg_left (bounded_weight_value_upper hw.1.le hw.2
        (H := pathIntervalDisorderAverage hd (fun k => g (η k)) i j hi hij hj s) (b := b))
        (polymerPathProbability_pos hd β η s).le
      simpa only [weightedPathProbability, mul_add, mul_left_comm, mul_assoc] using h
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

theorem integral_weighted_interval_observable_upper {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hX : ∀ k, AEMeasurable (X k) P)
    (g : ℝ → ℝ) (hG : ∀ k, Integrable (fun z => g (X k z)) P)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
    {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (b : ℝ) :
    (∫ z, ∑ s : WalkSteps d N,
      weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s *
        pathIntervalDisorderAverage hd (fun k => g (X k z)) i j hi hij hj s ∂P) ≤
      b * (∫ z, ∑ s : WalkSteps d N,
        weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s ∂P) +
      δ ^ (-a) * (∫ z, ∑ s : WalkSteps d N,
        polymerPathProbability hd β (fun k => X k z) N s *
          max (pathIntervalDisorderAverage hd (fun k => g (X k z)) i j hi hij hj s - b) 0 ∂P) := by
  have hm := hX
  have hH (k) : Integrable (fun z => g (X k z)) P :=
    hG k
  have hiM := integrable_finsetSum Finset.univ (fun s _ =>
    integrable_weightedPathProbability P hd β X hm i j hi hij hj ha hδ s)
  have hiT := integrable_finsetSum Finset.univ (fun s _ =>
    integrable_weightedPathProbability_mul P hd β X hm i j hi hij hj ha hδ s
      (integrable_pathIntervalDisorderAverage hd P
        (fun k z => g (X k z)) hH i j hi hij hj s))
  have hiE : Integrable (fun z => ∑ s : WalkSteps d N,
      polymerPathProbability hd β (fun k => X k z) N s *
        max (pathIntervalDisorderAverage hd (fun k => g (X k z)) i j hi hij hj s - b) 0) P := by
    exact integrable_polymer_interval_observable_upper_excess P hd β X hX g hG i j hi hij hj b
  have h := integral_mono hiT ((hiM.const_mul b).add (hiE.const_mul (δ ^ (-a))))
    (fun z => weighted_interval_observable_upper hd β (fun k => X k z) g i j hi hij hj ha hδ b)
  simp only [Pi.add_apply] at h
  rw [integral_add (hiM.const_mul b) (hiE.const_mul (δ ^ (-a))),
    integral_const_mul, integral_const_mul] at h
  exact h


theorem integral_weighted_observable_deficit_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hX : ∀ k, AEMeasurable (X k) P)
    (g : ℝ → ℝ) (hG : ∀ k, Integrable (fun z => g (X k z)) P)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
    {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (m : ℝ) :
    (∫ z, ∑ s : WalkSteps d N,
      weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s *
        (m - pathIntervalDisorderAverage hd (fun k => g (X k z)) i j hi hij hj s) ∂P) =
      m * (∫ z, ∑ s : WalkSteps d N,
        weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s ∂P) -
      (∫ z, ∑ s : WalkSteps d N,
        weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s *
          pathIntervalDisorderAverage hd (fun k => g (X k z)) i j hi hij hj s ∂P) := by
  have hm := hX
  have hH (k) : Integrable (fun z => g (X k z)) P :=
    hG k
  have hiM := integrable_finsetSum Finset.univ (fun s _ =>
    integrable_weightedPathProbability P hd β X hm i j hi hij hj ha hδ s)
  have hiT := integrable_finsetSum Finset.univ (fun s _ =>
    integrable_weightedPathProbability_mul P hd β X hm i j hi hij hj ha hδ s
      (integrable_pathIntervalDisorderAverage hd P
        (fun k z => g (X k z)) hH i j hi hij hj s))
  have hpoint (z : Ω) :
      (∑ s : WalkSteps d N,
        weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s *
          (m - pathIntervalDisorderAverage hd (fun k => g (X k z)) i j hi hij hj s)) =
      m * (∑ s : WalkSteps d N,
        weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s) -
      ∑ s : WalkSteps d N,
        weightedPathProbability hd β (fun k => X k z) i j hi hij hj a δ s *
          pathIntervalDisorderAverage hd (fun k => g (X k z)) i j hi hij hj s := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun s _ => mul_comm _ _)
  simp_rw [hpoint]
  rw [integral_sub (hiM.const_mul m) hiT, integral_const_mul]


end
end LeanPractice.PathOverlap.Internal.ObservableOverlap
