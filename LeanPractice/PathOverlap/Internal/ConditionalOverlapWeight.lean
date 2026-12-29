module

public import LeanPractice.PathOverlap.Internal.FinitePolymerOverlap
public import LeanPractice.PathOverlap.Frozen.Revised.PathIntervalOverlap
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith

/-! Finite conditional overlaps and the literal weight used in Section 4.3. -/

open MeasureTheory Set
open scoped BigOperators Classical NNReal

namespace LeanPractice.PathOverlap.Internal
@[expose] public section

theorem pathIntervalOverlap_nonneg {d N : ℕ} (hd : 0 < d) (s t : WalkSteps d N)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N) :
    0 ≤ pathIntervalOverlap hd s t i j hi hij hj := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num

theorem conditionalOverlap_eq_path_average {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
    (s : WalkSteps d N) :
    conditionalOverlap hd β η i j hi hij hj s =
      ∑ t : WalkSteps d N, polymerPathProbability hd β η N t *
        pathIntervalOverlap hd s t i j hi hij hj := by
  unfold conditionalOverlap pathIntervalOverlap polymerVisitProbability
  simp_rw [← mul_div_assoc, Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> simp_all only [mul_one, mul_zero, eq_comm, not_true_eq_false]

theorem regularized_overlap_weight_pos {a r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) :
    0 < (r + δ) ^ (-a) :=
  Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos hr hδ) _

theorem regularized_overlap_weight_le {a r δ : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hδ : 0 < δ) :
    (r + δ) ^ (-a) ≤ δ ^ (-a) :=
  Real.rpow_le_rpow_of_nonpos hδ (le_add_of_nonneg_left hr) (neg_nonpos.mpr ha)

theorem regularized_overlap_weight_mul_le_one {a r δ : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) (hδ : 0 < δ) :
    (r + δ) ^ (-a) * r ≤ 1 := by
  have hb : 0 < r + δ := add_pos_of_nonneg_of_pos hr.1 hδ
  have hw := (Real.rpow_pos_of_pos hb (-a)).le
  rcases le_total (r + δ) 1 with hb₁ | hb₁
  · calc
      (r + δ) ^ (-a) * r ≤ (r + δ) ^ (-a) * (r + δ) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ.le) hw
      _ = (r + δ) ^ (1 - a) := by
        rw [← Real.rpow_add_one hb.ne']
        congr 1
        ring
      _ ≤ 1 := Real.rpow_le_one hb.le hb₁ (sub_nonneg.mpr ha.2)
  · exact (mul_le_of_le_one_left hr.1
      (Real.rpow_le_one_of_one_le_of_nonpos hb₁ (neg_nonpos.mpr ha.1))).trans hr.2

theorem regularized_overlap_event_bound {a r δ : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hδ : 0 < δ) (hrδ : r ≤ δ) :
    1 ≤ (2 * δ) ^ a * (r + δ) ^ (-a) := by
  have hb : 0 < r + δ := add_pos_of_nonneg_of_pos hr hδ
  calc
    1 = (r + δ) ^ a * (r + δ) ^ (-a) := by
      rw [← Real.rpow_add hb, add_neg_cancel, Real.rpow_zero]
    _ ≤ (2 * δ) ^ a * (r + δ) ^ (-a) :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hb.le (by linarith only [hrδ]) ha)
        (Real.rpow_pos_of_pos hb _).le

noncomputable def conditionalOverlapWeight {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
    (a δ : ℝ) (s : WalkSteps d N) : ℝ :=
  (conditionalOverlap hd β η i j hi hij hj s + δ) ^ (-a)

noncomputable def weightedPathProbability {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
    (a δ : ℝ) (s : WalkSteps d N) : ℝ :=
  polymerPathProbability hd β η N s * conditionalOverlapWeight hd β η i j hi hij hj a δ s

theorem conditionalOverlapWeight_pos_le {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
    {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (s : WalkSteps d N) :
    0 < conditionalOverlapWeight hd β η i j hi hij hj a δ s ∧
      conditionalOverlapWeight hd β η i j hi hij hj a δ s ≤ δ ^ (-a) :=
  ⟨regularized_overlap_weight_pos (conditionalOverlap_nonneg hd β η i j hi hij hj s) hδ,
    regularized_overlap_weight_le ha (conditionalOverlap_nonneg hd β η i j hi hij hj s) hδ⟩

theorem weightedPathProbability_nonneg_le {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
    {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (s : WalkSteps d N) :
    0 ≤ weightedPathProbability hd β η i j hi hij hj a δ s ∧
      weightedPathProbability hd β η i j hi hij hj a δ s ≤ δ ^ (-a) := by
  have hw := conditionalOverlapWeight_pos_le hd β η i j hi hij hj ha hδ s
  exact ⟨mul_nonneg (polymerPathProbability_pos hd β η s).le hw.1.le,
    (mul_le_of_le_one_left hw.1.le (polymerPathProbability_le_one hd β η s)).trans hw.2⟩

theorem measurable_conditionalOverlapWeight {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N) (a δ : ℝ)
    (s : WalkSteps d N) :
    Measurable (fun η : ℕ+ × LatticeSite d → ℝ =>
      conditionalOverlapWeight hd β η i j hi hij hj a δ s) :=
  ((measurable_conditionalOverlap hd β (fun k => measurable_pi_apply k)
    i j hi hij hj s).add_const δ).pow_const (-a)

theorem measurable_weightedPathProbability {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N) (a δ : ℝ)
    (s : WalkSteps d N) :
    Measurable (fun η : ℕ+ × LatticeSite d → ℝ =>
      weightedPathProbability hd β η i j hi hij hj a δ s) :=
  (measurable_polymerPathProbability hd β (fun k => measurable_pi_apply k) s).mul
    (measurable_conditionalOverlapWeight hd β i j hi hij hj a δ s)

theorem integrable_weightedPathProbability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hm : ∀ k, AEMeasurable (X k) P)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
    {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (s : WalkSteps d N) :
    Integrable (fun z => weightedPathProbability hd β (fun k => X k z)
      i j hi hij hj a δ s) P := by
  refine (integrable_const (δ ^ (-a))).mono'
    ((measurable_weightedPathProbability hd β i j hi hij hj a δ s).comp_aemeasurable
      (aemeasurable_pi_iff.2 hm)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg
      (weightedPathProbability_nonneg_le hd β (fun k => X k z) i j hi hij hj ha hδ s).1]
    exact (weightedPathProbability_nonneg_le hd β (fun k => X k z) i j hi hij hj ha hδ s).2

theorem integrable_weightedPathProbability_mul {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (X : (ℕ+ × LatticeSite d) → Ω → ℝ) (hm : ∀ k, AEMeasurable (X k) P)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
    {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (s : WalkSteps d N)
    {g : Ω → ℝ} (hg : Integrable g P) :
    Integrable (fun z => weightedPathProbability hd β (fun k => X k z)
      i j hi hij hj a δ s * g z) P := by
  refine hg.bdd_mul (c := δ ^ (-a))
    ((measurable_weightedPathProbability hd β i j hi hij hj a δ s).comp_aemeasurable
      (aemeasurable_pi_iff.2 hm)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg
      (weightedPathProbability_nonneg_le hd β (fun k => X k z) i j hi hij hj ha hδ s).1]
    exact (weightedPathProbability_nonneg_le hd β (fun k => X k z) i j hi hij hj ha hδ s).2

noncomputable def smallConditionalOverlapMass {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
    (δ : ℝ) : ℝ :=
  ∑ s : WalkSteps d N,
    if conditionalOverlap hd β η i j hi hij hj s ≤ δ
    then polymerPathProbability hd β η N s else 0

theorem smallConditionalOverlapMass_bounds {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
    (δ : ℝ) :
    0 ≤ smallConditionalOverlapMass hd β η i j hi hij hj δ ∧
      smallConditionalOverlapMass hd β η i j hi hij hj δ ≤ 1 := by
  constructor
  · apply Finset.sum_nonneg
    intro s _
    split_ifs
    · exact (polymerPathProbability_pos hd β η s).le
    · exact le_rfl
  · rw [← sum_polymerPathProbability hd β η N]
    apply Finset.sum_le_sum
    intro s _
    split_ifs
    · exact le_rfl
    · exact (polymerPathProbability_pos hd β η s).le

theorem measurable_smallConditionalOverlapMass {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N) (δ : ℝ) :
    Measurable (fun η : ℕ+ × LatticeSite d → ℝ =>
      smallConditionalOverlapMass hd β η i j hi hij hj δ) := by
  apply Finset.measurable_sum
  intro s _
  exact (measurable_polymerPathProbability hd β (fun k => measurable_pi_apply k) s).ite
    (measurableSet_le (measurable_conditionalOverlap hd β (fun k => measurable_pi_apply k)
      i j hi hij hj s) measurable_const) measurable_const

theorem smallConditionalOverlapMass_le_weight {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
    {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) :
    smallConditionalOverlapMass hd β η i j hi hij hj δ ≤
      (2 * δ) ^ a * ∑ s : WalkSteps d N,
        weightedPathProbability hd β η i j hi hij hj a δ s := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  have hp := (polymerPathProbability_pos hd β η s).le
  have hw := (weightedPathProbability_nonneg_le hd β η i j hi hij hj ha hδ s).1
  by_cases h : conditionalOverlap hd β η i j hi hij hj s ≤ δ
  · rw [ite_eq_left h]
    have he := regularized_overlap_event_bound ha
      (conditionalOverlap_nonneg hd β η i j hi hij hj s) hδ h
    calc
      polymerPathProbability hd β η N s = polymerPathProbability hd β η N s * 1 :=
        (mul_one _).symm
      _ ≤ polymerPathProbability hd β η N s *
          ((2 * δ) ^ a * conditionalOverlapWeight hd β η i j hi hij hj a δ s) :=
        mul_le_mul_of_nonneg_left he hp
      _ = _ := by unfold weightedPathProbability; ring
  · rw [ite_eq_right h]
    exact mul_nonneg (Real.rpow_pos_of_pos (mul_pos (by norm_num) hδ) _).le hw

theorem weighted_conditionalOverlap_sum_le_one {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
    {a δ : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hδ : 0 < δ) :
    (∑ s : WalkSteps d N, weightedPathProbability hd β η i j hi hij hj a δ s *
      conditionalOverlap hd β η i j hi hij hj s) ≤ 1 := by
  rw [← sum_polymerPathProbability hd β η N]
  apply Finset.sum_le_sum
  intro s _
  rw [weightedPathProbability, mul_assoc]
  exact mul_le_of_le_one_right (polymerPathProbability_pos hd β η s).le
    (regularized_overlap_weight_mul_le_one ha
      ⟨conditionalOverlap_nonneg hd β η i j hi hij hj s,
        conditionalOverlap_le_one hd β η i j hi hij hj s⟩ hδ)

end
end LeanPractice.PathOverlap.Internal
