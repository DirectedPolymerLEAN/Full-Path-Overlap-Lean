module

public import LeanPractice.PathOverlap.Internal.ConditionalOverlapWeight
import Drafts.PathOverlap.Frozen.AveragingConditionalOverlap
import LeanPractice.PathOverlap.Internal.FiniteProbabilityBounds
import LeanPractice.PathOverlap.Internal.SmallVisitIntegration
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Containment and the integrated Markov comparison for one fixed time interval.
All visit probabilities use the full horizon N. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section
universe u

theorem expectedIntervalOverlap_mul_card_mono {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (ω : ℕ+ × LatticeSite d → ℝ) (i j a b : ℕ)
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (hia : i ≤ a) (hbj : b ≤ j) :
    expectedIntervalOverlap hd β ω a b ha hab hb * ((Finset.Icc a b).card : ℝ) ≤
      expectedIntervalOverlap hd β ω i j hi hij hj * ((Finset.Icc i j).card : ℝ) := by
  have hA : ((Finset.Icc a b).card : ℝ) ≠ 0 := ne_of_gt
    (Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_Icc.mpr hab)))
  have hI : ((Finset.Icc i j).card : ℝ) ≠ 0 := ne_of_gt
    (Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_Icc.mpr hij)))
  unfold expectedIntervalOverlap
  rw [div_mul_cancel₀ _ hA, div_mul_cancel₀ _ hI]
  let e (k : ↥(Finset.Icc a b)) : ↥(Finset.Icc i j) :=
    ⟨k.val, Finset.mem_Icc.mpr ⟨hia.trans (Finset.mem_Icc.mp k.property).1,
      (Finset.mem_Icc.mp k.property).2.trans hbj⟩⟩
  apply Finset.sum_le_sum_of_injOn e
  · intro x _ y _ hxy
    exact Subtype.ext (congrArg (fun k : ↥(Finset.Icc i j) => k.val) hxy)
  · exact Finset.subset_univ _
  · intro k _
    exact le_rfl
  · intro k _ _
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem expectedIntervalOverlap_le_of_contained_block {d N : ℕ} (hd : 0 < d)
    (β : ℝ≥0) (ω : ℕ+ × LatticeSite d → ℝ) (i j a b : ℕ)
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (hia : i ≤ a) (hbj : b ≤ j)
    {K δ : ℝ} (hK : 0 < K) (hδ : 0 ≤ δ)
    (hsize : (N : ℝ) / K ≤ ((Finset.Icc a b).card : ℝ))
    (hsmall : expectedIntervalOverlap hd β ω i j hi hij hj ≤ δ) :
    expectedIntervalOverlap hd β ω a b ha hab hb ≤ K * δ := by
  have hNR : (0 : ℝ) < N := by
    exact_mod_cast (Nat.zero_lt_one.trans_le hi).trans_le (hij.trans hj)
  have hlen : ((Finset.Icc i j).card : ℝ) ≤ N := by
    exact_mod_cast (show (Finset.Icc i j).card ≤ N from by rw [Nat.card_Icc]; omega)
  have hproduct : expectedIntervalOverlap hd β ω a b ha hab hb *
      ((Finset.Icc a b).card : ℝ) ≤ δ * N :=
    (expectedIntervalOverlap_mul_card_mono hd β ω i j a b hi hij hj ha hab hb hia hbj).trans
      ((mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hlen hδ))
  have hsize' : (N : ℝ) ≤ ((Finset.Icc a b).card : ℝ) * K := (div_le_iff₀ hK).mp hsize
  apply (mul_le_mul_iff_right₀ hNR).mp
  calc
    (N : ℝ) * expectedIntervalOverlap hd β ω a b ha hab hb ≤
        (((Finset.Icc a b).card : ℝ) * K) * expectedIntervalOverlap hd β ω a b ha hab hb :=
      mul_le_mul_of_nonneg_right hsize' (expectedIntervalOverlap_nonneg hd β ω a b ha hab hb)
    _ = K * (expectedIntervalOverlap hd β ω a b ha hab hb * ((Finset.Icc a b).card : ℝ)) := by ring
    _ ≤ K * (δ * N) := mul_le_mul_of_nonneg_left hproduct hK.le
    _ = (N : ℝ) * (K * δ) := by ring

theorem integral_fixed_conditional_overlap_mass_bounds {d N : ℕ} {Ω : Type u}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hd : 0 < d) (β : ℝ≥0) {X : (ℕ+ × LatticeSite d) → Ω → ℝ}
    (hm : ∀ k, AEMeasurable (X k) P)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N) (δ : ℝ) :
    0 ≤ (∫ z, smallConditionalOverlapMass hd β (fun k => X k z) i j hi hij hj δ ∂P) ∧
      (∫ z, smallConditionalOverlapMass hd β (fun k => X k z) i j hi hij hj δ ∂P) ≤ 1 := by
  have hmeas := (measurable_smallConditionalOverlapMass hd β i j hi hij hj δ).comp_aemeasurable
    (aemeasurable_pi_iff.2 hm)
  have hb (z : Ω) := smallConditionalOverlapMass_bounds hd β (fun k => X k z) i j hi hij hj δ
  have hiM := integrable_of_zero_le_le_one hmeas hb
  refine ⟨integral_nonneg (fun z => (hb z).1), ?_⟩
  simpa only [integral_const, probReal_univ, one_smul, Function.comp_def] using
    integral_mono hiM (integrable_const (1 : ℝ)) (fun z => (hb z).2)

theorem measureReal_fixed_mean_overlap_le {d N : ℕ} {Ω : Type u}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hd : 0 < d) (β : ℝ≥0) (hβ : 0 < β)
    {X : (ℕ+ × LatticeSite d) → Ω → ℝ} (hm : ∀ k, AEMeasurable (X k) P)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N)
    {δ : ℝ} (hδ : 0 < δ) :
    P.real {z | expectedIntervalOverlap hd β (fun k => X k z) i j hi hij hj ≤ δ} ≤
      2 * ∫ z, smallConditionalOverlapMass hd β (fun k => X k z) i j hi hij hj (2 * δ) ∂P := by
  let A := {z | expectedIntervalOverlap hd β (fun k => X k z) i j hi hij hj ≤ δ}
  have hmeas := (measurable_expectedIntervalOverlap hd β (fun k => measurable_pi_apply k)
    i j hi hij hj).comp_aemeasurable (aemeasurable_pi_iff.2 hm)
  have hA : NullMeasurableSet A P := nullMeasurableSet_le hmeas aemeasurable_const
  have hiA : Integrable (A.indicator (fun _ : Ω => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator₀ hA
  have hiM := integrable_of_zero_le_le_one
    ((measurable_smallConditionalOverlapMass hd β i j hi hij hj (2 * δ)).comp_aemeasurable
      (aemeasurable_pi_iff.2 hm))
    (fun z => smallConditionalOverlapMass_bounds hd β (fun k => X k z) i j hi hij hj (2 * δ))
  have he : (∫ z, A.indicator (fun _ : Ω => (1 : ℝ)) z ∂P) = P.real A := by
    rw [integral_indicator₀ hA, setIntegral_const, smul_eq_mul, mul_one]
  change P.real A ≤ _
  rw [← he, ← integral_const_mul]
  apply integral_mono hiA (hiM.const_mul 2)
  intro z
  change (if z ∈ A then (1 : ℝ) else 0) ≤ _
  by_cases hz : z ∈ A
  · rw [ite_eq_left hz]
    have hN : 0 < N := (Nat.zero_lt_one.trans_le hi).trans_le (hij.trans hj)
    have hmean : (∑ s : WalkSteps d N, polymerPathProbability hd β (fun k => X k z) N s *
        conditionalOverlap hd β (fun k => X k z) i j hi hij hj s) ≤ δ :=
      (LeanPractice.PathOverlap.expectedIntervalOverlap_eq_sum_polymerPathProbability_mul_conditionalOverlap
        d hd β hβ (fun k => X k z) N hN i j hi hij hj).symm.trans_le hz
    exact one_le_two_mul_mass_le_two_mean_bound _ _
      (fun s => (polymerPathProbability_pos hd β (fun k => X k z) s).le)
      (sum_polymerPathProbability hd β (fun k => X k z) N)
      (fun s => conditionalOverlap_nonneg hd β (fun k => X k z) i j hi hij hj s)
      δ hδ hmean
  · rw [ite_eq_right hz]
    exact mul_nonneg (by norm_num)
      (smallConditionalOverlapMass_bounds hd β (fun k => X k z) i j hi hij hj (2 * δ)).1

end
end LeanPractice.PathOverlap.Internal
