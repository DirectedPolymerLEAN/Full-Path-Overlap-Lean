module

public import LeanPractice.PathOverlap.Internal.IntervalMeanOverlap
public import LeanPractice.PathOverlap.Internal.MacroscopicIntervalBlocks
public import LeanPractice.PathOverlap.Internal.IntervalDisorderBasics
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Ring

/-! The finite union bound passing from fixed-interval expectations to the
existence of a small-mean-overlap macroscopic interval. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section
universe u

theorem fixed_conditional_overlap_sup_bounds {d : ℕ} {Ω : Type u}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hd : 0 < d) (β : ℝ≥0) {X : (ℕ+ × LatticeSite d) → Ω → ℝ}
    (hm : ∀ k, AEMeasurable (X k) P) (N : ℕ+) (θ : ℝ) (hθ : θ ≤ 1) (δ : ℝ) :
    let p (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val) :=
      ∫ z, smallConditionalOverlapMass hd β (fun k => X k z) i j hi hij hj δ ∂P
    let V := {q : ℝ | ∃ (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val),
      θ * (N.val : ℝ) ≤ ((Finset.Icc i j).card : ℝ) ∧ q = p i j hi hij hj}
    0 ≤ sSup V ∧ sSup V ≤ 1 := by
  intro p V
  have hfin : V.Finite := finite_interval_value_family N.val θ p
  have hne : V.Nonempty := interval_value_family_nonempty N θ hθ p
  constructor
  · obtain ⟨q, hq⟩ := hne
    have hq0 : 0 ≤ q := by
      obtain ⟨i, j, hi, hij, hj, _, rfl⟩ := hq
      exact (integral_fixed_conditional_overlap_mass_bounds hd β hm i j hi hij hj δ).1
    exact hq0.trans (le_csSup hfin.bddAbove hq)
  · apply csSup_le hne
    rintro q ⟨i, j, hi, hij, hj, _, rfl⟩
    exact (integral_fixed_conditional_overlap_mass_bounds hd β hm i j hi hij hj δ).2

theorem measureReal_exists_small_mean_overlap_le {d : ℕ} {Ω : Type u}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hd : 0 < d) (β : ℝ≥0) (hβ : 0 < β)
    {X : (ℕ+ × LatticeSite d) → Ω → ℝ} (hm : ∀ k, AEMeasurable (X k) P)
    (N : ℕ+) {η : ℝ} (hη : 0 < η) {L : ℕ} (hL : 0 < L)
    (hscale : 4 ≤ η * L) (hN : 2 * L ≤ N.val) {δ : ℝ} (hδ : 0 < δ) :
    let p (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val) :=
      ∫ z, smallConditionalOverlapMass hd β (fun k => X k z) i j hi hij hj (4 * L * δ) ∂P
    let V := {q : ℝ | ∃ (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val),
      (1 / (2 * (L : ℝ))) * (N.val : ℝ) ≤ ((Finset.Icc i j).card : ℝ) ∧
      q = p i j hi hij hj}
    P.real {z | ∃ (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val),
      η * (N.val : ℝ) ≤ ((Finset.Icc i j).card : ℝ) ∧
      expectedIntervalOverlap hd β (fun k => X k z) i j hi hij hj ≤ δ} ≤
      (4 * (L : ℝ)) * sSup V := by
  intro p V
  have hKR : (0 : ℝ) < 2 * L := by positivity
  have hθ : 1 / (2 * (L : ℝ)) ≤ 1 :=
    (div_le_one hKR).2 (by exact_mod_cast (show 1 ≤ 2 * L from by omega))
  have hSup0 : 0 ≤ sSup V :=
    (fixed_conditional_overlap_sup_bounds hd β hm N _ hθ (4 * L * δ)).1
  have hfin : V.Finite := finite_interval_value_family N.val (1 / (2 * (L : ℝ))) p
  obtain ⟨B, hcard, hB, hcover⟩ := exists_macroscopic_interval_blocks hη hL hscale hN
  let A (p : ↥B) : Set Ω :=
    {z | expectedIntervalOverlap hd β (fun k => X k z) p.val.1 p.val.2
      (hB p.val p.property).1 (hB p.val p.property).2.1 (hB p.val p.property).2.2.1 ≤
      (2 * (L : ℝ)) * δ}
  have hsub : {z | ∃ (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val),
      η * (N.val : ℝ) ≤ ((Finset.Icc i j).card : ℝ) ∧
      expectedIntervalOverlap hd β (fun k => X k z) i j hi hij hj ≤ δ} ⊆ ⋃ p : ↥B, A p := by
    rintro z ⟨i, j, hi, hij, hj, hlen, hsmall⟩
    obtain ⟨b, hb, hib, hbj⟩ := hcover i j hi hij hj hlen
    refine Set.mem_iUnion.mpr ⟨⟨b, hb⟩, ?_⟩
    have hs : (N.val : ℝ) / (2 * (L : ℝ)) ≤ ((Finset.Icc b.1 b.2).card : ℝ) := by
      simpa only [one_div_mul_eq_div] using (hB b hb).2.2.2
    exact expectedIntervalOverlap_le_of_contained_block hd β (fun k => X k z)
      i j b.1 b.2 hi hij hj (hB b hb).1 (hB b hb).2.1 (hB b hb).2.2.1 hib hbj
      hKR hδ.le hs hsmall
  calc
    _ ≤ P.real (⋃ p : ↥B, A p) := measureReal_mono hsub
    _ ≤ ∑ b : ↥B, P.real (A b) := measureReal_iUnion_fintype_le A
    _ ≤ ∑ _b : ↥B, 2 * sSup V := by
      apply Finset.sum_le_sum
      intro b _
      have hmember : p b.val.1 b.val.2 (hB b.val b.property).1
          (hB b.val b.property).2.1 (hB b.val b.property).2.2.1 ∈ V :=
        ⟨b.val.1, b.val.2, (hB b.val b.property).1, (hB b.val b.property).2.1,
          (hB b.val b.property).2.2.1, (hB b.val b.property).2.2.2, rfl⟩
      have hp := le_csSup hfin.bddAbove hmember
      have hmarkov := measureReal_fixed_mean_overlap_le hd β hβ hm
        b.val.1 b.val.2 (hB b.val b.property).1 (hB b.val b.property).2.1
        (hB b.val b.property).2.2.1 (mul_pos hKR hδ)
      have hthreshold : 2 * ((2 * (L : ℝ)) * δ) = 4 * L * δ := by ring
      simp only [hthreshold] at hmarkov
      exact hmarkov.trans (mul_le_mul_of_nonneg_left hp (by norm_num))
    _ = (B.card : ℝ) * (2 * sSup V) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ ((2 * L : ℕ) : ℝ) * (2 * sSup V) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (mul_nonneg (by norm_num) hSup0)
    _ = (4 * (L : ℝ)) * sSup V := by push_cast; ring

end
end LeanPractice.PathOverlap.Internal
