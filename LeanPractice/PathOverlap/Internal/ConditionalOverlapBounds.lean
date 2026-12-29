module

public import LeanPractice.PathOverlap.Internal.SmallVisitIntegration
public import LeanPractice.PathOverlap.Internal.RareDisorderPaths
import Mathlib.Tactic.NormNum

/-! Counting small visit probabilities on a selected long interval. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology

namespace LeanPractice.PathOverlap.Internal
@[expose] public section
universe u

noncomputable def LongInterval.smallConditionalOverlapMass {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ+) (η δ : ℝ) : ℝ :=
  ∑ s : WalkSteps d N.val,
    if ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
      η * (N.val : ℝ) ≤ ((b - a + 1 : ℕ) : ℝ) ∧
      conditionalOverlap hd β ω a b ha hab hb s ≤ δ
    then polymerPathProbability hd β ω N.val s else 0

theorem smallConditionalOverlapMass_nonneg_le_one {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ+) (η δ : ℝ) :
    0 ≤ LongInterval.smallConditionalOverlapMass hd β ω N η δ ∧ LongInterval.smallConditionalOverlapMass hd β ω N η δ ≤ 1 := by
  constructor
  · apply Finset.sum_nonneg
    intro s _
    split_ifs
    · exact (polymerPathProbability_pos hd β ω s).le
    · rfl
  · rw [← sum_polymerPathProbability hd β ω N.val]
    apply Finset.sum_le_sum
    intro s _
    split_ifs
    · rfl
    · exact (polymerPathProbability_pos hd β ω s).le

theorem measurableSet_smallConditionalOverlap {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (N : ℕ+) (η δ : ℝ) (s : WalkSteps d N.val) :
    MeasurableSet {ω : ℕ+ × LatticeSite d → ℝ |
      ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
        η * (N.val : ℝ) ≤ ((b - a + 1 : ℕ) : ℝ) ∧
        conditionalOverlap hd β ω a b ha hab hb s ≤ δ} := by
  apply Measurable.setOf
  apply Measurable.exists
  intro a
  apply Measurable.exists
  intro b
  apply Measurable.exists
  intro ha
  apply Measurable.exists
  intro hab
  apply Measurable.exists
  intro hb
  apply measurableSet_setOfPred.mp
  exact (MeasurableSet.const _).inter (measurableSet_le
    (measurable_conditionalOverlap hd β (fun j => measurable_pi_apply j) a b ha hab hb s)
    measurable_const)

theorem LongInterval.measurable_smallConditionalOverlapMass {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (N : ℕ+) (η δ : ℝ) :
    Measurable (fun ω : ℕ+ × LatticeSite d → ℝ => LongInterval.smallConditionalOverlapMass hd β ω N η δ) := by
  apply Finset.measurable_sum
  intro s _
  exact (measurable_polymerPathProbability hd β (fun j => measurable_pi_apply j) s).ite
    (measurableSet_smallConditionalOverlap hd β N η δ s) measurable_const

theorem integrable_smallConditionalOverlapMass {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    {X : (ℕ+ × LatticeSite d) → Ω → ℝ} (hm : ∀ j, AEMeasurable (X j) P)
    (N : ℕ+) (η δ : ℝ) : Integrable (fun z => LongInterval.smallConditionalOverlapMass hd β (fun j => X j z) N η δ) P :=
  integrable_of_zero_le_le_one
    ((LongInterval.measurable_smallConditionalOverlapMass hd β N η δ).comp_aemeasurable (aemeasurable_pi_iff.2 hm))
    (fun z => smallConditionalOverlapMass_nonneg_le_one hd β (fun j => X j z) N η δ)

theorem finite_card_le_two_mul_small_count {ι : Type*} [Fintype ι] [Nonempty ι]
    (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) {u : ℝ} (hu : 0 < u)
    (hmean : (∑ i, r i) / (Fintype.card ι : ℝ) ≤ u / 2) :
    (Fintype.card ι : ℝ) ≤ 2 * ∑ i, if r i ≤ u then (1 : ℝ) else 0 := by
  let c := ∑ i, if r i ≤ u then (1 : ℝ) else 0
  have hcomp : (∑ i, if r i ≤ u then (0 : ℝ) else 1) = (Fintype.card ι : ℝ) - c := by
    calc
      _ = ∑ i, (1 - (if r i ≤ u then (1 : ℝ) else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> ring
      _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, c]
  have hhigh : u * ((Fintype.card ι : ℝ) - c) ≤ ∑ i, r i := by
    rw [← hcomp, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    split_ifs with h
    · simpa only [mul_zero] using hr i
    · simpa only [mul_one] using (le_of_not_ge h)
  have hc : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm := (div_le_iff₀ hc).mp hmean
  change (Fintype.card ι : ℝ) ≤ 2 * c
  nlinarith only [hhigh, hm, hu]

theorem long_interval_small_overlap_indicator_le {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ+) (η : ℝ) (hη : 0 < η)
    {u : ℝ} (hu : 0 < u) (s : WalkSteps d N.val) :
    (if ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
      η * (N.val : ℝ) ≤ ((b - a + 1 : ℕ) : ℝ) ∧
      conditionalOverlap hd β ω a b ha hab hb s ≤ u / 2 then (1 : ℝ) else 0) ≤
      2 / (η * (N.val : ℝ)) *
        ∑ k : ↥(Finset.Icc (1 : ℕ) N.val),
          if polymerVisitProbability hd β ω k.val
            ⟨(Finset.mem_Icc.mp k.property).1, (Finset.mem_Icc.mp k.property).2⟩
            (walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2) ≤ u then (1 : ℝ) else 0 := by
  let q (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N.val) :=
    polymerVisitProbability hd β ω k hk (walkPositionAt hd s k hk.2)
  have hn : 0 < η * (N.val : ℝ) := mul_pos hη (Nat.cast_pos.mpr N.property)
  split_ifs with hA
  · obtain ⟨a, b, ha, hab, hb, hlen, hr⟩ := hA
    let : Nonempty ↥(Finset.Icc a b) := (Finset.nonempty_Icc.mpr hab).to_subtype
    let r (k : ↥(Finset.Icc a b)) :=
      q k.val ⟨ha.trans (Finset.mem_Icc.mp k.property).1, (Finset.mem_Icc.mp k.property).2.trans hb⟩
    have hmean : (∑ k, r k) / (Fintype.card ↥(Finset.Icc a b) : ℝ) ≤ u / 2 := by
      simpa only [conditionalOverlap, Fintype.card_coe, r, q] using hr
    have hc := finite_card_le_two_mul_small_count r
      (fun k => polymerVisitProbability_nonneg hd β ω _ _ _) hu hmean
    let e (k : ↥(Finset.Icc a b)) : ↥(Finset.Icc (1 : ℕ) N.val) :=
      ⟨k.val, Finset.mem_Icc.mpr ⟨ha.trans (Finset.mem_Icc.mp k.property).1,
        (Finset.mem_Icc.mp k.property).2.trans hb⟩⟩
    have hs : (∑ k : ↥(Finset.Icc a b), if r k ≤ u then (1 : ℝ) else 0) ≤
        ∑ k : ↥(Finset.Icc (1 : ℕ) N.val), if q k.val
          ⟨(Finset.mem_Icc.mp k.property).1, (Finset.mem_Icc.mp k.property).2⟩ ≤ u then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum_of_injOn e
      · intro k _ l _ h
        exact Subtype.ext (congrArg (fun t : ↥(Finset.Icc (1 : ℕ) N.val) => t.val) h)
      · exact Finset.subset_univ _
      · intro k _
        exact le_rfl
      · intro k _ _
        split_ifs <;> norm_num
    have hlen' : η * (N.val : ℝ) ≤ (Fintype.card ↥(Finset.Icc a b) : ℝ) := by
      simpa only [Fintype.card_coe, Nat.card_Icc,
        show b + 1 - a = b - a + 1 by omega] using hlen
    have hh := hlen'.trans (hc.trans (mul_le_mul_of_nonneg_left hs (by norm_num)))
    rw [div_mul_eq_mul_div, le_div_iff₀ hn, one_mul]
    exact hh
  · apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro k _
    split_ifs <;> norm_num

theorem smallConditionalOverlapMass_le {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ+) (η : ℝ) (hη : 0 < η)
    {u : ℝ} (hu : 0 < u) (K : ℝ) :
    LongInterval.smallConditionalOverlapMass hd β ω N η (u / 2) ≤ (2 / η) *
      (largeDisorderPathFraction hd ω N K +
        (∑ k : ↥(Finset.Icc (1 : ℕ) N.val), sampledSmallVisitMass hd β ω K u k.val
          ⟨(Finset.mem_Icc.mp k.property).1, (Finset.mem_Icc.mp k.property).2⟩) / (N.val : ℝ)) := by
  let p (s : WalkSteps d N.val) := polymerPathProbability hd β ω N.val s
  let f (s : WalkSteps d N.val) (k : ↥(Finset.Icc (1 : ℕ) N.val)) :=
    if polymerVisitProbability hd β ω k.val
      ⟨(Finset.mem_Icc.mp k.property).1, (Finset.mem_Icc.mp k.property).2⟩
      (walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2) ≤ u then (1 : ℝ) else 0
  let g (s : WalkSteps d N.val) (k : ↥(Finset.Icc (1 : ℕ) N.val)) :=
    if ω ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
        walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2) ≤ K ∧
      polymerVisitProbability hd β ω k.val
        ⟨(Finset.mem_Icc.mp k.property).1, (Finset.mem_Icc.mp k.property).2⟩
        (walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2) ≤ u then (1 : ℝ) else 0
  have hsplit (s : WalkSteps d N.val) : (∑ k, f s k) ≤ pathDisorderExceedanceCount hd ω s K + ∑ k, g s k := by
    rw [pathDisorderExceedanceCount, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    let v := polymerVisitProbability hd β ω k.val
      ⟨(Finset.mem_Icc.mp k.property).1, (Finset.mem_Icc.mp k.property).2⟩
      (walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2)
    let w := ω ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
      (Finset.mem_Icc.mp k.property).1⟩ : ℕ+), walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2)
    change (if v ≤ u then (1 : ℝ) else 0) ≤ (if K < w then (1 : ℝ) else 0) +
      (if w ≤ K ∧ v ≤ u then (1 : ℝ) else 0)
    by_cases hv : v ≤ u
    · by_cases hw : w ≤ K
      · simp only [hv, hw, not_lt.mpr hw, and_self, ite_true, ite_false, zero_add, le_refl]
      · simp only [hv, hw, lt_of_not_ge hw, false_and, ite_true, ite_false, add_zero, le_refl]
    · simp only [hv, and_false, ite_false, add_zero]
      split_ifs <;> norm_num
  have hmax (s : WalkSteps d N.val) : pathDisorderExceedanceCount hd ω s K ≤
      (N.val : ℝ) * largeDisorderPathFraction hd ω N K := by
    let : NeZero d := ⟨hd.ne'⟩
    have h := Finset.le_sup' (fun s : WalkSteps d N.val => pathDisorderExceedanceCount hd ω s K / (N.val : ℝ))
      (Finset.mem_univ s)
    exact (div_le_iff₀ (Nat.cast_pos.mpr N.property)).mp h |>.trans_eq (mul_comm _ _)
  have hg : (∑ s : WalkSteps d N.val, p s * ∑ k, g s k) =
      ∑ k : ↥(Finset.Icc (1 : ℕ) N.val), sampledSmallVisitMass hd β ω K u k.val
        ⟨(Finset.mem_Icc.mp k.property).1, (Finset.mem_Icc.mp k.property).2⟩ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro s _
    dsimp [g, sampledSmallVisitMass, p]
    split_ifs <;> simp only [mul_one, mul_zero]
  calc
    _ ≤ ∑ s : WalkSteps d N.val, p s * (2 / (η * (N.val : ℝ)) * ∑ k, f s k) := by
      apply Finset.sum_le_sum
      intro s _
      have h := mul_le_mul_of_nonneg_left (long_interval_small_overlap_indicator_le hd β ω N η hη hu s)
        (polymerPathProbability_pos hd β ω s).le
      change (if _ then _ else _) ≤ _
      split_ifs at h ⊢ <;> simpa only [mul_one, mul_zero, p, f] using h
    _ = (2 / (η * (N.val : ℝ))) * ∑ s : WalkSteps d N.val, p s * ∑ k, f s k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ ≤ (2 / (η * (N.val : ℝ))) * ∑ s : WalkSteps d N.val,
        p s * ((N.val : ℝ) * largeDisorderPathFraction hd ω N K + ∑ k, g s k) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left ((hsplit s).trans (add_le_add (hmax s) le_rfl))
        (polymerPathProbability_pos hd β ω s).le
    _ = _ := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_polymerPathProbability, one_mul, hg]
      field_simp

theorem integral_smallConditionalOverlapMass_le {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    {X : (ℕ+ × LatticeSite d) → Ω → ℝ} (hm : ∀ j, AEMeasurable (X j) P)
    (N : ℕ+) (η : ℝ) (hη : 0 < η) {u : ℝ} (hu : 0 < u) (K ε : ℝ)
    (hε : ∀ (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N.val),
      (∫ z, sampledSmallVisitMass hd β (fun j => X j z) K u k hk ∂P) ≤ ε) :
    (∫ z, LongInterval.smallConditionalOverlapMass hd β (fun j => X j z) N η (u / 2) ∂P) ≤
      (2 / η) * ((∫ z, largeDisorderPathFraction hd (fun j => X j z) N K ∂P) + ε) := by
  let M (k : ↥(Finset.Icc (1 : ℕ) N.val)) (z : Ω) :=
    sampledSmallVisitMass hd β (fun j => X j z) K u k.val
      ⟨(Finset.mem_Icc.mp k.property).1, (Finset.mem_Icc.mp k.property).2⟩
  have hiM (k : ↥(Finset.Icc (1 : ℕ) N.val)) : Integrable (M k) P :=
    integrable_sampledSmallVisitMass hd β hm K u _ _
  have hiρ := integrable_largeDisorderPathFraction hd hm N K
  have hiS : Integrable (fun z => ∑ k, M k z) P := integrable_finsetSum _ (fun k _ => hiM k)
  have hiG : Integrable (fun z => (2 / η) *
      (largeDisorderPathFraction hd (fun j => X j z) N K + (∑ k, M k z) / (N.val : ℝ))) P :=
    (hiρ.add (hiS.div_const _)).const_mul _
  have h := integral_mono (integrable_smallConditionalOverlapMass hd β hm N η (u / 2)) hiG
    (fun z => smallConditionalOverlapMass_le hd β (fun j => X j z) N η hη hu K)
  rw [integral_const_mul, integral_add hiρ (hiS.div_const _), integral_div,
    integral_finsetSum _ (fun k _ => hiM k)] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add le_rfl
  apply (div_le_iff₀ (Nat.cast_pos.mpr N.property)).2
  calc
    (∑ k, ∫ z, M k z ∂P) ≤ ∑ _k : ↥(Finset.Icc (1 : ℕ) N.val), ε :=
      Finset.sum_le_sum (fun k _ => hε k.val _)
    _ = ε * (N.val : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]

theorem integral_nonneg_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hm : AEMeasurable f P) (hb : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    0 ≤ ∫ z, f z ∂P ∧ (∫ z, f z ∂P) ≤ 1 := by
  refine ⟨integral_nonneg (fun z => (hb z).1), ?_⟩
  have h := integral_mono (integrable_of_zero_le_le_one hm hb) (integrable_const (1 : ℝ))
    (fun z => (hb z).2)
  rwa [integral_const, probReal_univ, one_smul] at h

end
end LeanPractice.PathOverlap.Internal
