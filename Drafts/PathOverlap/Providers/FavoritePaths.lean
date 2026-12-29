module

public import LeanPractice.PathOverlap.Frozen.Revised.AnnealedFreeEnergy
public import LeanPractice.PathOverlap.Frozen.Revised.PolymerPathProbability
public import LeanPractice.PathOverlap.Frozen.Revised.PathIntervalOverlap
public import LeanPractice.PathOverlap.Frozen.Revised.StrongDisorder
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Measure.Real

import Drafts.PathOverlap.Frozen.FavoritePathEnlargement
import Drafts.PathOverlap.Frozen.StrongDisorderFreeEnergyGap
import LeanPractice.PathOverlap.Internal.ConditionalOverlapWeight
import LeanPractice.PathOverlap.Internal.SmallVisitIntegration
import LeanPractice.PathOverlap.Internal.RareDisorderPaths
import Drafts.PathOverlap.Frozen.LargeDisorderVisits
import Drafts.PathOverlap.Frozen.SmallVisitProbability
import Drafts.PathOverlap.Frozen.FiniteConditionalOverlapPolynomialBound
import Mathlib.Tactic

/-! Section 5. Sampling and enlargement of favorite paths.
The sampling argument follows the manuscript's use of Bates and Chatterjee.
The deterministic step uses the separately proved enlargement theorem.
A Markov estimate for an upper bound on the loss avoids any measurable
selection of minimizing paths. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
namespace LeanPractice.PathOverlap.Internal.Favorites
section
universe u

/- Fixed-interval adaptation of Internal.ConditionalOverlapBounds and
the proof of Proposition 2.1. Only the long interval under consideration is
needed here. Use the two individual Section 2 estimates below. -/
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
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val)
    (hlen : η * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ))
    {u : ℝ} (hu : 0 < u) (s : WalkSteps d N.val) :
    (if conditionalOverlap hd β ω a b ha hab hb s ≤ u / 2 then (1 : ℝ) else 0) ≤
      2 / (η * (N.val : ℝ)) *
        ∑ k : ↥(Finset.Icc (1 : ℕ) N.val),
          if polymerVisitProbability hd β ω k.val
            ⟨(Finset.mem_Icc.mp k.property).1, (Finset.mem_Icc.mp k.property).2⟩
            (walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2) ≤ u then (1 : ℝ) else 0 := by
  let q (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N.val) :=
    polymerVisitProbability hd β ω k hk (walkPositionAt hd s k hk.2)
  have hn : 0 < η * (N.val : ℝ) := mul_pos hη (Nat.cast_pos.mpr N.property)
  split_ifs with hA
  · have hr := hA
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
      simpa only [Fintype.card_coe] using hlen
    have hh := hlen'.trans (hc.trans (mul_le_mul_of_nonneg_left hs (by norm_num)))
    rw [div_mul_eq_mul_div, le_div_iff₀ hn, one_mul]
    exact hh
  · apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro k _
    split_ifs <;> norm_num

theorem smallConditionalOverlapMass_le {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ+) (η : ℝ) (hη : 0 < η)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val)
    (hlen : η * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ))
    {u : ℝ} (hu : 0 < u) (K : ℝ) :
    smallConditionalOverlapMass hd β ω a b ha hab hb (u / 2) ≤ (2 / η) *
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
      have h := mul_le_mul_of_nonneg_left (long_interval_small_overlap_indicator_le hd β ω N η hη a b ha hab hb hlen hu s)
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
    (N : ℕ+) (η : ℝ) (hη : 0 < η)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val)
    (hlen : η * (N.val : ℝ) ≤ ((Finset.Icc a b).card : ℝ)) {u : ℝ} (hu : 0 < u) (K ε : ℝ)
    (hε : ∀ (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N.val),
      (∫ z, sampledSmallVisitMass hd β (fun j => X j z) K u k hk ∂P) ≤ ε) :
    (∫ z, smallConditionalOverlapMass hd β (fun j => X j z) a b ha hab hb (u / 2) ∂P) ≤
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
  have h := integral_mono (integrable_of_zero_le_le_one
    ((measurable_smallConditionalOverlapMass hd β a b ha hab hb (u / 2)).comp_aemeasurable
      (aemeasurable_pi_iff.2 hm))
    (fun z => smallConditionalOverlapMass_bounds hd β (fun j => X j z) a b ha hab hb (u / 2))) hiG
    (fun z => smallConditionalOverlapMass_le hd β (fun j => X j z) N η hη a b ha hab hb hlen hu K)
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


/-- In the infinite case both Section 2 estimates are uniform in the horizon. -/
theorem infinite_interval {d : ℕ} (hd : 0 < d) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ω : (ℕ+ × LatticeSite d) → Ω → ℝ} (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (β : ℝ≥0) (hβ : 0 < β) (hInfinite : annealedFreeEnergy ν β = ⊤)
    (η ε : ℝ) (hη : η ∈ Ioc (0 : ℝ) 1) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ n : ℕ+, ∀ N : ℕ+, n ≤ N →
    ∀ (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val),
      η * (N.val : ℝ) ≤ ((Finset.Icc i j).card : ℝ) →
      (∫ z, smallConditionalOverlapMass hd β (fun k => ω k z) i j hi hij hj δ ∂P) ≤ ε := by
  have hη0 := hη.1
  have hm (j) := (hLaw j).aemeasurable_fst
  have hρ := LeanPractice.PathOverlap.large_disorder_path_fraction_tendsto_zero
    d hd ν Ω P ω hIndep hLaw
  change Tendsto (fun K : ℝ => sSup (Set.range (fun N : ℕ+ =>
    ∫ z, largeDisorderPathFraction hd (fun j => ω j z) N K ∂P))) atTop (𝓝 0) at hρ
  have hbρ (K : ℝ) : BddAbove (Set.range (fun N : ℕ+ =>
      ∫ z, largeDisorderPathFraction hd (fun j => ω j z) N K ∂P)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact (integral_nonneg_le_one (aemeasurable_largeDisorderPathFraction hd hm N K)
      (fun z => ⟨largeDisorderPathFraction_nonneg hd (fun j => ω j z) N K,
        largeDisorderPathFraction_le_one hd (fun j => ω j z) N K⟩)).2
  have ht : 0 < ε * η / 16 := by positivity
  obtain ⟨K, hK⟩ := (hρ.eventually (eventually_lt_nhds ht)).exists
  obtain ⟨εK, hεKlim, hεK⟩ := LeanPractice.PathOverlap.small_visit_probability_disorder_bound
    d hd ν Ω P ω hIndep hLaw β hβ hInfinite K
  have hevent : ∀ᶠ δ in 𝓝[>] (0 : ℝ), εK (2 * δ) < ε * η / 16 :=
    eventually_nhdsGT_zero_mul_left (by norm_num : (0 : ℝ) < 2)
      (hεKlim.eventually (eventually_lt_nhds ht))
  obtain ⟨δ, hδ, hδ1, he⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono
      nhdsWithin_le_nhds).and hevent)).exists
  have hδ0 : 0 < δ := hδ
  have hu : 2 * δ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨δ, hδ0, by linarith, 1, ?_⟩
  intro N _ a b ha hab hb hlen
  have hbound := integral_smallConditionalOverlapMass_le hd β hm N η hη.1 a b ha hab hb hlen hu.1 K (εK (2 * δ))
    (fun k hk => hεK (2 * δ) hu N.val N.property k hk)
  have heq : (2 * δ) / 2 = δ := by ring
  rw [heq] at hbound
  have hρN := le_csSup (hbρ K) (show (∫ z, largeDisorderPathFraction hd (fun j => ω j z) N K ∂P) ∈
    Set.range (fun N : ℕ+ => ∫ z, largeDisorderPathFraction hd (fun j => ω j z) N K ∂P) from ⟨N, rfl⟩)
  have htot := mul_le_mul_of_nonneg_left (add_le_add (hρN.trans hK.le) he.le)
    (show 0 ≤ 2 / η by positivity)
  have hnum : (2 / η) * (ε * η / 16 + ε * η / 16) = ε / 4 := by field_simp; ring
  exact hbound.trans (htot.trans (hnum.le.trans (by linarith only [hε])))

/-- In the finite case choose the threshold first, then use the strict margin
in the limsup bound to obtain a single starting horizon for all long intervals. -/
theorem finite_interval {d : ℕ} (hd : 0 < d) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ω : (ℕ+ × LatticeSite d) → Ω → ℝ} (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun x : ℝ => Real.exp (t * |x|)) ν)
    (θ : AdmissibleTemperature ν)
    (hF : normalizedFreeEnergy hd ν hmean hsecond hexp θ < 0)
    (η ε : ℝ) (hη : η ∈ Ioc (0 : ℝ) 1) (hε : 0 < ε) :
    let β : ℝ≥0 := ⟨θ.val, θ.property.1.le⟩
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ n : ℕ+, ∀ N : ℕ+, n ≤ N →
    ∀ (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val),
      η * (N.val : ℝ) ≤ ((Finset.Icc i j).card : ℝ) →
      (∫ z, smallConditionalOverlapMass hd β (fun k => ω k z) i j hi hij hj δ ∂P) ≤ ε := by
  intro β
  obtain ⟨a, C, ha, h⟩ := LeanPractice.PathOverlap.small_conditional_overlap_probability_polynomial_bound_of_normalized_free_energy_neg
    ν hmean hsecond hexp d hd θ hF
  have ht : Tendsto (fun x : ℝ => C * x ^ a) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have t := ((Real.continuousAt_rpow_const 0 a (.inr ha.1.le)).tendsto.const_mul C).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [Real.zero_rpow ha.1.ne', mul_zero] using t
  obtain ⟨δ, hδ, hδ1, hsmall⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds).and
      (ht.eventually (eventually_lt_nhds hε)))).exists
  let S (N : ℕ+) := {q : ℝ |
    ∃ (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val),
      η * (N.val : ℝ) ≤ ((Finset.Icc i j).card : ℝ) ∧
      q = ∫ z, smallConditionalOverlapMass hd β (fun k => ω k z) i j hi hij hj δ ∂P}
  have hb (N : ℕ+) : ∀ q ∈ S N, q ≤ 1 := by
    rintro _ ⟨i, j, hi, hij, hj, _, rfl⟩
    exact (integral_nonneg_le_one
      ((measurable_smallConditionalOverlapMass hd β i j hi hij hj δ).comp_aemeasurable
        (aemeasurable_pi_iff.2 fun j => (hLaw j).aemeasurable_fst))
      (fun z => smallConditionalOverlapMass_bounds hd β (fun k => ω k z) i j hi hij hj δ)).2
  have hn (N : ℕ+) : (S N).Nonempty := by
    refine ⟨_, 1, N.val, le_rfl, N.property, le_rfl, ?_, rfl⟩
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact mul_le_of_le_one_left (by positivity) hη.2
  have hl : limsup (fun N => sSup (S N)) atTop < ε :=
    lt_of_le_of_lt (h Ω P ω hIndep hLaw η hη δ ⟨hδ, hδ1.le⟩) hsmall
  have hb' : IsBoundedUnder (· ≤ ·) atTop (fun N => sSup (S N)) :=
    by
      refine ⟨1, ?_⟩
      change ∀ᶠ N : ℕ+ in atTop, sSup (S N) ≤ 1
      exact Eventually.of_forall fun N => csSup_le (hn N) (hb N)
  obtain ⟨n, ht'⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hl hb')
  refine ⟨δ, hδ, hδ1, n, ?_⟩
  intro N hN i j hi hij hj hlen
  exact le_trans (le_csSup (show BddAbove (S N) from ⟨1, fun q hq => hb N q hq⟩)
    ⟨i, j, hi, hij, hj, hlen, rfl⟩) (ht' N hN).le

section Lists
variable {A I : Type*} [Fintype A] [Fintype I]

/-- All entries of a list belong to the same subset. -/
theorem list_mass (p : A → ℝ) (J : ℕ) (E : A → Prop) [DecidablePred E] :
    (∑ t : Fin J → A, if ∀ j, E (t j) then ∏ j, p (t j) else 0) =
      (∑ a, if E a then p a else 0) ^ J := by
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.prod_ite_zero (p := fun j => E (t j)) (f := fun j => p (t j))]
  by_cases h : ∀ j, E (t j)
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- The events used for different indices may depend on the same list. -/
theorem list_union (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (J : ℕ)
    (E : I → A → Prop) [∀ i, DecidablePred (E i)] :
    (∑ t : Fin J → A, if ∃ i, ∀ j, E i (t j) then ∏ j, p (t j) else 0) ≤
      ∑ i, (∑ a, if E i a then p a else 0) ^ J := by
  simp_rw [← list_mass]
  rw [Finset.sum_comm (s := (Finset.univ : Finset I))]
  refine Finset.sum_le_sum fun t _ => ?_
  have hn : 0 ≤ ∏ j, p (t j) := Finset.prod_nonneg fun j _ => hp _
  have hz (i : I) (_ : i ∈ Finset.univ) :
      0 ≤ if ∀ j, E i (t j) then ∏ j, p (t j) else 0 := by split <;> first | exact hn | exact le_rfl
  split
  · next h =>
      obtain ⟨i, hi⟩ := h
      simpa only [ite_eq_left hi] using Finset.single_le_sum hz (Finset.mem_univ i)
  · exact Finset.sum_nonneg hz

/-- Select a list minimizing an arbitrary real loss. -/
theorem min_list [Nonempty A] (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hm : ∑ a, p a = 1)
    (J : ℕ) (F : (Fin J → A) → ℝ) :
    ∃ t, (∀ u, F t ≤ F u) ∧
      F t ≤ ∑ u, (∏ j, p (u j)) * F u := by
  obtain ⟨t, _, ht⟩ := Finset.exists_min_image Finset.univ F Finset.univ_nonempty
  have htotal : (∑ u : Fin J → A, ∏ j, p (u j)) = 1 := by
    rw [← Fintype.sum_pow, hm, one_pow]
  refine ⟨t, fun u => ht u (Finset.mem_univ u), ?_⟩
  calc
    F t = (∑ u : Fin J → A, ∏ j, p (u j)) * F t := by rw [htotal, one_mul]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun u hu =>
        mul_le_mul_of_nonneg_left (ht u hu) (Finset.prod_nonneg fun j _ => hp _)
/-- Bound the probability of a missed block for one fixed target, keeping strict
failure on each inclusive interval and one shared list of candidates. -/
theorem fixed_walk {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (s : WalkSteps d N) (J : ℕ) (b : ℝ)
    {I : Type*} [Fintype I] (l r : I → ℕ)
    (hl : ∀ i, 1 ≤ l i) (hlr : ∀ i, l i ≤ r i) (hr : ∀ i, r i ≤ N) :
    let p := polymerPathProbability hd β η N
    let R := fun i t => pathIntervalOverlap hd s t (l i) (r i) (hl i) (hlr i) (hr i)
    (∑ t : Fin J → WalkSteps d N, if ∃ i, ∀ j, R i (t j) < b then ∏ j, p (t j) else 0) ≤
      ∑ i, (∑ a, if R i a < b then p a else 0) ^ J := by
  intro p R
  exact list_union p (fun a => (polymerPathProbability_pos hd β η a).le)
    J (fun i t => R i t < b)

/-- Bound the minimum for a loss already averaged over independently sampled targets.
The selected list is outside the sum over targets. -/
theorem choose_list {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (η : ℕ+ × LatticeSite d → ℝ) (J : ℕ)
    (loss : (Fin J → WalkSteps d N) → WalkSteps d N → ℝ) :
    let p := polymerPathProbability hd β η N
    ∃ t, (∑ s, p s * loss t s) ≤
      ∑ s, p s * ∑ u, (∏ j, p (u j)) * loss u s := by
  intro p
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨t, _, ht⟩ := min_list p
    (fun s => (polymerPathProbability_pos hd β η s).le)
    (sum_polymerPathProbability hd β η N) J (fun u => ∑ s, p s * loss u s)
  refine ⟨t, ht.trans_eq ?_⟩
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro u _
  exact mul_left_comm _ _ _

end Lists

/-- A conditional overlap above twice the threshold gives at least the threshold
as a lower bound for the probability of a hit by one sampled path. -/
theorem one_draw {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (y : ℕ+ × LatticeSite d → ℝ) (s : WalkSteps d N) (b : ℝ) (hb : 0 < b)
    (l r : ℕ) (hl : 1 ≤ l) (hlr : l ≤ r) (hr : r ≤ N)
    (h : 2 * b < conditionalOverlap hd β y l r hl hlr hr s) :
    (∑ t : WalkSteps d N, if pathIntervalOverlap hd s t l r hl hlr hr < b
      then polymerPathProbability hd β y N t else 0) ≤ 1 - b := by
  let p := polymerPathProbability hd β y N
  let R := fun t => pathIntervalOverlap hd s t l r hl hlr hr
  have hR (t) : R t ≤ 1 := by
    unfold R pathIntervalOverlap
    apply (div_le_iff₀ (Nat.cast_pos.mpr
      (Finset.card_pos.mpr (Finset.nonempty_Icc.mpr hlr)))).2
    rw [one_mul]
    apply le_trans (b := ∑ _ : ↥(Finset.Icc l r), (1 : ℝ))
    · apply Finset.sum_le_sum
      intro k _
      split <;> norm_num
    · simp
  have ht : (∑ t, if R t < b then p t else 0) +
      (∑ t, p t * R t) ≤ 1 + b := by
    calc
      _ ≤ ∑ t, p t * (1 + b) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro t _
        have hp : 0 ≤ p t := (polymerPathProbability_pos hd β y t).le
        split
        · next hlt =>
          rw [mul_add, mul_one]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hlt.le hp)
        · rw [zero_add]
          exact mul_le_mul_of_nonneg_left ((hR t).trans (by linarith)) hp
      _ = _ := by rw [← Finset.sum_mul, show ∑ t, p t = 1 from sum_polymerPathProbability hd β y N, one_mul]
  rw [conditionalOverlap_eq_path_average] at h
  change 2 * b < ∑ t, p t * R t at h
  change (∑ t, if R t < b then p t else 0) ≤ 1 - b
  linarith

theorem missed_mass {d N : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (y : ℕ+ × LatticeSite d → ℝ) (J : ℕ) (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1)
    (l r : ℕ) (hl : 1 ≤ l) (hlr : l ≤ r) (hr : r ≤ N) :
    let p := polymerPathProbability hd β y N
    (∑ s, p s * (∑ t, if pathIntervalOverlap hd s t l r hl hlr hr < b then p t else 0) ^ J) ≤
      smallConditionalOverlapMass hd β y l r hl hlr hr (2 * b) + (1 - b) ^ J := by
  intro p
  let m := fun s => ∑ t, if pathIntervalOverlap hd s t l r hl hlr hr < b then p t else 0
  have h0 (s) : 0 ≤ m s := by
    apply Finset.sum_nonneg
    intro t _
    split
    · exact (polymerPathProbability_pos hd β y t).le
    · exact le_rfl
  have h1 (s) : m s ≤ 1 := by
    apply le_trans _ (sum_polymerPathProbability hd β y N).le
    apply Finset.sum_le_sum
    intro t _
    split
    · exact le_rfl
    · exact (polymerPathProbability_pos hd β y t).le
  have hsum : (1 - b) ^ J = ∑ s, p s * (1 - b) ^ J := by
    rw [← Finset.sum_mul, show ∑ s, p s = 1 from sum_polymerPathProbability hd β y N, one_mul]
  change (∑ s, p s * m s ^ J) ≤
    (∑ s, if conditionalOverlap hd β y l r hl hlr hr s ≤ 2 * b then p s else 0) + (1 - b) ^ J
  conv_rhs => rw [hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  have hp : 0 ≤ p s := (polymerPathProbability_pos hd β y s).le
  split
  · exact le_add_of_le_of_nonneg
      (mul_le_of_le_one_right hp ((pow_le_pow_left₀ (h0 s) (h1 s) J).trans_eq (one_pow _)))
      (mul_nonneg hp (pow_nonneg (sub_nonneg.mpr hb1) _))
  · next h =>
    rw [zero_add]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (h0 s) (one_draw hd β y s b hb l r hl hlr hr (lt_of_not_ge h)) J) hp

/-- The same sample list serves all the blocks and all target walks. -/
theorem select_list {d N L : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (y : ℕ+ × LatticeSite d → ℝ) (J : ℕ) (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1)
    (l r : Fin L → ℕ) (hl : ∀ i, 1 ≤ l i) (hlr : ∀ i, l i ≤ r i) (hr : ∀ i, r i ≤ N) :
    let p := polymerPathProbability hd β y N
    let R := fun s i t => pathIntervalOverlap hd s t (l i) (r i) (hl i) (hlr i) (hr i)
    ∃ t : Fin J → WalkSteps d N,
      (∑ s, if ∃ i, ∀ j, R s i (t j) < b then p s else 0) ≤
      ∑ i, (smallConditionalOverlapMass hd β y (l i) (r i) (hl i) (hlr i) (hr i) (2 * b) +
        (1 - b) ^ J) := by
  intro p R
  let loss := fun (t : Fin J → WalkSteps d N) s =>
    if ∃ i, ∀ j, R s i (t j) < b then (1 : ℝ) else 0
  obtain ⟨t, ht⟩ := choose_list hd β y J loss
  refine ⟨t, ?_⟩
  calc
    _ = ∑ s, p s * loss t s := by
      apply Finset.sum_congr rfl
      intro s _
      simp only [loss, mul_ite, mul_one, mul_zero]
    _ ≤ _ := ht
    _ ≤ ∑ s, p s * ∑ i, (∑ u, if R s i u < b then p u else 0) ^ J := by
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (polymerPathProbability_pos hd β y s).le
      simp only [loss, mul_ite, mul_one, mul_zero]
      have h := fixed_walk hd β y s J b l r hl hlr hr
      dsimp only at h
      apply le_trans _ h
      apply Finset.sum_le_sum
      intro u _
      dsimp only [p, R]
      split_ifs <;> exact le_rfl
    _ ≤ _ := by
      conv_lhs => simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun i _ =>
        missed_mass hd β y J b hb hb1 (l i) (r i) (hl i) (hlr i) (hr i)

/-- A disorder event obtained before choosing any particular list. -/
theorem good_event {d N L : ℕ} (hd : 0 < d) (β : ℝ≥0)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ω : (ℕ+ × LatticeSite d) → Ω → ℝ} (hm : ∀ k, AEMeasurable (ω k) P)
    (J : ℕ) (b ε : ℝ) (hb1 : b ≤ 1) (hε : 0 < ε) (hL : 0 < L)
    (l r : Fin L → ℕ) (hl : ∀ i, 1 ≤ l i) (hlr : ∀ i, l i ≤ r i) (hr : ∀ i, r i ≤ N)
    (hJ : (1 - b) ^ J ≤ ε ^ 2 / (2 * L))
    (h : ∀ i, (∫ z, smallConditionalOverlapMass hd β (fun k => ω k z)
      (l i) (r i) (hl i) (hlr i) (hr i) (2 * b) ∂P) ≤ ε ^ 2 / (2 * L)) :
    1 - ε ≤ P.real {z | (∑ i, (smallConditionalOverlapMass hd β (fun k => ω k z)
      (l i) (r i) (hl i) (hlr i) (hr i) (2 * b) + (1 - b) ^ J)) < ε} := by
  let f := fun i z => smallConditionalOverlapMass hd β (fun k => ω k z)
    (l i) (r i) (hl i) (hlr i) (hr i) (2 * b)
  let q := (1 - b) ^ J
  let g := fun z => ∑ i, (f i z + q)
  have hf (i z) : 0 ≤ f i z ∧ f i z ≤ 1 := smallConditionalOverlapMass_bounds hd β
    (fun k => ω k z) (l i) (r i) (hl i) (hlr i) (hr i) (2 * b)
  have hi (i) : Integrable (f i) P :=
    integrable_of_zero_le_le_one
      ((measurable_smallConditionalOverlapMass hd β (l i) (r i) (hl i) (hlr i) (hr i)
        (2 * b)).comp_aemeasurable (aemeasurable_pi_iff.2 hm)) (hf i)
  have hq (i) : Integrable (fun z => f i z + q) P := (hi i).add (integrable_const _)
  have hg : Integrable g P := integrable_finsetSum _ (fun i _ => hq i)
  have h0 : 0 ≤ᵐ[P] g := Eventually.of_forall fun z => Finset.sum_nonneg fun i _ =>
    add_nonneg (hf i z).1 (pow_nonneg (sub_nonneg.mpr hb1) J)
  have he : (∫ z, g z ∂P) ≤ ε ^ 2 := by
    unfold g
    rw [integral_finsetSum _ (fun i _ => hq i)]
    calc
      _ ≤ ∑ _ : Fin L, (ε ^ 2 / (2 * L) + ε ^ 2 / (2 * L)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [integral_add (hi i) (integrable_const _), integral_const, probReal_univ, one_smul]
        exact add_le_add (h i) hJ
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
  have hp := (mul_meas_ge_le_integral_of_nonneg h0 hg ε).trans he
  rw [sq] at hp
  have hb := le_of_mul_le_mul_left hp hε
  have hm' : NullMeasurableSet {z | ε ≤ g z} P :=
    nullMeasurableSet_le aemeasurable_const hg.aemeasurable
  have hc : {z | g z < ε} = {z | ε ≤ g z}ᶜ := by ext; simp
  change 1 - ε ≤ P.real {z | g z < ε}
  rw [hc, measureReal_compl₀ hm', probReal_univ]
  exact sub_le_sub_left hb _

/-- Arithmetic of the two integer endpoints. The left endpoint is excluded. -/
theorem floor_span (L N j : ℕ) (hL : 0 < L) (hN : 2 * L ≤ N)
    (hj : 1 ≤ j) (ht : j ≤ L) :
    (j - 1) * N / L + 1 ≤ j * N / L ∧ j * N / L ≤ N ∧
    N ≤ 2 * L * (j * N / L - (j - 1) * N / L) := by
  let a := (j - 1) * N / L
  let b := j * N / L
  have ha : a * L ≤ (j - 1) * N := Nat.div_mul_le_self _ _
  have hb : j * N < L * (b + 1) := Nat.lt_mul_div_succ _ hL
  have hjN : (j - 1) * N + N = j * N := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hj]
  have hab : a + 1 ≤ b := by
    apply (Nat.le_div_iff_mul_le hL).mpr
    linarith only [ha, hjN, hN]
  have hbN : b ≤ N := calc
    b ≤ L * N / L := Nat.div_le_div_right (Nat.mul_le_mul_right N ht)
    _ = N := by rw [Nat.mul_comm L, Nat.mul_div_cancel N hL]
  refine ⟨hab, hbN, ?_⟩
  change N ≤ 2 * L * (b - a)
  have hp := Nat.sub_add_cancel (Nat.le_of_succ_le hab)
  have hprod := congrArg (fun z => z * L) hp
  linarith only [ha, hb, hjN, hprod, hN]

/-- Find an entire block within any long inclusive integer interval. -/
theorem find_full_block (η : ℝ) (N i k : ℕ)
    (hik : i ≤ k) (hk : k ≤ N)
    (hlong : η * N ≤ ((Finset.Icc i k).card : ℝ))
    (L : ℕ) (hL : 0 < L) (hs : 4 ≤ η * L) (hN : 2 * L ≤ N) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ L ∧ i ≤ (j - 1) * N / L + 1 ∧ j * N / L ≤ k := by
  have hpos : 0 < N := by omega
  have hlen : 4 * N ≤ (Finset.Icc i k).card * L := by
    have hr : (4 : ℝ) * N ≤ ((Finset.Icc i k).card : ℝ) * L := calc
      _ ≤ (η * L) * N := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)
      _ = (η * N) * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlong (Nat.cast_nonneg _)
    exact_mod_cast hr
  have hcard : (Finset.Icc i k).card + i = k + 1 := by rw [Nat.card_Icc]; omega
  have hmul := congrArg (fun z => z * L) hcard
  let t := i * L / N
  have ht : t * N ≤ i * L := Nat.div_mul_le_self _ _
  have ht' : i * L < N * (t + 1) := Nat.lt_mul_div_succ _ hpos
  have hend : (t + 2) * N ≤ k * L := by linarith only [hlen, hmul, ht, hN]
  have hlast : t + 2 ≤ L := Nat.le_of_mul_le_mul_right
    (hend.trans ((Nat.mul_le_mul_right L hk).trans_eq (Nat.mul_comm N L))) hpos
  refine ⟨t + 2, Nat.succ_pos _, hlast, ?_, ?_⟩
  · have hlo : i ≤ (t + 1) * N / L :=
      (Nat.le_div_iff_mul_le hL).mpr (ht'.le.trans_eq (Nat.mul_comm _ _))
    exact Nat.le_succ_of_le hlo
  · exact (Nat.div_le_div_right (c := L) hend).trans_eq (Nat.mul_div_cancel k hL)

/-- Count matching positions by their physical times, with the same horizon. -/
theorem count_mono {d N : ℕ} (hd : 0 < d) (s t : WalkSteps d N)
    (i k a b : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) (hk : k ≤ N)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) (hia : i ≤ a) (hbk : b ≤ k) :
    pathIntervalOverlap hd s t a b ha hab hb * ((Finset.Icc a b).card : ℝ) ≤
      pathIntervalOverlap hd s t i k hi hik hk * ((Finset.Icc i k).card : ℝ) := by
  have h1 : ((Finset.Icc a b).card : ℝ) ≠ 0 := ne_of_gt
    (Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_Icc.mpr hab)))
  have h2 : ((Finset.Icc i k).card : ℝ) ≠ 0 := ne_of_gt
    (Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_Icc.mpr hik)))
  unfold pathIntervalOverlap
  rw [div_mul_cancel₀ _ h1, div_mul_cancel₀ _ h2]
  let e (j : ↥(Finset.Icc a b)) : ↥(Finset.Icc i k) :=
    ⟨j.val, Finset.mem_Icc.mpr ⟨hia.trans (Finset.mem_Icc.mp j.property).1,
      (Finset.mem_Icc.mp j.property).2.trans hbk⟩⟩
  apply Finset.sum_le_sum_of_injOn e
  · intro x _ y _ hxy
    exact Subtype.ext (congrArg (fun j : ↥(Finset.Icc i k) => j.val) hxy)
  · exact Finset.subset_univ _
  · intro j _
    exact le_rfl
  · intro j _ _
    split <;> simp
/-- List a finite family using at most J slots. The unused slots are filled
by a fixed path, which is allowed to repeat. -/
theorem pad_to_size {d N J : ℕ} (hd : 0 < d)
    (D : Finset (WalkSteps d N)) (hD : D.card ≤ J) :
    ∃ f : Fin J → WalkSteps d N, ∀ s ∈ D, ∃ j : Fin J, f j = s := by
  let e := Fintype.equivFin ↥D
  have le : Fintype.card ↥D ≤ J := (Fintype.card_coe D).le.trans hD
  let w : WalkSteps d N := fun _ => (⟨0, hd⟩, true)
  let f : Fin J → WalkSteps d N := fun j =>
    if h : j.val < Fintype.card ↥D then (e.symm ⟨j.val, h⟩).val else w
  refine ⟨f, ?_⟩
  intro s hs
  let z : ↥D := ⟨s, hs⟩
  refine ⟨(e z).castLE le, ?_⟩
  simp only [f, Fin.val_castLE, dite_eq_left (e z).isLt, Fin.eta, Equiv.symm_apply_apply]
  rfl


theorem extension {d N L : ℕ} (hd : 0 < d) (s t : WalkSteps d N)
    (η q : ℝ) (hq : 0 < q) (hL : 0 < L) (hs : 4 ≤ η * L) (hN : 2 * L ≤ N)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ L →
      let a := (j - 1) * N / L + 1
      let c := j * N / L
      ∃ (ha : 1 ≤ a) (hac : a ≤ c) (hc : c ≤ N),
        q ≤ pathIntervalOverlap hd s t a c ha hac hc)
    (i k : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) (hk : k ≤ N)
    (hlong : η * (N : ℝ) ≤ ((Finset.Icc i k).card : ℝ)) :
    q / (2 * L) ≤ pathIntervalOverlap hd s t i k hi hik hk := by
  obtain ⟨j, hj, ht, hlo, hhi⟩ := find_full_block η N i k hik hk hlong L hL hs hN
  obtain ⟨ha, hac, hc, hq'⟩ := h j hj ht
  let a := (j - 1) * N / L + 1
  let c := j * N / L
  have hspan : (N : ℝ) / (2 * L) ≤ ((Finset.Icc a c).card : ℝ) := by
    unfold a c
    rw [Nat.card_Icc, Nat.add_sub_add_right, div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast (floor_span L N j hL hN hj ht).2.2
  apply le_of_mul_le_mul_right _ (show 0 < ((Finset.Icc i k).card : ℝ) from
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_Icc.mpr hik)))
  calc
    _ ≤ q / (2 * L) * N := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Nat.card_Icc]
      exact_mod_cast (show k + 1 - i ≤ N by omega)
    _ = q * (N / (2 * (L : ℝ))) := by ring
    _ ≤ _ := mul_le_mul hq' hspan (by positivity) (hq.le.trans hq')
    _ ≤ _ := count_mono hd s t i k a c hi hik hk ha hac hc hlo hhi

theorem complement {A : Type*} [Fintype A] (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hm : ∑ a, p a = 1) (E F : A → Prop) [DecidablePred E] [DecidablePred F]
    (h : ∀ a, ¬ E a → F a) (ε : ℝ) (he : (∑ a, if E a then p a else 0) ≤ ε) :
    1 - ε ≤ ∑ a, if F a then p a else 0 := by
  apply sub_le_iff_le_add.mpr
  apply le_trans _ (add_le_add le_rfl he)
  rw [← Finset.sum_add_distrib, ← hm]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : E a
  · rw [ite_eq_left ha]
    apply le_add_of_nonneg_left
    split
    · exact hp a
    · exact le_rfl
  · rw [ite_eq_right ha, ite_eq_left (h a ha), add_zero]

end
end LeanPractice.PathOverlap.Internal.Favorites

namespace LeanPractice.PathOverlap.Internal
open Favorites
universe u
public section

theorem exists_favorite_paths : (
∀ (d : ℕ) (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (β : ℝ≥0) (_hβ : 0 < β)
  (_hRegime : annealedFreeEnergy ν β = ⊤ ∨
    (∫ x : ℝ, x ∂ν) = 0 ∧ (∫ x : ℝ, x ^ 2 ∂ν) = 1 ∧
    (∃ t : ℝ, 0 < t ∧ Integrable (fun x : ℝ => Real.exp (t * |x|)) ν) ∧
    ∃ hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν,
      StrongDisorder hd ν β hExp P ω)
  (η ε : ℝ) (_hη : η ∈ Ioo (0 : ℝ) 1) (_hε : ε ∈ Ioo (0 : ℝ) 1),
  ∃ J N₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, N₀ ≤ N →
    1 - ε ≤ P.real {z | ∃ t : Fin J → WalkSteps d N,
      1 - ε ≤ ∑ s : WalkSteps d N,
        if ∃ j : Fin J, ∀ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N),
            η * (N : ℝ) ≤ ((Finset.Icc a b).card : ℝ) →
            δ ≤ pathIntervalOverlap hd s (t j) a b ha hab hb
        then polymerPathProbability hd β (fun p => ω p z) N s else 0}
) := by
  intro d hd ν _ Ω _ P _ ω hIndep hLaw β hβ hRegime η ε hη hε
  let L := ⌈4 / η⌉₊
  have hη0 := hη.1
  have hε0 := hε.1
  have ht : 4 / η ≤ (L : ℝ) := Nat.le_ceil _
  have hL : 0 < L := Nat.cast_pos.mp ((by positivity : (0 : ℝ) < 4 / η).trans_le ht)
  have hs : 4 ≤ η * L := ((div_le_iff₀ hη0).mp ht).trans_eq (mul_comm _ _)
  let ρ := 1 / (2 * (L : ℝ))
  have hρ : ρ ∈ Ioc (0 : ℝ) 1 := by
    have hl : 1 ≤ (L : ℝ) := by exact_mod_cast hL
    exact ⟨by unfold ρ; positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have he : 0 < ε ^ 2 / (2 * L) := by positivity
  have hsmall :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ n : ℕ+, ∀ N : ℕ+, n ≤ N →
      ∀ (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val),
        ρ * (N.val : ℝ) ≤ ((Finset.Icc i j).card : ℝ) →
        (∫ z, smallConditionalOverlapMass hd β (fun k => ω k z) i j hi hij hj δ ∂P) ≤
          ε ^ 2 / (2 * L) := by
    rcases hRegime with h | ⟨hm, hs', hx, hExp, hsd⟩
    · exact infinite_interval hd hIndep hLaw β hβ h ρ _ hρ he
    · let θ : AdmissibleTemperature ν := ⟨β.val, hβ, hExp⟩
      have hF := (LeanPractice.PathOverlap.strong_disorder_iff_normalized_free_energy_neg
        ν hm hs' hx d hd θ Ω P ω hIndep hLaw).mp hsd
      exact finite_interval hd hIndep hLaw hm hs' hx θ hF ρ _ hρ he
  obtain ⟨δ, hδ, hδ1, n, hu⟩ := hsmall

  let b := δ / 2
  have hb : 0 < b := by unfold b; positivity
  have hbhalf : b < 1 / 2 := by unfold b; linarith only [hδ1]
  have hb1 : b ≤ 1 := by linarith only [hbhalf]
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hb1)
    (show 1 - b < 1 by linarith)
  obtain ⟨J₀, hJ⟩ := (hlim.eventually (eventually_lt_nhds he)).exists
  obtain ⟨J, N₁, q, hN₁, hq, henlarge⟩ :=
    LeanPractice.PathOverlap.exists_favorite_path_enlargement L J₀ hL b hb hb1
  refine ⟨J, max n.val N₁, q / (2 * L), by positivity, ?_⟩
  intro N hN
  have hn₀ : n.val ≤ N := (max_le_iff.mp hN).1
  have hN₀ : N₁ ≤ N := (max_le_iff.mp hN).2
  have hN' := hN₁.trans hN₀
  have hpos := n.property.trans_le hn₀
  let l := fun i : Fin L => i.val * N / L + 1
  let r := fun i : Fin L => (i.val + 1) * N / L
  have hl (i) : 1 ≤ l i := Nat.succ_pos _
  have hf (i : Fin L) := floor_span L N (i.val + 1) hL hN' (Nat.succ_pos _) i.isLt
  have hlr (i) : l i ≤ r i := (hf i).1
  have hr (i) : r i ≤ N := (hf i).2.1
  have hi (i) : (∫ z, smallConditionalOverlapMass hd β (fun k => ω k z)
      (l i) (r i) (hl i) (hlr i) (hr i) (2 * b) ∂P) ≤ ε ^ 2 / (2 * L) := by
    rw [show 2 * b = δ by unfold b; ring]
    apply hu (⟨N, hpos⟩ : ℕ+) hn₀
    change 1 / (2 * (L : ℝ)) * N ≤ ((Finset.Icc (l i) (r i)).card : ℝ)
    rw [one_div, inv_mul_eq_div]
    unfold l r
    rw [Nat.card_Icc, Nat.add_sub_add_right, div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast (hf i).2.2
  apply (good_event hd β (fun k => (hLaw k).aemeasurable_fst) J₀ b ε hb1 hε0 hL
    l r hl hlr hr hJ.le hi).trans
  refine measureReal_mono ?_
  intro z hz
  let y := fun k => ω k z
  obtain ⟨t, ht⟩ := select_list hd β y J₀ b hb hb1 l r hl hlr hr
  let D₁ := Finset.univ.image t
  have hcard : D₁.card ≤ J₀ := Finset.card_image_le.trans_eq (by simp)
  obtain ⟨D, _, hD, hgood⟩ := henlarge d hd N hN₀ D₁ hcard
  obtain ⟨v, hv⟩ := pad_to_size hd D hD
  refine ⟨v, ?_⟩
  refine complement (polymerPathProbability hd β y N)
    (fun s => (polymerPathProbability_pos hd β y s).le) (sum_polymerPathProbability hd β y N)
    (fun s => ∃ i, ∀ j, pathIntervalOverlap hd s (t j) (l i) (r i) (hl i) (hlr i) (hr i) < b)
    _ ?_ ε (ht.trans (le_of_lt hz))
  intro s h
  obtain ⟨u, huD, hu'⟩ := hgood s (by
    intro j hj hjL
    let i : Fin L := ⟨j - 1, by omega⟩
    have heq : j = i.val + 1 := by unfold i; simp [Nat.sub_add_cancel hj]
    have hnot : ¬ ∀ a, pathIntervalOverlap hd s (t a) (l i) (r i) (hl i) (hlr i) (hr i) < b :=
      fun h' => h ⟨i, h'⟩
    obtain ⟨a, ha⟩ := not_forall.mp hnot
    refine ⟨t a, Finset.mem_image_of_mem t (Finset.mem_univ a), ?_⟩
    rw [heq]
    exact ⟨hl i, hlr i, hr i, le_of_not_gt ha⟩)
  obtain ⟨a, rfl⟩ := hv u huD
  exact ⟨a, extension hd s (v a) η q hq hL hs hN' hu'⟩

end
end LeanPractice.PathOverlap.Internal
