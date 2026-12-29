module
public import LeanPractice.PathOverlap.Internal.ConditionalOverlapBounds
import Drafts.PathOverlap.Frozen.LargeDisorderVisits
import Drafts.PathOverlap.Frozen.SmallVisitProbability

/-! Proposition 2.1 from the two public certified Section 2 lemmas. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology
set_option linter.unusedVariables false
universe u
namespace LeanPractice.PathOverlap.Internal
public section
theorem small_conditional_overlap_probability_tendsto_zero : (
∀ (d : ℕ) (hd : 0 < d)
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν),
  ∀ (β : ℝ≥0) (hβ : 0 < β)
    (hInfinite : annealedFreeEnergy ν β = ⊤)
    (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) 1),
  let A (N : ℕ+) (δ : ℝ) (z : Ω) (s : WalkSteps d N.val) : Prop :=
    ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
      η * (N.val : ℝ) ≤ ((b - a + 1 : ℕ) : ℝ) ∧
      conditionalOverlap hd β (fun j => ω j z) a b ha hab hb s ≤ δ
  let p (N : ℕ+) (δ : ℝ) : ℝ :=
    ∫ z, (∑ s : WalkSteps d N.val,
      if A N δ z s then polymerPathProbability hd β (fun j => ω j z) N.val s
      else 0) ∂P
  Tendsto
    (fun δ : ℝ => sSup (Set.range (fun N : ℕ+ => p N δ)))
    (𝓝[>] (0 : ℝ)) (𝓝 0)
) := by
  intro d hd ν hν Ω mΩ P hP ω hIndep hLaw β hβ hInfinite η hη
  let p (N : ℕ+) (δ : ℝ) := ∫ z, LongInterval.smallConditionalOverlapMass hd β (fun j => ω j z) N η δ ∂P
  change Tendsto (fun δ : ℝ => sSup (Set.range (fun N : ℕ+ => p N δ))) (𝓝[>] 0) (𝓝 0)
  have hη0 := hη.1
  have hm (j) := (hLaw j).aemeasurable_fst
  have hfield : AEMeasurable (fun z j => ω j z) P := aemeasurable_pi_iff.2 hm
  have hp (N : ℕ+) (δ : ℝ) : 0 ≤ p N δ ∧ p N δ ≤ 1 :=
    integral_nonneg_le_one
      ((LongInterval.measurable_smallConditionalOverlapMass hd β N η δ).comp_aemeasurable hfield)
      (fun z => smallConditionalOverlapMass_nonneg_le_one hd β (fun j => ω j z) N η δ)
  have hbdd (δ : ℝ) : BddAbove (Set.range (fun N : ℕ+ => p N δ)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact (hp N δ).2
  have hnn (δ : ℝ) : 0 ≤ sSup (Set.range (fun N : ℕ+ => p N δ)) :=
    (hp 1 δ).1.trans (le_csSup (hbdd δ) ⟨(1 : ℕ+), rfl⟩)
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
  apply Metric.tendsto_nhds.2
  intro ε hε
  have ht : 0 < ε * η / 16 := by positivity
  obtain ⟨K, hK⟩ := (hρ.eventually (eventually_lt_nhds ht)).exists
  obtain ⟨εK, hεKlim, hεK⟩ := LeanPractice.PathOverlap.small_visit_probability_disorder_bound
    d hd ν Ω P ω hIndep hLaw β hβ hInfinite K
  have hevent : ∀ᶠ δ in 𝓝[>] (0 : ℝ), εK (2 * δ) < ε * η / 16 :=
    eventually_nhdsGT_zero_mul_left (by norm_num : (0 : ℝ) < 2)
      (hεKlim.eventually (eventually_lt_nhds ht))
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono
    nhdsWithin_le_nhds, hevent] with δ hδ hδ1 he
  have hδ0 : 0 < δ := hδ
  have hu : 2 * δ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hsup : sSup (Set.range (fun N : ℕ+ => p N δ)) ≤ ε / 2 := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨N, rfl⟩
    have hbound := integral_smallConditionalOverlapMass_le hd β hm N η hη.1 hu.1 K (εK (2 * δ))
      (fun k hk => hεK (2 * δ) hu N.val N.property k hk)
    have heq : (2 * δ) / 2 = δ := by ring
    rw [heq] at hbound
    have hρN := le_csSup (hbρ K) (show (∫ z, largeDisorderPathFraction hd (fun j => ω j z) N K ∂P) ∈
      Set.range (fun N : ℕ+ => ∫ z, largeDisorderPathFraction hd (fun j => ω j z) N K ∂P) from ⟨N, rfl⟩)
    have htot := mul_le_mul_of_nonneg_left (add_le_add (hρN.trans hK.le) he.le)
      (show 0 ≤ 2 / η by positivity)
    have hnum : (2 / η) * (ε * η / 16 + ε * η / 16) = ε / 4 := by field_simp; ring
    exact hbound.trans (htot.trans (hnum.le.trans (by linarith only [hε])))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn δ)]
  exact hsup.trans_lt (by linarith only [hε])
end
end LeanPractice.PathOverlap.Internal
