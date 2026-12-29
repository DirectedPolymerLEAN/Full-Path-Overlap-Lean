module
public import LeanPractice.PathOverlap.Internal.SmallExpectedIntervalEvent
import Drafts.PathOverlap.Frozen.SmallConditionalOverlap
import Mathlib.Order.LiminfLimsup

/-! The infinite-annealed branch of Theorem 1.2(1)(a). -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology
set_option linter.unusedVariables false
universe u
namespace LeanPractice.PathOverlap.Internal
public section
theorem infinite_annealed_interval_overlap_probability_tendsto_zero : (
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
  let q (N : ℕ+) (δ : ℝ) : ℝ :=
    P.real {z | ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
      η * (N.val : ℝ) ≤ ((b - a + 1 : ℕ) : ℝ) ∧
      expectedIntervalOverlap (N := N.val) hd β (fun j => ω j z)
        a b ha hab hb ≤ δ}
  Tendsto
    (fun δ : ℝ => Filter.limsup (fun N : ℕ+ => q N δ) atTop)
    (𝓝[>] (0 : ℝ)) (𝓝 0)
) := by
  intro d hd ν hν Ω mΩ P hP ω hIndep hLaw β hβ hInfinite η hη
  let q (N : ℕ+) (δ : ℝ) :=
    P.real {z | (fun j => ω j z) ∈ smallExpectedIntervalOverlapEvent hd β N η δ}
  let p (N : ℕ+) (δ : ℝ) := ∫ z, LongInterval.smallConditionalOverlapMass hd β (fun j => ω j z) N η δ ∂P
  change Tendsto (fun δ : ℝ => Filter.limsup (fun N : ℕ+ => q N δ) atTop) (𝓝[>] 0) (𝓝 0)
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
  have hq (N : ℕ+) (δ : ℝ) : 0 ≤ q N δ ∧ q N δ ≤ 1 :=
    ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  have hbq (δ : ℝ) : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ+ => q N δ) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall (fun N => (hq N δ).2))
  have hnn (δ : ℝ) : 0 ≤ Filter.limsup (fun N : ℕ+ => q N δ) atTop :=
    le_limsup_of_frequently_le (Frequently.of_forall (fun N => (hq N δ).1)) (hbq δ)
  have hlimit := LeanPractice.PathOverlap.small_conditional_overlap_probability_tendsto_zero
    d hd ν Ω P ω hIndep hLaw β hβ hInfinite η hη
  change Tendsto (fun δ : ℝ => sSup (Set.range (fun N : ℕ+ => p N δ))) (𝓝[>] 0) (𝓝 0) at hlimit
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hevent : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      sSup (Set.range (fun N : ℕ+ => p N (2 * δ))) < ε / 4 :=
    eventually_nhdsGT_zero_mul_left (by norm_num : (0 : ℝ) < 2)
      (hlimit.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < ε / 4)))
  filter_upwards [self_mem_nhdsWithin, hevent] with δ hδ he
  have hupper : Filter.limsup (fun N : ℕ+ => q N δ) atTop ≤
      2 * sSup (Set.range (fun N : ℕ+ => p N (2 * δ))) := by
    apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop (fun N => (hq N δ).1))
    apply Eventually.of_forall
    intro N
    exact (measureReal_smallExpectedIntervalOverlapEvent_le hd β hβ hm N η hη hδ).trans
      (mul_le_mul_of_nonneg_left (le_csSup (hbdd (2 * δ)) ⟨N, rfl⟩) (by norm_num))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn δ)]
  exact hupper.trans_lt (by linarith only [he, hε])
end
end LeanPractice.PathOverlap.Internal
