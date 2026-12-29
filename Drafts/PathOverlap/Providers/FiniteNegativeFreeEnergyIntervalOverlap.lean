module

public import LeanPractice.PathOverlap.InfiniteFreeEnergies
public import LeanPractice.PathOverlap.RevisedDefinitions
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPractice.PathOverlap.Internal.MeanOverlapUnionBound
public import LeanPractice.PathOverlap.Internal.NonnegativeLimsup
public import Drafts.PathOverlap.Frozen.FiniteConditionalOverlapPolynomialBound
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap.Internal
public section

set_option linter.unusedVariables false in
theorem negative_normalized_free_energy_interval_overlap_probability_tendsto_zero : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ t : ℝ, 0 < t ∧
    Integrable (fun x : ℝ => Real.exp (t * |x|)) ν)
  (d : ℕ) (hd : 0 < d)
  (β : AdmissibleTemperature ν)
  (hF : normalizedFreeEnergy hd ν hmean hsecond hexp β < 0)
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P)
  (hLaw : ∀ k, IdentDistrib (ω k) id P ν)
  (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) 1),
  let β₀ : ℝ≥0 := ⟨β.val, le_of_lt β.property.1⟩
  let q (N : ℕ+) (δ : ℝ) : ℝ :=
    P.real {z | ∃ (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val),
      η * (N.val : ℝ) ≤ ((Finset.Icc i j).card : ℝ) ∧
      expectedIntervalOverlap (N := N.val) hd β₀ (fun k => ω k z)
        i j hi hij hj ≤ δ}
  Tendsto
    (fun δ : ℝ => limsup (fun N : ℕ+ => q N δ) atTop)
    (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))
) := by
  intro ν _ hmean hsecond hexp d hd β hF Ω _ P _ ω hIndep hLaw η hη b0 q
  obtain ⟨a, C, ha, hpoly⟩ :=
    LeanPractice.PathOverlap.small_conditional_overlap_probability_polynomial_bound_of_normalized_free_energy_neg
      ν hmean hsecond hexp d hd β hF
  obtain ⟨L, hL, hscale⟩ := exists_interval_block_scale hη.1
  let θ : ℝ := 1 / (2 * (L : ℝ))
  let K : ℝ := 4 * L
  have hK : 0 < K := by dsimp only [K]; positivity
  have hθ : θ ∈ Ioc (0 : ℝ) 1 := by
    have h2L : (0 : ℝ) < 2 * L := by positivity
    refine ⟨one_div_pos.mpr h2L, (div_le_one h2L).2 ?_⟩
    exact_mod_cast (show 1 ≤ 2 * L from by omega)
  have hm (k) := (hLaw k).aemeasurable_fst
  let S (N : ℕ+) (δ : ℝ) := sSup {v : ℝ |
    ∃ (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N.val),
      θ * (N.val : ℝ) ≤ ((Finset.Icc i j).card : ℝ) ∧
      v = ∫ z, smallConditionalOverlapMass hd b0 (fun k => ω k z)
        i j hi hij hj (K * δ) ∂P}
  have hS (N : ℕ+) (δ : ℝ) : 0 ≤ S N δ ∧ S N δ ≤ 1 :=
    fixed_conditional_overlap_sup_bounds hd b0 hm N θ hθ.2 (K * δ)
  have hq (N : ℕ+) (δ : ℝ) : 0 ≤ q N δ ∧ q N δ ≤ 1 :=
    ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  have hnonneg (δ : ℝ) : 0 ≤ limsup (fun N : ℕ+ => q N δ) atTop :=
    le_limsup_of_frequently_le (Frequently.of_forall (fun N => (hq N δ).1))
      (isBoundedUnder_of_eventually_le (Eventually.of_forall (fun N => (hq N δ).2)))
  have hupper (δ : ℝ) (hδ : 0 < δ) (hsmall : K * δ ≤ 1) :
      limsup (fun N : ℕ+ => q N δ) atTop ≤ K * (C * (K * δ) ^ a) := by
    have hbound : limsup (fun N : ℕ+ => S N δ) atTop ≤ C * (K * δ) ^ a :=
      hpoly Ω P ω hIndep hLaw θ hθ (K * δ) ⟨mul_pos hK hδ, hsmall⟩
    have he : ∀ᶠ N : ℕ+ in atTop, q N δ ≤ K * S N δ := by
      filter_upwards [eventually_ge_atTop (⟨2 * L, by omega⟩ : ℕ+)] with N hN
      exact measureReal_exists_small_mean_overlap_le hd b0 β.property.1 hm N hη.1 hL hscale hN hδ
    exact (limsup_le_const_mul_limsup hK.le (fun N => (hq N δ).1)
      (fun N => hS N δ) he).trans (mul_le_mul_of_nonneg_left hbound hK.le)
  have hscaled : Tendsto (fun δ : ℝ => K * δ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      (tendsto_id : Tendsto (fun δ : ℝ => δ) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).mono_left
        nhdsWithin_le_nhds
    simpa only [mul_zero] using ((tendsto_const_nhds (x := K)).mul hid)
  have hpow : Tendsto (fun δ : ℝ => (K * δ) ^ a) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [Real.zero_rpow (ne_of_gt ha.1), Function.comp_def] using
      ((Real.continuousAt_rpow_const 0 a (Or.inr ha.1.le)).tendsto.comp hscaled)
  have hlimit : Tendsto (fun δ : ℝ => K * (C * (K * δ) ^ a))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := K)).mul
      ((tendsto_const_nhds (x := C)).mul hpow)
  apply squeeze_zero' (Eventually.of_forall hnonneg) _ hlimit
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), K * δ ≤ 1 :=
    (hscaled.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))).mono
      (fun _ h => h.le)
  filter_upwards [self_mem_nhdsWithin, hsmall] with δ hδ hδsmall
  exact hupper δ hδ hδsmall

end
end LeanPractice.PathOverlap.Internal
