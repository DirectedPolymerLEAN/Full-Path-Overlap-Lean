module
public import LeanPractice.PathOverlap.InfiniteFreeEnergies
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Topology.Order.LeftRightNhds
import Drafts.PathOverlap.Frozen.NormalizedFreeEnergyDerivative
import LeanPractice.PathOverlap.Internal.FiniteResponseCoordinates
import LeanPractice.PathOverlap.Internal.ExpectedOverlapBounds
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
set_option linter.unusedVariables false
universe u
namespace LeanPractice.PathOverlap.Internal

public theorem expected_full_path_overlap_tendsto_zero_of_normalized_free_energy_eq_zero_of_mem_interior : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d)
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (β : AdmissibleTemperature ν)
  (hβ : β.val ∈ interior (integrableExpSet id ν)),
  normalizedFreeEnergy hd ν hmean hsecond hexp β = 0 →
  Tendsto
    (fun N : ℕ+ => ∫ z, expectedIntervalOverlap (N := N.val) hd
      (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0)
      (fun j => ω j z) 1 N.val (Nat.le_refl 1)
      (Nat.succ_le_of_lt N.property) (Nat.le_refl N.val) ∂P)
    atTop (𝓝 (0 : ℝ))
) :=
by
  intro ν _ hmean hsecond hexp d hd Ω _ P _ ω hIndep hLaw β hβ hzero
  let f := originalFreeEnergy hd ν hmean hsecond hexp
  let g := canonicalFiniteCoordinate hd ν hexp
  let R (N : ℕ+) := ∫ z, expectedIntervalOverlap (N := N.val) hd
    (⟨β.val, β.property.1.le⟩ : ℝ≥0) (fun j => ω j z) 1 N.val (Nat.le_refl 1)
    (Nat.succ_le_of_lt N.property) (Nat.le_refl N.val) ∂P
  change Tendsto R atTop (𝓝 (0 : ℝ))
  have hRnonneg (N : ℕ+) : 0 ≤ R N :=
    (expected_full_overlap_integrable_and_bounds hd ν P ω hLaw
      (⟨β.val, β.property.1.le⟩ : ℝ≥0) N).2.1
  have hfβ : f β = cgf id ν β.val := sub_eq_zero.mp hzero
  have hlimit (t : AdmissibleTemperature ν) :
      Tendsto (fun N : ℕ+ => g N t.val) atTop (𝓝 (f t)) :=
    canonicalFiniteCoordinate_tendsto hd ν hmean hsecond hexp t
  have hupper (t : AdmissibleTemperature ν) : f t ≤ cgf id ν t.val := by
    obtain ⟨_, _, _, _, _, _, ht, _⟩ := originalFreeEnergy_spec hd ν hmean hsecond hexp
      Ω P ω hIndep hLaw t
    exact ht
  obtain ⟨a, b, ha, hb, hI'⟩ := exists_temperature_interval β hβ
  have hab : a < b := ha.trans hb
  have hmin : 0 < a := (hI' ⟨le_refl a, hab.le⟩).1
  have hI : Icc a b ⊆ interior (integrableExpSet id ν) := fun _ ht => (hI' ht).2
  obtain ⟨c, hc, hcBound⟩ :=
    LeanPractice.PathOverlap.expected_full_path_overlap_le_neg_normalized_free_energy_deriv
      ν hmean hsecond hexp a b hmin hab hI
  have hresponse (N : ℕ+) : c * R N ≤
      deriv (cgf id ν) β.val - deriv (g N) β.val := by
    obtain ⟨s, hslope, hresponse⟩ := hcBound d hd Ω P ω hIndep hLaw β.val ⟨ha.le, hb.le⟩ N
    have heq := normalizedFiniteFreeEnergy_slope_eq hd ν hexp P ω hIndep hLaw N β hβ s hslope
    change c * R N ≤ -s at hresponse
    rw [heq] at hresponse
    linarith only [hresponse]
  apply tendsto_order.2
  constructor
  · intro v hv
    exact Eventually.of_forall fun N => hv.trans_le (hRnonneg N)
  · intro v hv
    have hcv : 0 < c * v := mul_pos hc hv
    let L := Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[<] β.val)
    let := admissible_filter_neBot β hβ (𝓝[<] β.val) nhdsWithin_le_nhds
    have hval : Tendsto (fun t : AdmissibleTemperature ν => t.val) L (𝓝 β.val) :=
      Filter.tendsto_comap.mono_right nhdsWithin_le_nhds
    have hlt : ∀ᶠ t : AdmissibleTemperature ν in L, t.val < β.val :=
      Filter.preimage_mem_comap self_mem_nhdsWithin
    have hnear : ∀ᶠ t : AdmissibleTemperature ν in L, t.val ∈ Icc a b :=
      hval.eventually (Icc_mem_nhds ha hb)
    have hAnn := (analyticAt_cgf hβ).differentiableAt.hasDerivAt
    have hAnnL := (hasDerivWithinAt_iff_tendsto_slope'
      (show β.val ∉ Iio β.val from lt_irrefl _)).mp
      (hAnn.hasDerivWithinAt (s := Iio β.val))
    have hq : Tendsto (fun t : AdmissibleTemperature ν =>
        (cgf id ν β.val - cgf id ν t.val) / (β.val - t.val)) L
        (𝓝 (deriv (cgf id ν) β.val)) := by
      apply (hAnnL.comp Filter.tendsto_comap).congr'
      exact Eventually.of_forall fun t => by
        simp only [Function.comp_def, slope_def_field]
        rw [← neg_sub (cgf id ν t.val) (cgf id ν β.val), ← neg_sub t.val β.val,
          neg_div_neg_eq]
    have hB : Tendsto (fun t : AdmissibleTemperature ν => deriv (cgf id ν) β.val -
        (cgf id ν β.val - cgf id ν t.val) / (β.val - t.val)) L (𝓝 (0 : ℝ)) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := deriv (cgf id ν) β.val)).sub hq
    have hsmall : ∀ᶠ t : AdmissibleTemperature ν in L, deriv (cgf id ν) β.val -
        (cgf id ν β.val - cgf id ν t.val) / (β.val - t.val) < c * v :=
      hB.eventually (Iio_mem_nhds hcv)
    obtain ⟨t, _ht, htβ, hsmallt⟩ := (hnear.and (hlt.and hsmall)).exists
    have hδ : 0 < β.val - t.val := sub_pos.mpr htβ
    have hseq := (tendsto_const_nhds (x := deriv (cgf id ν) β.val)).sub (((hlimit β).sub (hlimit t)).div_const
      (β.val - t.val))
    have hBlim : deriv (cgf id ν) β.val - (f β - f t) / (β.val - t.val) < c * v := by
      rw [hfβ]
      exact (sub_le_sub_left
        (div_le_div_of_nonneg_right (sub_le_sub_left (hupper t) (cgf id ν β.val)) hδ.le)
        (deriv (cgf id ν) β.val)).trans_lt hsmallt
    have hev : ∀ᶠ N : ℕ+ in atTop, deriv (cgf id ν) β.val -
        (g N β.val - g N t.val) / (β.val - t.val) < c * v :=
      hseq.eventually (Iio_mem_nhds hBlim)
    filter_upwards [hev] with N hN
    have hsec := (canonicalFiniteCoordinate_convex hd ν hexp N).slope_le_deriv
      (mem_univ t.val) (mem_univ β.val) htβ
      (canonicalFiniteCoordinate_differentiable hd ν hexp N β.val)
    have hsec' : (g N β.val - g N t.val) / (β.val - t.val) ≤ deriv (g N) β.val :=
      (slope_def_field (g N) t.val β.val) ▸ hsec
    exact lt_of_mul_lt_mul_left
      (((hresponse N).trans (sub_le_sub_left hsec' (deriv (cgf id ν) β.val))).trans_lt hN) hc.le

end LeanPractice.PathOverlap.Internal
