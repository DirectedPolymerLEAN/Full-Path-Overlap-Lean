module
public import LeanPractice.PathOverlap.InfiniteFreeEnergies
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Topology.Order.LeftRightNhds
import Drafts.PathOverlap.Frozen.FreeEnergyRightDerivatives
import Drafts.PathOverlap.Frozen.NormalizedFreeEnergyDerivative
import Drafts.PathOverlap.Frozen.NormalizedFreeEnergyOverlapAverage
import LeanPractice.PathOverlap.Internal.FiniteResponseCoordinates
import LeanPractice.PathOverlap.Internal.PositiveCesaroMean
import LeanPractice.PathOverlap.Internal.QuotientContinuity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
set_option linter.unusedVariables false
universe u
namespace LeanPractice.PathOverlap.Internal

public theorem strict_free_energy_derivative_gap : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d)
  (β : AdmissibleTemperature ν)
  (hβ : β.val ∈ interior (integrableExpSet id ν)),
  let f : AdmissibleTemperature ν → ℝ :=
    originalFreeEnergy hd ν hmean hsecond hexp
  let F : AdmissibleTemperature ν → ℝ :=
    normalizedFreeEnergy hd ν hmean hsecond hexp
  F β < 0 →
  ∃! slopes : ℝ × ℝ,
    Tendsto
      (fun t : AdmissibleTemperature ν =>
        (f t - f β) / (t.val - β.val))
      (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] β.val))
      (𝓝 slopes.1) ∧
    Tendsto
      (fun t : AdmissibleTemperature ν =>
        (F t - F β) / (t.val - β.val))
      (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] β.val))
      (𝓝 slopes.2) ∧
    deriv (cgf id ν) β.val - slopes.1 = -slopes.2 ∧
    0 < -slopes.2
) :=
by
  intro ν _ hmean hsecond hexp d hd β hβ
  dsimp only
  intro hneg
  let f := originalFreeEnergy hd ν hmean hsecond hexp
  let F := normalizedFreeEnergy hd ν hmean hsecond hexp
  obtain ⟨_hAnn, slopes, hs, hunique⟩ :=
    LeanPractice.PathOverlap.exists_unique_free_energy_right_derivatives
      ν hmean hsecond hexp d hd β hβ
  have hgap : 0 < -slopes.2 := by
    obtain ⟨a, b, ha, hb, hI'⟩ := exists_temperature_interval β hβ
    have hab : a < b := ha.trans hb
    have hmin : 0 < a := (hI' ⟨le_refl a, hab.le⟩).1
    have hI : Icc a b ⊆ interior (integrableExpSet id ν) := fun _ ht => (hI' ht).2
    obtain ⟨c, hc, hcBound⟩ :=
      LeanPractice.PathOverlap.expected_full_path_overlap_le_neg_normalized_free_energy_deriv
        ν hmean hsecond hexp a b hmin hab hI
    let ε := -F β / 2
    have hε : 0 < ε := by dsimp only [ε, F]; linarith only [hneg]
    obtain ⟨C, hC, hCBound⟩ :=
      LeanPractice.PathOverlap.neg_normalized_free_energy_le_expected_overlap_average
        ν hmean hsecond hexp a b hmin hab hI ε hε
    let Q := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
    let X (j : ℕ+ × LatticeSite d) (η : (ℕ+ × LatticeSite d) → ℝ) := η j
    have hi : iIndepFun X Q := canonical_disorder_iIndepFun d ν
    have hLaw (j : ℕ+ × LatticeSite d) : IdentDistrib (X j) id Q ν :=
      canonical_disorder_identDistrib d ν j
    let g := canonicalFiniteCoordinate hd ν hexp
    have hlimit (t : AdmissibleTemperature ν) :
        Tendsto (fun N : ℕ+ => g N t.val) atTop (𝓝 (f t)) :=
      canonicalFiniteCoordinate_tendsto hd ν hmean hsecond hexp t
    have hpoint (t : AdmissibleTemperature ν) (ht : t.val ∈ Icc a b) (hbt : β.val < t.val) :
        -F t ≤ ε + (C / c) * (deriv (cgf id ν) t.val -
          (f t - f β) / (t.val - β.val)) := by
      have hδ : 0 < t.val - β.val := sub_pos.mpr hbt
      have hfinite (N : ℕ+) :
          -(g N t.val - cgf id ν t.val) ≤ ε + (C / c) *
            (deriv (cgf id ν) t.val -
              (positiveCesaroMean (fun n => g n t.val) N -
                positiveCesaroMean (fun n => g n β.val) N) / (t.val - β.val)) := by
        have hN : 0 < (N.val : ℝ) := Nat.cast_pos.mpr N.property
        let R (n : ℕ+) : ℝ := ∫ z, expectedIntervalOverlap (N := n.val) hd
          (⟨t.val, t.property.1.le⟩ : ℝ≥0) (fun j => X j z) 1 n.val
          (Nat.le_refl 1) (Nat.succ_le_of_lt n.property) (Nat.le_refl n.val) ∂Q
        have hdel := hCBound d hd ((ℕ+ × LatticeSite d) → ℝ) Q X hi hLaw t.val ht N
        change -normalizedFiniteFreeEnergy hd ν Q X hexp hi hLaw N t ≤
          ε + (C / (N.val : ℝ)) * ∑ n : ↥(Finset.Icc (1 : ℕ) N.val),
            R ⟨n.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp n.property).1⟩ at hdel
        rw [normalizedFiniteFreeEnergy, ← canonicalFiniteCoordinate_eq hd ν hexp Q X hi hLaw N t] at hdel
        have hR (n : ℕ+) : R n ≤
            (deriv (cgf id ν) t.val - (g n t.val - g n β.val) / (t.val - β.val)) / c := by
          obtain ⟨s, hslope, hresponse⟩ := hcBound d hd
            ((ℕ+ × LatticeSite d) → ℝ) Q X hi hLaw t.val ht n
          have heq := normalizedFiniteFreeEnergy_slope_eq hd ν hexp Q X hi hLaw n t
            (hI ht) s hslope
          change c * R n ≤ -s at hresponse
          rw [heq] at hresponse
          have hsec := (canonicalFiniteCoordinate_convex hd ν hexp n).slope_le_deriv
            (mem_univ β.val) (mem_univ t.val) hbt
            (canonicalFiniteCoordinate_differentiable hd ν hexp n t.val)
          have hsec' : (g n t.val - g n β.val) / (t.val - β.val) ≤ deriv (g n) t.val :=
            (slope_def_field (g n) β.val t.val) ▸ hsec
          apply (le_div_iff₀ hc).2
          rw [mul_comm]
          linarith only [hresponse, hsec']
        have hsum := Finset.sum_le_sum (s := Finset.univ) (fun (n : ↥(Finset.Icc (1 : ℕ) N.val)) _ =>
          hR ⟨n.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp n.property).1⟩)
        have hcard : (Fintype.card ↥(Finset.Icc (1 : ℕ) N.val) : ℝ) = (N.val : ℝ) := by
          simp only [Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel]
        have halg := finite_mean_secant_defect
          (fun n : ↥(Finset.Icc (1 : ℕ) N.val) => g
            ⟨n.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp n.property).1⟩ t.val)
          (fun n : ↥(Finset.Icc (1 : ℕ) N.val) => g
            ⟨n.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp n.property).1⟩ β.val)
          (deriv (cgf id ν) t.val) C c N.val (t.val - β.val) hcard hN.ne' hc.ne' hδ.ne'
        exact hdel.trans ((add_le_add (le_refl ε)
          (mul_le_mul_of_nonneg_left hsum (div_nonneg hC.le hN.le))).trans_eq
            (congrArg (ε + ·) halg))
      have hleft := ((hlimit t).sub_const (cgf id ν t.val)).neg
      have hright := (((positiveCesaroMean_tendsto (hlimit t)).sub
        (positiveCesaroMean_tendsto (hlimit β))).div_const (t.val - β.val))
      have hright' := ((tendsto_const_nhds (x := deriv (cgf id ν) t.val)).sub hright).const_mul (C / c) |>.const_add ε
      exact le_of_tendsto_of_tendsto hleft hright' (Eventually.of_forall hfinite)
    let L := Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] β.val)
    let := admissible_filter_neBot β hβ (𝓝[>] β.val) nhdsWithin_le_nhds
    have hval : Tendsto (fun t : AdmissibleTemperature ν => t.val) L (𝓝 β.val) :=
      Filter.tendsto_comap.mono_right nhdsWithin_le_nhds
    have hgt : ∀ᶠ t : AdmissibleTemperature ν in L, β.val < t.val :=
      Filter.preimage_mem_comap self_mem_nhdsWithin
    have hnear : ∀ᶠ t : AdmissibleTemperature ν in L, t.val ∈ Icc a b :=
      hval.eventually (Icc_mem_nhds ha hb)
    have hFc : Tendsto F L (𝓝 (F β)) :=
      tendsto_value_of_quotient (fun t : AdmissibleTemperature ν => t.val) F β.val (F β)
        slopes.2 hval (hgt.mono fun _ ht => ht.ne') hs.2.1
    have hAnn' : Tendsto (fun t : AdmissibleTemperature ν => deriv (cgf id ν) t.val)
        L (𝓝 (deriv (cgf id ν) β.val)) :=
      (analyticAt_cgf hβ).deriv.continuousAt.tendsto.comp hval
    have hright := ((hAnn'.sub hs.1).const_mul (C / c)).const_add ε
    have hineq : -F β ≤ ε + (C / c) *
        (deriv (cgf id ν) β.val - slopes.1) :=
      le_of_tendsto_of_tendsto hFc.neg hright (by
        filter_upwards [hnear, hgt] with t ht hbt
        exact hpoint t ht hbt)
    rw [hs.2.2] at hineq
    have hpos : 0 < (C / c) * -slopes.2 := by
      dsimp only [ε] at hineq
      change F β < 0 at hneg
      linarith only [hineq, hneg]
    exact pos_of_mul_pos_right hpos (div_nonneg hC.le hc.le)
  
  refine ⟨slopes, ⟨hs.1, hs.2.1, hs.2.2, hgap⟩, ?_⟩
  intro other hother
  exact hunique other ⟨hother.1, hother.2.1, hother.2.2.1⟩

end LeanPractice.PathOverlap.Internal
