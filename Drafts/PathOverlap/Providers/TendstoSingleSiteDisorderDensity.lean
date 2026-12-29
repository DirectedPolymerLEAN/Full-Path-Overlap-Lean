module

public import LeanPractice.PathOverlap.Frozen.Revised.AnnealedFreeEnergy
import LeanPractice.PathOverlap.Internal.ConditionalSite.Weights

/-! Limits of the normalized density as the visit parameter tends to zero. -/

open MeasureTheory Filter Set
open scoped Classical NNReal Topology
namespace LeanPractice.PathOverlap.Internal
public section

theorem tendsto_single_site_disorder_density : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0) (_hβ : 0 < β),
  let w := fun a t : ℝ => Real.exp ((β : ℝ) * t) / (1 - a + a * Real.exp ((β : ℝ) * t))
  let D := fun a t => w a t / (∫ r, w a r ∂ν)
  (∀ a ∈ Ioc (0 : ℝ) 1, Integrable (w a) ν ∧ 0 < (∫ t, w a t ∂ν) ∧
    (∫ t, D a t ∂ν) = 1) ∧
  (annealedFreeEnergy ν β < ⊤ →
    let f := fun t : ℝ => Real.exp ((β : ℝ) * t - (annealedFreeEnergy ν β).toReal)
    (∀ t, Tendsto (fun a => D a t) (𝓝[>] 0) (𝓝 (f t))) ∧
    Tendsto (fun a => ∫ t, |D a t - f t| ∂ν) (𝓝[>] 0) (𝓝 0)) ∧
  (annealedFreeEnergy ν β = ⊤ →
    ∀ K : ℝ, Tendsto (fun a => ∫ t in Iic K, D a t ∂ν) (𝓝[>] 0) (𝓝 0))
) := by
  intro ν hν β _hβ w D
  let Y := fun t : ℝ => Real.exp ((β : ℝ) * t)
  have hY : Measurable Y := (measurable_id.const_mul _).exp
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨hi, hp⟩ := ConditionalSite.weight_integral ν β ha
    refine ⟨hi, hp, ?_⟩
    dsimp only [D]
    rw [integral_div]
    exact div_self hp.ne'
  · intro hf f
    have hn : 0 ≤ᵐ[ν] Y := Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
    have hi : Integrable Y ν :=
      (lintegral_ofReal_ne_top_iff_integrable hY.aestronglyMeasurable hn).mp
        (fun h => hf.ne (ENNReal.log_eq_top_iff.mpr h))
    have hp : 0 < ∫ t, Y t ∂ν := integral_exp_pos hi
    have hmoment : exponentialMoment ν β = ENNReal.ofReal (∫ t, Y t ∂ν) :=
      (ofReal_integral_eq_lintegral_ofReal hi hn).symm
    have he : f = fun t => Y t / (∫ r, Y r ∂ν) := by
      funext t
      dsimp only [f, annealedFreeEnergy]
      rw [hmoment, ENNReal.log_ofReal_of_pos hp, EReal.toReal_coe, Real.exp_sub, Real.exp_log hp]
    rw [he]
    exact ConditionalSite.normalized_weight_error ν β hi
  · intro htop K
    have hi : Integrable Y (ν.restrict (Iic K)) := by
      apply Integrable.mono' (integrable_const (Y K)) hY.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      have hy : 0 < Y t := Real.exp_pos _
      rw [Real.norm_eq_abs, abs_of_pos hy]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht β.coe_nonneg)
    dsimp only [D]
    simp_rw [integral_div]
    exact (ConditionalSite.tendsto_weight_integral (ν.restrict (Iic K)) β hi).div_atTop
      (ConditionalSite.tendsto_weight_integral_atTop ν β htop)

end
end LeanPractice.PathOverlap.Internal
