module

public import LeanPractice.PathOverlap.AuxiliaryFreeEnergies
public import LeanPractice.PathOverlap.RevisedDefinitions
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.LeftRightNhds
import LeanPractice.PathOverlap.Internal.AuxiliarySecantGap
import LeanPractice.PathOverlap.Internal.QuotientContinuity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem strict_auxiliary_free_energy_right_derivative_gap : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0)
    (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧
      Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (d : ℕ) (hd : 0 < d) (β : AdmissibleTemperature ν),
    let f : ℝ → ℝ := auxiliaryFreeEnergy hd ν hmean hsecond hexp β
    let F : ℝ → ℝ := auxiliaryNormalizedFreeEnergy hd ν hmean hsecond hexp β
    normalizedFreeEnergy hd ν hmean hsecond hexp β < 0 →
    ∃! slopes : ℝ × ℝ,
      Tendsto (fun t : ℝ => (f t - f 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 slopes.1) ∧
      Tendsto (fun t : ℝ => (F t - F 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 slopes.2) ∧
      deriv (auxiliaryAnnealedFreeEnergy ν β) 0 - slopes.1 = -slopes.2 ∧
      |slopes.2| = deriv (auxiliaryAnnealedFreeEnergy ν β) 0 - slopes.1 ∧
      0 < deriv (auxiliaryAnnealedFreeEnergy ν β) 0 - slopes.1
) :=
by
  intro ν _ hmean hsecond hexp d hd β f F hneg
  let τ := β.val / 2
  have hτ : 0 < τ := half_pos β.property.1
  have hτβ : τ < β.val := half_lt_self β.property.1
  let Ω := (ℕ+ × LatticeSite d) → ℝ
  let Q : Measure Ω := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  let X (j : ℕ+ × LatticeSite d) (z : Ω) := z j
  have hi : iIndepFun X Q := canonical_disorder_iIndepFun d ν
  have hl : ∀ j, IdentDistrib (X j) id Q ν := canonical_disorder_identDistrib d ν
  have hspec := auxiliaryFreeEnergy_spec hd ν hmean hsecond hexp Ω Q X hi hl β
  have hFzero : F 0 = normalizedFreeEnergy hd ν hmean hsecond hexp β := hspec.2.2.2.2.1
  have hAnn := LeanPractice.PathOverlap.auxiliary_annealed_free_energy_smooth_derivative ν β
  have hA : HasDerivAt (auxiliaryAnnealedFreeEnergy ν β)
      (deriv (auxiliaryAnnealedFreeEnergy ν β) 0) 0 := (hAnn.2 0).1.differentiableAt.hasDerivAt
  obtain ⟨slopes, hs, hunique⟩ := exists_unique_normalized_convex_right_slopes f
    (auxiliaryAnnealedFreeEnergy ν β) hspec.2.1 hA
  have hgap : 0 < deriv (auxiliaryAnnealedFreeEnergy ν β) 0 - slopes.1 := by
    obtain ⟨c, hc, hbound⟩ := auxiliary_normalized_free_energy_secant_bound
      ν hmean hsecond hexp β τ hτ hτβ
    let ε := -F 0 / 2
    have hε : 0 < ε := half_pos (neg_pos.2 (hFzero.trans_lt hneg))
    obtain ⟨C, hC, hCbound⟩ := hbound ε hε
    have hval : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hgt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have hnear : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Icc (-τ) τ :=
      hval.eventually (Icc_mem_nhds (neg_lt_zero.2 hτ) hτ)
    have hFc : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) := by
      apply tendsto_value_of_quotient (fun t : ℝ => t) F 0 (F 0) slopes.2
        hval (hgt.mono fun _ ht => ht.ne')
      simpa only [f, F, auxiliaryNormalizedFreeEnergy, sub_zero] using hs.2.1
    have hAcont : Continuous (deriv (auxiliaryAnnealedFreeEnergy ν β)) :=
      hAnn.1.continuous_deriv (WithTop.coe_le_coe.mpr (show (1 : ℕ∞) ≤ ⊤ from le_top))
    have hAr := hAcont.continuousAt.tendsto.comp hval
    have hright := ((hAr.sub hs.1).const_mul (C / c)).const_add ε
    have hlim : -F 0 ≤ ε + (C / c) *
        (deriv (auxiliaryAnnealedFreeEnergy ν β) 0 - slopes.1) :=
      le_of_tendsto_of_tendsto hFc.neg hright (by
        filter_upwards [hnear, hgt] with t ht hpos
        simpa only [f, F, Function.comp_def, sub_zero] using hCbound d hd 0 t ht hpos)
    have hpos : 0 < (C / c) * (deriv (auxiliaryAnnealedFreeEnergy ν β) 0 - slopes.1) := by
      dsimp only [ε] at hlim
      linarith only [hlim, hFzero.trans_lt hneg]
    exact pos_of_mul_pos_right hpos (div_nonneg hC.le hc.le)
  have hqneg : slopes.2 < 0 := by linarith only [hs.2.2, hgap]
  refine ⟨slopes, ⟨hs.1, hs.2.1, hs.2.2, ?_, hgap⟩, ?_⟩
  · rw [abs_of_neg hqneg]
    exact hs.2.2.symm
  · intro other hother
    exact hunique other ⟨hother.1, hother.2.1, hother.2.2.1⟩

end
end LeanPractice.PathOverlap.Internal
