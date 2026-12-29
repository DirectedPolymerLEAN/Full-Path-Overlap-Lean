module

public import Drafts.PathOverlap.Frozen.FreeEnergyRightDerivatives
public import LeanPractice.PathOverlap.Internal.LocalFreeEnergy
import LeanPractice.PathOverlap.Internal.QuotientContinuity
import Mathlib.Tactic.Linarith

/-! Pass to the right limit in the secant bound. The secant starts at the
fixed inverse temperature and ends at the varying larger inverse temperature. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LeanPractice.PathOverlap.Internal.QuantitativeTemperature
public section

theorem right_bound {d : ℕ} (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    {a b D : ℝ} (hD : 0 < D)
    (hI : Icc a b ⊆ interior (integrableExpSet id ν))
    (β : AdmissibleTemperature ν) (hβ : β.val ∈ Ioo a b) :
    let f := originalFreeEnergy hd ν hmean hsecond hexp
    let F := normalizedFreeEnergy hd ν hmean hsecond hexp
    (∀ t : AdmissibleTemperature ν, t.val ∈ Icc a b → β.val < t.val →
      -F t ≤ D * (deriv (cgf id ν) t.val - (f t - f β) / (t.val - β.val))) →
    ∃ m : ℝ, Tendsto
      (fun t : AdmissibleTemperature ν => (F t - F β) / (t.val - β.val))
      (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] β.val)) (𝓝 m) ∧
      m ≤ D⁻¹ * F β := by
  intro f F hpoint
  have hint := hI (Ioo_subset_Icc_self hβ)
  obtain ⟨_, slopes, hs, _⟩ :=
    LeanPractice.PathOverlap.exists_unique_free_energy_right_derivatives
      ν hmean hsecond hexp d hd β hint
  refine ⟨slopes.2, hs.2.1, ?_⟩
  let L := Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] β.val)
  let := admissible_filter_neBot β hint (𝓝[>] β.val) nhdsWithin_le_nhds
  have hval : Tendsto (fun t : AdmissibleTemperature ν => t.val) L (𝓝 β.val) :=
    Filter.tendsto_comap.mono_right nhdsWithin_le_nhds
  have hgt : ∀ᶠ t : AdmissibleTemperature ν in L, β.val < t.val :=
    Filter.preimage_mem_comap self_mem_nhdsWithin
  have hnear : ∀ᶠ t : AdmissibleTemperature ν in L, t.val ∈ Icc a b :=
    hval.eventually (Icc_mem_nhds hβ.1 hβ.2)
  have hFc : Tendsto F L (𝓝 (F β)) :=
    tendsto_value_of_quotient (fun t : AdmissibleTemperature ν => t.val) F β.val (F β)
      slopes.2 hval (hgt.mono fun _ ht => ht.ne') hs.2.1
  have hAnn : Tendsto (fun t : AdmissibleTemperature ν => deriv (cgf id ν) t.val)
      L (𝓝 (deriv (cgf id ν) β.val)) :=
    (analyticAt_cgf hint).deriv.continuousAt.tendsto.comp hval
  have hineq : -F β ≤ D * (deriv (cgf id ν) β.val - slopes.1) :=
    le_of_tendsto_of_tendsto hFc.neg ((hAnn.sub hs.1).const_mul D) (by
      filter_upwards [hnear, hgt] with t ht hbt
      exact hpoint t ht hbt)
  rw [hs.2.2] at hineq
  apply (le_inv_mul_iff₀ hD).mpr
  linarith only [hineq]

end
end LeanPractice.PathOverlap.Internal.QuantitativeTemperature
