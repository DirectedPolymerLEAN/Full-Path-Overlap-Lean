module
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Order.LeftRightNhds
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFreeEnergy
import Drafts.PathOverlap.Frozen.RestoredLayerResponse
import LeanPractice.PathOverlap.Internal.QuantitativeGap.Finite
import LeanPractice.PathOverlap.Internal.QuantitativeGap.Endpoint
import LeanPractice.PathOverlap.Internal.QuantitativeTemperature.RightLimit
import LeanPractice.PathOverlap.Internal.TemperatureMonotonicity.MomentContinuity

/-! Uniform right derivative gap and exponential comparison. The secant
argument only uses moments at an interior temperature. The larger endpoint
is used to fix all constants before the dimension. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u v
namespace LeanPractice.PathOverlap.Internal
open QuantitativeGap QuantitativeTemperature
public section

theorem quantitative_free_energy_derivative_gap_and_comparison : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (βmin βmax : ℝ) (_hmin : 0 < βmin) (_hmax : βmin ≤ βmax)
  (_hfin : βmax ∈ integrableExpSet id ν),
  ∃ c : ℝ, 0 < c ∧
    ∀ (d : ℕ) (hd : 0 < d),
    let f := originalFreeEnergy hd ν hmean hsecond hexp
    let F := normalizedFreeEnergy hd ν hmean hsecond hexp
    (∀ β : AdmissibleTemperature ν,
      β.val ∈ Icc βmin βmax → β.val ∈ interior (integrableExpSet id ν) →
      ∃! slopes : ℝ × ℝ,
        Tendsto
          (fun t : AdmissibleTemperature ν => (f t - f β) / (t.val - β.val))
          (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] β.val))
          (𝓝 slopes.1) ∧
        Tendsto
          (fun t : AdmissibleTemperature ν => (F t - F β) / (t.val - β.val))
          (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] β.val))
          (𝓝 slopes.2) ∧
        deriv (cgf id ν) β.val - slopes.1 = -slopes.2 ∧
        c * (-F β) ≤ -slopes.2) ∧
    (∀ β β' : AdmissibleTemperature ν,
      β.val ∈ Icc βmin βmax → β'.val ∈ Icc βmin βmax → β.val < β'.val →
      Real.exp (-c * (β'.val - β.val)) * F β' ≤ F β)
) := by
  intro ν _ hm hs he r v hr hrv hv
  -- Enlarge the upper endpoint only when a derivative at v is requested.
  obtain ⟨b,hvb,hb,hupper⟩ : ∃ b : ℝ, v ≤ b ∧ b ∈ integrableExpSet id ν ∧
      (∀ x ∈ Icc r v, x ∈ interior (integrableExpSet id ν) → x < b) := by
    by_cases h : v ∈ interior (integrableExpSet id ν)
    · obtain ⟨l,b,hl,hvb,hI⟩ := exists_temperature_interval
        (ν := ν) ⟨v,hr.trans_le hrv,hv⟩ h
      have hb := hI (right_mem_Icc.mpr (hl.trans hvb).le)
      exact ⟨b,hvb.le,interior_subset hb.2, fun _ hx _ => hx.2.trans_lt hvb⟩
    · refine ⟨v,le_rfl,hv,fun x hx hx' => lt_of_le_of_ne hx.2 ?_⟩
      intro e
      exact h (e ▸ hx')
  let a := r / 2
  have ha := half_pos hr
  have har := half_lt_self hr
  have hab : a < b := har.trans_le (hrv.trans hvb)
  obtain ⟨B,hB,hLayer⟩ :=
    LeanPractice.PathOverlap.restored_layer_cost_and_log_loss_le_response.{0,0}
      ν hm hs he a b ha hab.le hb
  have hi := Ioo_zero_subset_interior_integrableExpSet_of_endpoint ν b hb
  refine ⟨B⁻¹, inv_pos.mpr hB, ?_⟩
  intro d hd f F
  have hdiff (β : AdmissibleTemperature ν) (hβ : β.val ∈ Ioo a b) :
      ∃ m : ℝ, Tendsto
        (fun t : AdmissibleTemperature ν => (F t - F β) / (t.val - β.val))
        (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] β.val)) (𝓝 m) ∧
        m ≤ B⁻¹ * F β := by
    obtain ⟨b',hl,hu⟩ := exists_between hβ.2
    have hI : Icc a b' ⊆ interior (integrableExpSet id ν) :=
      fun _ hx => hi ⟨ha.trans_le hx.1, hx.2.trans_lt hu⟩
    apply right_bound hd ν hm hs he hB hI β ⟨hβ.1,hl⟩
    intro t ht hbt
    apply secant_of_layer hd ν hm hs he β t hbt hB
    intro ι inst π hπ hsum Ω mΩ P hP ω hiω hlaw
    exact (hLayer t.val ⟨ht.1, ht.2.trans hu.le⟩ (hI ht) ι π hπ hsum Ω P ω hiω hlaw).2.2.2.2.2
  constructor
  · intro β hβ hint
    obtain ⟨m,hm',hmle⟩ := hdiff β ⟨har.trans_le hβ.1,hupper β.val hβ hint⟩
    obtain ⟨_,p,hp,huniq⟩ :=
      LeanPractice.PathOverlap.exists_unique_free_energy_right_derivatives ν hm hs he d hd β hint
    let := admissible_filter_neBot β hint (𝓝[>] β.val) nhdsWithin_le_nhds
    have heq : p.2 = m := tendsto_nhds_unique hp.2.1 hm'
    refine ⟨p, ⟨hp.1,hp.2.1,hp.2.2,?_⟩, ?_⟩
    · rw [heq,mul_neg]
      exact neg_le_neg hmle
    · intro q hq
      exact huniq q ⟨hq.1,hq.2.1,hq.2.2.1⟩
  · intro β β' hβ hβ' hlt
    exact compare_through_endpoint hd ν hm hs he ha hb β β'
      (har.trans_le hβ.1) (hβ'.2.trans hvb) hlt hdiff

end
end LeanPractice.PathOverlap.Internal
