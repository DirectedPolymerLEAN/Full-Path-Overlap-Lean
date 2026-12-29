module

public import LeanPractice.PathOverlap.IntervalDisorder
public import LeanPractice.PathOverlap.Internal.TemperatureInterval
public import Mathlib.Topology.Order.LeftRightNhds

/-! Fixed small shifts of the positive actual temperature, obtained from the
complete right-derivative characterization or the ordinary derivative premise.
The shifted actual temperatures remain positive and interior. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap.Internal
public section

theorem exists_right_temperature_secant_lt {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (β : AdmissibleTemperature ν) (hβ : β.val ∈ interior (integrableExpSet id ν))
    (ε : ℝ) (hε : 0 < ε) :
    let f : AdmissibleTemperature ν → ℝ := originalFreeEnergy hd ν hmean hsecond hexp
    let r : ℝ := originalFreeEnergyRightDerivative hd ν hmean hsecond hexp β hβ
    ∃ γ : AdmissibleTemperature ν, β.val < γ.val ∧
      γ.val ∈ interior (integrableExpSet id ν) ∧
      (f γ - f β) / (γ.val - β.val) < r + ε := by
  intro f r
  let L := Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] β.val)
  haveI : NeBot L := admissible_filter_neBot β hβ (𝓝[>] β.val) nhdsWithin_le_nhds
  have hquot : Tendsto (fun t : AdmissibleTemperature ν =>
      (f t - f β) / (t.val - β.val)) L (𝓝 r) :=
    (LeanPractice.PathOverlap.originalFreeEnergyRightDerivative_spec ν hmean hsecond hexp d hd β hβ r).2 rfl
  have hi : ∀ᶠ t : AdmissibleTemperature ν in L,
      t.val ∈ interior (integrableExpSet id ν) :=
    Filter.preimage_mem_comap (nhdsWithin_le_nhds (isOpen_interior.mem_nhds hβ))
  have hs : ∀ᶠ t : AdmissibleTemperature ν in L, β.val < t.val :=
    Filter.preimage_mem_comap self_mem_nhdsWithin
  have hq : ∀ᶠ t : AdmissibleTemperature ν in L,
      (f t - f β) / (t.val - β.val) < r + ε :=
    hquot.eventually (Iio_mem_nhds (lt_add_of_pos_right r hε))
  obtain ⟨γ, hγi, hγs, hγq⟩ := (hi.and (hs.and hq)).exists
  exact ⟨γ, hγs, hγi, hγq⟩

theorem originalFreeEnergy_derivative_eq_right {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (β : AdmissibleTemperature ν) (hβ : β.val ∈ interior (integrableExpSet id ν))
    (f' : ℝ)
    (hquot : Tendsto (fun t : AdmissibleTemperature ν =>
      (originalFreeEnergy hd ν hmean hsecond hexp t - originalFreeEnergy hd ν hmean hsecond hexp β) /
        (t.val - β.val))
      (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[≠] β.val)) (𝓝 f')) :
    f' = originalFreeEnergyRightDerivative hd ν hmean hsecond hexp β hβ := by
  have hright : (𝓝[>] β.val) ≤ 𝓝[≠] β.val :=
    nhdsWithin_mono β.val (fun x hx => ne_of_gt hx)
  exact (LeanPractice.PathOverlap.originalFreeEnergyRightDerivative_spec ν hmean hsecond hexp d hd β hβ f').1
    (hquot.mono_left (Filter.comap_mono hright))

theorem exists_left_temperature_secant_gt {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (β : AdmissibleTemperature ν) (hβ : β.val ∈ interior (integrableExpSet id ν))
    (f' : ℝ)
    (hquot : Tendsto (fun t : AdmissibleTemperature ν =>
      (originalFreeEnergy hd ν hmean hsecond hexp t - originalFreeEnergy hd ν hmean hsecond hexp β) /
        (t.val - β.val))
      (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[≠] β.val)) (𝓝 f'))
    (ε : ℝ) (hε : 0 < ε) :
    let f : AdmissibleTemperature ν → ℝ := originalFreeEnergy hd ν hmean hsecond hexp
    ∃ γ : AdmissibleTemperature ν, γ.val < β.val ∧
      γ.val ∈ interior (integrableExpSet id ν) ∧
      f' - ε < (f γ - f β) / (γ.val - β.val) := by
  intro f
  let L := Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[<] β.val)
  haveI : NeBot L := admissible_filter_neBot β hβ (𝓝[<] β.val) nhdsWithin_le_nhds
  have hleft : (𝓝[<] β.val) ≤ 𝓝[≠] β.val :=
    nhdsWithin_mono β.val (fun x hx => ne_of_lt hx)
  have hqleft : Tendsto (fun t : AdmissibleTemperature ν =>
      (f t - f β) / (t.val - β.val)) L (𝓝 f') :=
    hquot.mono_left (Filter.comap_mono hleft)
  have hi : ∀ᶠ t : AdmissibleTemperature ν in L,
      t.val ∈ interior (integrableExpSet id ν) :=
    Filter.preimage_mem_comap (nhdsWithin_le_nhds (isOpen_interior.mem_nhds hβ))
  have hs : ∀ᶠ t : AdmissibleTemperature ν in L, t.val < β.val :=
    Filter.preimage_mem_comap self_mem_nhdsWithin
  have hq : ∀ᶠ t : AdmissibleTemperature ν in L,
      f' - ε < (f t - f β) / (t.val - β.val) :=
    hqleft.eventually (Ioi_mem_nhds (sub_lt_self f' hε))
  obtain ⟨γ, hγi, hγs, hγq⟩ := (hi.and (hs.and hq)).exists
  exact ⟨γ, hγs, hγi, hγq⟩

end
end LeanPractice.PathOverlap.Internal
