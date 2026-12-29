module

public import LeanPractice.PathOverlap.RevisedDefinitions
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

/-! A local real coordinate taking values in a fixed positive admissible interval.
Clamping is only a device for applying real-variable calculus on the interval.
Every evaluation of a polymer object still uses an admissible temperature. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LeanPractice.PathOverlap.Internal
@[expose] public section

noncomputable def intervalTemperature {ν : Measure ℝ} [IsProbabilityMeasure ν] (a b : ℝ) (hab : a ≤ b)
    (hI : Icc a b ⊆ {t : ℝ | 0 < t ∧ t ∈ integrableExpSet id ν}) (x : ℝ) :
    AdmissibleTemperature ν :=
  ⟨max a (min b x), hI ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩⟩

theorem intervalTemperature_val {ν : Measure ℝ} [IsProbabilityMeasure ν] (a b : ℝ) (hab : a ≤ b)
    (hI : Icc a b ⊆ {t : ℝ | 0 < t ∧ t ∈ integrableExpSet id ν})
    {x : ℝ} (hx : x ∈ Icc a b) :
    (intervalTemperature a b hab hI x).val = x := by
  simp only [intervalTemperature, min_eq_right hx.2, max_eq_right hx.1]

theorem intervalTemperature_eq {ν : Measure ℝ} [IsProbabilityMeasure ν] (a b : ℝ) (hab : a ≤ b)
    (hI : Icc a b ⊆ {t : ℝ | 0 < t ∧ t ∈ integrableExpSet id ν})
    (t : AdmissibleTemperature ν) (ht : t.val ∈ Icc a b) :
    intervalTemperature a b hab hI t.val = t :=
  Subtype.ext (intervalTemperature_val a b hab hI ht)

theorem exists_temperature_interval {ν : Measure ℝ} [IsProbabilityMeasure ν] (β : AdmissibleTemperature ν)
    (hβ : β.val ∈ interior (integrableExpSet id ν)) :
    ∃ a b : ℝ, a < β.val ∧ β.val < b ∧
      Icc a b ⊆ {t : ℝ | 0 < t ∧ t ∈ interior (integrableExpSet id ν)} := by
  have h : {t : ℝ | 0 < t ∧ t ∈ interior (integrableExpSet id ν)} ∈ 𝓝 β.val :=
    (isOpen_Ioi.inter isOpen_interior).mem_nhds ⟨β.property.1, hβ⟩
  obtain ⟨l, r, hβlr, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  refine ⟨(l + β.val) / 2, (β.val + r) / 2, ?_, ?_, ?_⟩
  · linarith only [hβlr.1]
  · linarith only [hβlr.2]
  · intro x hx
    apply hlr
    constructor <;> linarith only [hx.1, hx.2, hβlr.1, hβlr.2]


theorem admissible_filter_neBot {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (β : AdmissibleTemperature ν) (hβ : β.val ∈ interior (integrableExpSet id ν))
    (L : Filter ℝ) [NeBot L] (hL : L ≤ 𝓝 β.val) :
    NeBot (Filter.comap (fun t : AdmissibleTemperature ν => t.val) L) := by
  have hS : {t : ℝ | 0 < t ∧ t ∈ integrableExpSet id ν} ∈ 𝓝 β.val := by
    filter_upwards [Ioi_mem_nhds β.property.1, isOpen_interior.mem_nhds hβ] with t ht hti
    exact ⟨ht, interior_subset hti⟩
  apply (inferInstance : NeBot L).comap_of_range_mem
  have hRange : Set.range (fun t : AdmissibleTemperature ν => t.val) =
      {t : ℝ | 0 < t ∧ t ∈ integrableExpSet id ν} := by
    ext t
    constructor
    · rintro ⟨a, rfl⟩
      exact a.property
    · intro ht
      exact ⟨⟨t, ht⟩, rfl⟩
  rw [hRange]
  exact hL hS

end
end LeanPractice.PathOverlap.Internal
