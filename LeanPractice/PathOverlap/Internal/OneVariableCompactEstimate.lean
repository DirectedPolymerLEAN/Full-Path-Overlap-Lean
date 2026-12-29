module

public import LeanPractice.PathOverlap.Internal.OneVariableContinuity
import Mathlib.Tactic.Linarith

/-! The two compactness steps in the Section 4.3 one-variable argument. -/

open MeasureTheory Set
open scoped Classical

namespace LeanPractice.PathOverlap.Internal
public section

theorem oneVariable_small_parameters {R : OneVariableParameters → ℝ}
    (hR : Continuous R) (m : ℝ)
    (hzero : ∀ c : Icc (0 : ℝ) 1,
      R (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩, c) = m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a₀ ∈ Ioo (0 : ℝ) 1, ∀ p : OneVariableParameters,
      (p.1 : ℝ) ≤ a₀ → (p.2.1 : ℝ) ≤ a₀ → |m - R p| ≤ ε := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hR) ε hε
  let a₀ := min (δ / 2) (1 / 2 : ℝ)
  have ha₀ : 0 < a₀ := lt_min (half_pos hδ) (by norm_num)
  have ha₁ : a₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have haδ : a₀ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  refine ⟨a₀, ⟨ha₀, ha₁⟩, ?_⟩
  intro p ha hα
  let p₀ : OneVariableParameters :=
    (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩, p.2.2)
  have hd : dist p p₀ < δ := by
    rw [Prod.dist_eq, Prod.dist_eq]
    apply max_lt
    · change dist (p.1 : ℝ) 0 < δ
      rw [Real.dist_eq, sub_zero, abs_of_nonneg p.1.property.1]
      exact ha.trans_lt haδ
    · apply max_lt
      · change dist (p.2.1 : ℝ) 0 < δ
        rw [Real.dist_eq, sub_zero, abs_of_nonneg p.2.1.property.1]
        exact hα.trans_lt haδ
      · change dist p.2.2 p.2.2 < δ
        simpa only [dist_self] using hδ
  have h := hclose hd
  rw [show R p₀ = m from hzero p.2.2, Real.dist_eq] at h
  exact (abs_sub_comm m (R p)).trans_le h.le

theorem oneVariable_compact_ratio_bound {A D : OneVariableParameters → ℝ}
    (hA : Continuous A) (hD : Continuous D) {a₀ : ℝ} (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1)
    (hpos : ∀ p : OneVariableParameters, a₀ ≤ (p.2.1 : ℝ) → 0 < D p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : OneVariableParameters,
      a₀ ≤ (p.2.1 : ℝ) → A p ≤ K * D p := by
  let s : Set OneVariableParameters := {p | a₀ ≤ (p.2.1 : ℝ)}
  have hs : IsCompact s :=
    (isClosed_le continuous_const
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).isCompact
  have hne : s.Nonempty :=
    ⟨(⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩,
      ⟨0, le_rfl, zero_le_one⟩), ha₀.2.le⟩
  have hratio : ContinuousOn (fun p => A p / D p) s :=
    hA.continuousOn.div hD.continuousOn (fun p hp => (hpos p hp).ne')
  obtain ⟨p₀, hp₀, hmax⟩ := hs.exists_isMaxOn hne hratio
  refine ⟨max 0 (A p₀ / D p₀), le_max_left _ _, ?_⟩
  intro p hp
  have hle : A p / D p ≤ max 0 (A p₀ / D p₀) :=
    (hmax hp).trans (le_max_right _ _)
  exact (div_le_iff₀ (hpos p hp)).mp hle

end
end LeanPractice.PathOverlap.Internal
