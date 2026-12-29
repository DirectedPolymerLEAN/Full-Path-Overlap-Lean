module

public import LeanPractice.PathOverlap.Internal.ConditionalOverlapBounds
import Drafts.PathOverlap.Frozen.ConditionalOverlapComparison
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integrating the pointwise comparison for the actual disorder event. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology

namespace LeanPractice.PathOverlap.Internal
@[expose] public section
universe u

def smallExpectedIntervalOverlapEvent {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (N : ℕ+) (η δ : ℝ) : Set ((ℕ+ × LatticeSite d) → ℝ) :=
  {ω | ∃ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N.val),
    η * (N.val : ℝ) ≤ ((b - a + 1 : ℕ) : ℝ) ∧
    expectedIntervalOverlap (N := N.val) hd β ω a b ha hab hb ≤ δ}

theorem measurableSet_smallExpectedIntervalOverlapEvent {d : ℕ} (hd : 0 < d) (β : ℝ≥0)
    (N : ℕ+) (η δ : ℝ) : MeasurableSet (smallExpectedIntervalOverlapEvent hd β N η δ) := by
  apply Measurable.setOf
  apply Measurable.exists
  intro a
  apply Measurable.exists
  intro b
  apply Measurable.exists
  intro ha
  apply Measurable.exists
  intro hab
  apply Measurable.exists
  intro hb
  apply measurableSet_setOfPred.mp
  exact (MeasurableSet.const _).inter (measurableSet_le
    (measurable_expectedIntervalOverlap hd β (fun j => measurable_pi_apply j) a b ha hab hb)
    measurable_const)

theorem measureReal_smallExpectedIntervalOverlapEvent_le {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 0 < d) (β : ℝ≥0) (hβ : 0 < β)
    {X : (ℕ+ × LatticeSite d) → Ω → ℝ} (hm : ∀ j, AEMeasurable (X j) P)
    (N : ℕ+) (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    P.real {z | (fun j => X j z) ∈ smallExpectedIntervalOverlapEvent hd β N η δ} ≤
      2 * ∫ z, LongInterval.smallConditionalOverlapMass hd β (fun j => X j z) N η (2 * δ) ∂P := by
  let A := {z | (fun j => X j z) ∈ smallExpectedIntervalOverlapEvent hd β N η δ}
  have hA : NullMeasurableSet A P := (aemeasurable_pi_iff.2 hm).nullMeasurableSet_preimage
    (measurableSet_smallExpectedIntervalOverlapEvent hd β N η δ)
  have hiA : Integrable (A.indicator (fun _ : Ω => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator₀ hA
  have he : (∫ z, A.indicator (fun _ : Ω => (1 : ℝ)) z ∂P) = P.real A := by
    rw [integral_indicator₀ hA, setIntegral_const, smul_eq_mul, mul_one]
  rw [← he, ← integral_const_mul]
  apply integral_mono hiA ((integrable_smallConditionalOverlapMass hd β hm N η (2 * δ)).const_mul 2)
  intro z
  have h := LeanPractice.PathOverlap.small_expected_interval_overlap_indicator_le_conditional_overlap_mass
    d hd β hβ (fun j => X j z) N η hη δ hδ
  change (if z ∈ A then (1 : ℝ) else 0) ≤ _
  exact h

end
end LeanPractice.PathOverlap.Internal
