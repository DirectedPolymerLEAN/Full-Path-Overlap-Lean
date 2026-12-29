module

public import LeanPractice.PathOverlap.Frozen.Revised.WeakDisorder
public import LeanPractice.PathOverlap.Internal.CriticalPhase.CanonicalTransfer
import DirectedPolymer.Frozen.DisorderPhases.DisorderZeroOneLaw

/-!
# Disorder on the product space and on an arbitrary iid realization

Use the zero-one theorem on the canonical field of measurable projections.
Pull back its two alternatives separately, so no measurability of the original
coordinates beyond that provided by `IdentDistrib` is necessary.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace LeanPractice.PathOverlap.Internal.CriticalPhase
public section

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem weakDisorder_not_strongDisorder {hd : 0 < d}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {β : ℝ≥0}
    {he : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : (ℕ+ × LatticeSite d) → Ω → ℝ}
    (hw : WeakDisorder hd ν β he P X) : ¬ StrongDisorder hd ν β he P X := by
  intro hs
  obtain ⟨z, ⟨L, hL, ht⟩, hz⟩ := (hw.and hs).exists
  exact hL.ne' (tendsto_nhds_unique ht hz)

variable (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ≥0) (he : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)

theorem canonical_dichotomy :
    let Q := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
    let Y := fun j (η : ℕ+ × LatticeSite d → ℝ) => η j
    WeakDisorder hd ν β he Q Y ∨ StrongDisorder hd ν β he Q Y := by
  intro Q Y
  let p := DirectedPolymer.simpleSymmetricStepDistribution ⟨d, hd⟩
  rcases (DirectedPolymer.disorder_zero_one_law p ν β he Q Y
    (fun j => measurable_pi_apply j) (canonical_disorder_iIndepFun d ν)
    (canonical_disorder_identDistrib d ν) 0).2.1 with hw | hs
  · left
    filter_upwards [hw] with η hη
    obtain ⟨L, hL, ht⟩ := hη
    exact ⟨L, hL, tendsto_normalizedPartitionFunction_of_library hd ν β he η L hL.le ht⟩
  · right
    filter_upwards [hs] with η hη
    apply tendsto_normalizedPartitionFunction_of_library hd ν β he η 0 le_rfl
    rw [ENNReal.ofReal_zero]
    exact hη

theorem realization_dichotomy
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun X P) (hl : ∀ j, IdentDistrib (X j) id P ν) :
    (WeakDisorder hd ν β he P X ∨ StrongDisorder hd ν β he P X) ∧
      (WeakDisorder hd ν β he P X ↔ WeakDisorder hd ν β he
        (Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)) (fun j η => η j)) := by
  rcases canonical_dichotomy hd ν β he with hw | hs
  · have hw' : WeakDisorder hd ν β he P X :=
      ae_of_canonical_disorder ν P X hi hl
        (fun η => ∃ L : ℝ, 0 < L ∧ Tendsto (normalizedPartitionFunction hd ν β he η)
          atTop (𝓝 L)) hw
    exact ⟨Or.inl hw', ⟨fun _ => hw, fun _ => hw'⟩⟩
  · have hs' : StrongDisorder hd ν β he P X :=
      ae_of_canonical_disorder ν P X hi hl
        (fun η => Tendsto (normalizedPartitionFunction hd ν β he η) atTop (𝓝 0)) hs
    exact ⟨Or.inr hs', ⟨fun hw => (weakDisorder_not_strongDisorder hw hs').elim,
      fun hw => (weakDisorder_not_strongDisorder hw hs).elim⟩⟩

end
end LeanPractice.PathOverlap.Internal.CriticalPhase
