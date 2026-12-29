module

public import LeanPractice.PathOverlap.Frozen.Revised.CriticalInverseTemperature
import LeanPractice.PathOverlap.Internal.CriticalPhase.Monotonicity

/-!
# The critical inverse temperature and the two phases

For the phase assertion at eq:critical-point, compare the weak-disorder sets
before taking their suprema. On the canonical space use the monotonicity of
bounded expectations. The supremum need not be finite or attained.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
universe u

namespace LeanPractice.PathOverlap.Internal
open CriticalPhase
public section

theorem disorder_phases_at_admissible_temperatures : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (d : ℕ) (hd : 0 < d)
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P)
  (_hLaw : ∀ j, IdentDistrib (ω j) id P ν),
  criticalInverseTemperature hd ν =
    sSup {b : ℝ≥0∞ | ∃ (β : ℝ≥0)
      (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν),
      b = (β : ℝ≥0∞) ∧ WeakDisorder hd ν β hExp P ω} ∧
  ∀ (β : ℝ≥0) (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν),
    (WeakDisorder hd ν β hExp P ω ∨ StrongDisorder hd ν β hExp P ω) ∧
    ((β : ℝ≥0∞) < criticalInverseTemperature hd ν → WeakDisorder hd ν β hExp P ω) ∧
    (criticalInverseTemperature hd ν < (β : ℝ≥0∞) → StrongDisorder hd ν β hExp P ω)
) := by
  intro ν _ d hd Ω _ P _ ω hi hl
  have phases (β : ℝ≥0) (he : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν) :=
    realization_dichotomy hd ν β he P ω hi hl
  constructor
  · unfold criticalInverseTemperature
    apply congrArg sSup
    ext b
    constructor
    · rintro ⟨β, he, rfl, hw⟩
      exact ⟨β, he, rfl, (phases β he).2.mpr hw⟩
    · rintro ⟨β, he, rfl, hw⟩
      exact ⟨β, he, rfl, (phases β he).2.mp hw⟩
  · intro β he
    obtain ⟨hdich, heq⟩ := phases β he
    refine ⟨hdich, ?_, ?_⟩
    · intro hlt
      unfold criticalInverseTemperature at hlt
      obtain ⟨_, ⟨t, et, rfl, hw⟩, hβt⟩ := lt_sSup_iff.mp hlt
      exact heq.mpr (canonical_weak_of_lt hd ν (ENNReal.coe_lt_coe.mp hβt) he et hw)
    · intro hgt
      refine hdich.resolve_left ?_
      intro hw
      apply hgt.not_ge
      unfold criticalInverseTemperature
      exact le_sSup ⟨β, he, rfl, heq.mp hw⟩

end
end LeanPractice.PathOverlap.Internal
