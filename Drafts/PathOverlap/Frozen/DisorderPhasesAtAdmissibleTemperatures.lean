-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import LeanPractice.PathOverlap.Frozen.Revised.WeakDisorder
public import LeanPractice.PathOverlap.Frozen.Revised.CriticalInverseTemperature
import Drafts.PathOverlap.Providers.DisorderPhasesAtAdmissibleTemperatures

public import LeanPractice.PathOverlap.Frozen.Revised.StrongDisorder
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFreeEnergy

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
universe u
namespace LeanPractice.PathOverlap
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
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.disorder_phases_at_admissible_temperatures
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
