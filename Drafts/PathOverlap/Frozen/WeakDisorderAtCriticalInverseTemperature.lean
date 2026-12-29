-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import LeanPractice.PathOverlap.Frozen.Revised.WeakDisorder
public import LeanPractice.PathOverlap.Frozen.Revised.CriticalInverseTemperature
import Drafts.PathOverlap.Providers.WeakDisorderAtCriticalInverseTemperature

public import LeanPractice.PathOverlap.Frozen.Revised.StrongDisorder
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFreeEnergy

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
universe u
namespace LeanPractice.PathOverlap
public section

theorem weak_disorder_at_critical_inverse_temperature : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d) (β : ℝ≥0)
  (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
  (_hcrit : (β : ℝ≥0∞) = criticalInverseTemperature hd ν)
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P)
  (_hLaw : ∀ j, IdentDistrib (ω j) id P ν),
  WeakDisorder hd ν β hExp P ω ∧
  ∀ hβ : 0 < (β : ℝ),
    normalizedFreeEnergy hd ν hmean hsecond hexp ⟨β, hβ, hExp⟩ = 0
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.weak_disorder_at_critical_inverse_temperature
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
