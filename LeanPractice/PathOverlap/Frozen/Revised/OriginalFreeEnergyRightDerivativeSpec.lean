-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import LeanPractice.PathOverlap.InfiniteFreeEnergies
public import Drafts.PathOverlap.Frozen.FreeEnergyRightDerivatives
public import Mathlib.Topology.Order.LeftRightNhds
import LeanPractice.PathOverlap.Internal.TemperatureInterval

public import LeanPractice.PathOverlap.Frozen.Revised.OriginalFreeEnergyRightDerivative

import LeanPractice.PathOverlap.Internal.OriginalFreeEnergyRightDerivativeSpec

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap

@[expose] public section

theorem originalFreeEnergyRightDerivative_spec : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hmean : (∫ x, x ∂ν) = 0)
  (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
  (hexp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (d : ℕ) (hd : 0 < d)
  (β : AdmissibleTemperature ν)
  (hβ : β.val ∈ interior (integrableExpSet id ν)) (r : ℝ),
  let f : AdmissibleTemperature ν → ℝ :=
    originalFreeEnergy hd ν hmean hsecond hexp
  Tendsto
      (fun t : AdmissibleTemperature ν =>
        (f t - f β) / (t.val - β.val))
      (Filter.comap (fun t : AdmissibleTemperature ν => t.val) (𝓝[>] β.val))
      (𝓝 r) ↔
    r = originalFreeEnergyRightDerivative hd ν hmean hsecond hexp β hβ
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LeanPractice.PathOverlap.Internal.originalFreeEnergyRightDerivative_spec_proof
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end

end LeanPractice.PathOverlap
-- FROZEN_ANCHOR_SUFFIX_END
