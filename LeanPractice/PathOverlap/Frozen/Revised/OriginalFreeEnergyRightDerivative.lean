module

public import LeanPractice.PathOverlap.InfiniteFreeEnergies
public import Drafts.PathOverlap.Frozen.FreeEnergyRightDerivatives
public import Mathlib.Topology.Order.LeftRightNhds
import LeanPractice.PathOverlap.Internal.TemperatureInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology

namespace LeanPractice.PathOverlap

@[expose] public section

noncomputable def originalFreeEnergyRightDerivative {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0)
    (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧
      Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (β : AdmissibleTemperature ν)
    (hβ : β.val ∈ interior (integrableExpSet id ν)) : ℝ :=
  (Classical.choose
    (exists_unique_free_energy_right_derivatives
      ν hmean hsecond hexp d hd β hβ).2).1

end

end LeanPractice.PathOverlap
