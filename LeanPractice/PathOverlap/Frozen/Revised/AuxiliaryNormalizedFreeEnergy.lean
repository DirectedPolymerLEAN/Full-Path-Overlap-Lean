module

public import LeanPractice.PathOverlap.Frozen.Revised.AuxiliaryFreeEnergy

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap
@[expose] public section

/-- The normalized auxiliary quenched free energy. -/
noncomputable def auxiliaryNormalizedFreeEnergy {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (β : AdmissibleTemperature ν) (t : ℝ) : ℝ :=
  auxiliaryFreeEnergy hd ν hmean hsecond hexp β t - auxiliaryAnnealedFreeEnergy ν β t

end
end LeanPractice.PathOverlap
