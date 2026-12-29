module

public import LeanPractice.PathOverlap.Frozen.Revised.OriginalFreeEnergy

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap
@[expose] public section

/-- The manuscript's normalized quenched free energy F = f - lambda. -/
noncomputable def normalizedFreeEnergy {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (β : AdmissibleTemperature ν) : ℝ :=
  originalFreeEnergy hd ν hmean hsecond hexp β - cgf id ν β.val

end
end LeanPractice.PathOverlap
