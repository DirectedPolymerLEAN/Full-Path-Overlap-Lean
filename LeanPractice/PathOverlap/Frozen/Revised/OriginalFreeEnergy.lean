module

public import LeanPractice.PathOverlap.Internal.CanonicalFreeEnergyLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap
@[expose] public section

/-- The manuscript's original quenched free energy, defined by its unique limit
on the canonical iid product space. -/
noncomputable def originalFreeEnergy {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (β : AdmissibleTemperature ν) : ℝ :=
  Classical.choose (Internal.exists_unique_canonical_free_energy_limit hd ν hmean hsecond hexp β)

end
end LeanPractice.PathOverlap
