module

public import Drafts.PathOverlap.Frozen.AuxiliaryFreeEnergyLimit
public import LeanPractice.PathOverlap.Internal.IidFreeEnergy

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap
@[expose] public section

/-- The auxiliary quenched free energy, selected from its proved unique limit
on the canonical iid product space. -/
noncomputable def auxiliaryFreeEnergy {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x, x ∂ν) = 0) (hsecond : (∫ x, x ^ 2 ∂ν) = 1)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (β : AdmissibleTemperature ν) : ℝ → ℝ :=
  Classical.choose (exists_unique_auxiliary_free_energy_limit hd ν hmean hsecond hexp
    ((ℕ+ × LatticeSite d) → ℝ)
    (Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)) (fun j η => η j)
    (Internal.canonical_disorder_iIndepFun d ν)
    (Internal.canonical_disorder_identDistrib d ν) β)

end
end LeanPractice.PathOverlap
