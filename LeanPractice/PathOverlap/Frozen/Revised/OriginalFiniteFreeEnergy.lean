module
public import LeanPractice.PathOverlap.RevisedDefinitions
public import Mathlib.Topology.Order.LeftRightNhds
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical Topology NNReal
set_option linter.unusedVariables false
universe u
namespace LeanPractice.PathOverlap
@[expose] public section
/-- The manuscript's original finite-volume quenched free energy f_N. -/
noncomputable def originalFiniteFreeEnergy {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hexp : ∃ a : ℝ, 0 < a ∧
      Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (N : ℕ+) (β : AdmissibleTemperature ν) : ℝ :=
  (∫ z, Real.log (partitionFunction hd
    (⟨β.val, le_of_lt β.property.1⟩ : ℝ≥0)
    (fun j => ω j z) N.val) ∂P) / (N.val : ℝ)

end
end LeanPractice.PathOverlap
