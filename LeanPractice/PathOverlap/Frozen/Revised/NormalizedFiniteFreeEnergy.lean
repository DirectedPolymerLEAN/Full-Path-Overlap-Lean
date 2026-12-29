module
public import LeanPractice.PathOverlap.RevisedDefinitions
public import Mathlib.Topology.Order.LeftRightNhds
public import LeanPractice.PathOverlap.Frozen.Revised.OriginalFiniteFreeEnergy
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical Topology NNReal
set_option linter.unusedVariables false
universe u
namespace LeanPractice.PathOverlap
@[expose] public section
/-- The manuscript's normalized finite-volume quenched free energy F_N. -/
noncomputable def normalizedFiniteFreeEnergy {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hexp : ∃ a : ℝ, 0 < a ∧
      Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (N : ℕ+) (β : AdmissibleTemperature ν) : ℝ :=
  originalFiniteFreeEnergy hd ν P ω hexp hIndep hLaw N β - cgf id ν β.val

end
end LeanPractice.PathOverlap
