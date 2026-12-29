module

public import LeanPractice.PathOverlap.AuxiliaryDefinitions
public import Mathlib.Data.PNat.Basic

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal

universe u

namespace LeanPractice.PathOverlap
@[expose] public section

noncomputable def auxiliaryFiniteFreeEnergy {d : ℕ} {Ω : Type u}
    [MeasurableSpace Ω] (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (_hν : Integrable id ν)
    (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (N : ℕ+) (β : ℝ≥0) (t : ℝ) : ℝ :=
  (∫ z, Real.log
    (auxiliaryPartitionFunction hd β (fun j => ω j z) N.val t) ∂P) /
    (N.val : ℝ)

end
end LeanPractice.PathOverlap
