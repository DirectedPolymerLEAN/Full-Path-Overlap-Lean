module

public import LeanPractice.PathOverlap.AuxiliaryDefinitions
public import LeanPractice.PathOverlap.Frozen.Revised.AuxiliaryFiniteFreeEnergy
public import Mathlib.Data.PNat.Basic

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal

universe u

namespace LeanPractice.PathOverlap
@[expose] public section

noncomputable def auxiliaryNormalizedFiniteFreeEnergy {d : ℕ} {Ω : Type u}
    [MeasurableSpace Ω] (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hν : Integrable id ν)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (N : ℕ+) (β : AdmissibleTemperature ν) (t : ℝ) : ℝ :=
  auxiliaryFiniteFreeEnergy hd ν P ω hν hLaw N
    (⟨β.val, β.property.1.le⟩ : ℝ≥0) t -
    auxiliaryAnnealedFreeEnergy ν β t

end
end LeanPractice.PathOverlap
