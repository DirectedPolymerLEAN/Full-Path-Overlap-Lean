module

public import LeanPractice.PathOverlap.Frozen.StrongDisorder.SizeBiasedPathDisorderMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
import LeanPractice.PathOverlap.Internal.StrongDisorderThreshold.SizeBiasedPathDisorderMarginals

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal ENNReal
universe u
namespace LeanPractice.PathOverlap.Internal
public section

theorem sizeBiasedPathDisorderMeasure_spec : (
∀ (d : ℕ) (hd : 0 < d)
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
  (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
  (Ω : Type u) [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (N : ℕ),
  let J : Measure (WalkSteps d N × Ω) :=
    sizeBiasedPathDisorderMeasure hd ν β hExp P ω
      (fun j => (hLaw j).aemeasurable_fst) N
  IsProbabilityMeasure J ∧
    Measure.map Prod.fst J =
      (ENNReal.ofReal ((2 * (d : ℝ)) ^ N))⁻¹ •
        ∑ s : WalkSteps d N, Measure.dirac s
) :=
by exact sizeBiasedPathDisorderMeasure_spec_core

end
end LeanPractice.PathOverlap.Internal
