module

public import LeanPractice.PathOverlap.Frozen.StrongDisorder.SizeBiasedDisorderMeasure
public import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal ENNReal
universe u
namespace LeanPractice.PathOverlap
public section

/-- The finite-horizon joint measure of the reference path and disorder,
obtained by weighting each path with its normalized path weight. -/
@[expose] noncomputable def sizeBiasedPathDisorderMeasure {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (_hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (_hMeas : ∀ j, AEMeasurable (ω j) P) (N : ℕ) :
    Measure (WalkSteps d N × Ω) :=
  (ENNReal.ofReal ((2 * (d : ℝ)) ^ N))⁻¹ •
    ∑ s : WalkSteps d N,
      Measure.map (fun z : Ω => (s, z))
        (P.withDensity (fun z => ENNReal.ofReal
          (Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) *
            polymerPathWeight hd β (fun j => ω j z) s)))

end
end LeanPractice.PathOverlap
