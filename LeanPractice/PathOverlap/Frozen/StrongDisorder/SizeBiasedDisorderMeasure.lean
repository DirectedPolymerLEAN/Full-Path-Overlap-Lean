module

public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedPartitionFunction
public import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
universe u
namespace LeanPractice.PathOverlap
public section

/-- The finite-horizon disorder measure with density equal to the normalized
partition function. Under iid disorder its mass is one. -/
@[expose] noncomputable def sizeBiasedDisorderMeasure {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (_hMeas : ∀ j, AEMeasurable (ω j) P) (N : ℕ) : Measure Ω :=
  P.withDensity (fun z => ENNReal.ofReal
    (normalizedPartitionFunction hd ν β hExp (fun j => ω j z) N))

end
end LeanPractice.PathOverlap
