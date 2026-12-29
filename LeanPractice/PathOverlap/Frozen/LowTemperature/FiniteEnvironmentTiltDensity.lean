module

public import Mathlib.Probability.Moments.Basic

open MeasureTheory ProbabilityTheory
open scoped BigOperators
universe u
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def finiteEnvironmentTiltDensity
    {ι : Type u} (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ)
    (_hExp : Integrable (fun x : ℝ => Real.exp (t * x)) ν)
    (A : Finset ι) (η : ι → ℝ) : ℝ :=
  ∏ j ∈ A, Real.exp (t * η j - cgf id ν t)

end
end LeanPractice.PathOverlap
