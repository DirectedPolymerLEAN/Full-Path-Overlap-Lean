module

public import LeanPractice.PathOverlap.InfiniteFreeEnergies
public import LeanPractice.PathOverlap.RevisedDefinitions
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Order.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def normalizedPartitionFunction {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (_hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) : ℝ :=
  Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) * partitionFunction hd β ω N

end
end LeanPractice.PathOverlap
