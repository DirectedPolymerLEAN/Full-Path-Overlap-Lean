module

public import LeanPractice.PathOverlap.InfiniteFreeEnergies
public import LeanPractice.PathOverlap.RevisedDefinitions
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Order.Basic
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedPartitionFunction

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace LeanPractice.PathOverlap
public section

@[expose] def StrongDisorder {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) : Prop :=
  ∀ᵐ z ∂P, Tendsto
    (fun N : ℕ => normalizedPartitionFunction hd ν β hExp (fun j => ω j z) N)
    atTop (𝓝 (0 : ℝ))

end
end LeanPractice.PathOverlap
