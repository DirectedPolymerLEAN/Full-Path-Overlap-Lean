module

public import LeanPractice.PathOverlap.Frozen.Revised.StrongDisorder
public import LeanPractice.PathOverlap.Frozen.Revised.NormalizedFreeEnergy

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
universe u
namespace LeanPractice.PathOverlap
public section

@[expose] def WeakDisorder {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ≥0)
    (hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) : Prop :=
  ∀ᵐ z ∂P, ∃ L : ℝ, 0 < L ∧ Tendsto
    (fun N : ℕ => normalizedPartitionFunction hd ν β hExp (fun j => ω j z) N)
    atTop (𝓝 L)

end
end LeanPractice.PathOverlap
