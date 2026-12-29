module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Order.ProjIcc

/-! Collision of two independent paths at an independently chosen time in Remark 1.4. -/

open MeasureTheory Set
open scoped ENNReal

namespace LeanPractice.PathOverlap.Internal.ScalingWeak

@[expose] public section

/-- Continuous paths on the unit time interval with values in coordinate space. -/
abbrev Paths (d : ℕ) := C(Set.Icc (0 : ℝ) 1, Fin d → ℝ)

/-- Probability of equality at a time sampled from `μ`, projected to the unit interval. -/
noncomputable def meetMass {d : ℕ} (Q : ProbabilityMeasure (Paths d))
    (μ : ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  ((μ : Measure ℝ).prod ((Q : Measure (Paths d)).prod (Q : Measure (Paths d))))
    {p | p.2.1 (Set.projIcc 0 1 zero_le_one p.1) = p.2.2 (Set.projIcc 0 1 zero_le_one p.1)}

end

end LeanPractice.PathOverlap.Internal.ScalingWeak
